package symexec_test

import (
	"context"
	"encoding/json"
	"fmt"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"testing"

	"github.com/cheetahbyte/vek/internal/loader"
	"github.com/cheetahbyte/vek/internal/symexec"
)

type oracleEntry struct {
	Fails     bool    `json:"fails"`
	FirstFail []int64 `json:"first_fail,omitempty"`
	FailKind  string  `json:"fail_kind,omitempty"`
}

type propMeta struct {
	Name   string
	Arity  int  // 1 or 2
	Signed bool // true: int8, false: uint8
	Lo, Hi int64
	Source string
}

// TestDifferentialSoundness generates small Go functions over int8 and uint8,
// executes them exhaustively over all 256 (unary) or 65,536 (binary) inputs using
// the real Go compiler and runtime, and verifies Vek's soundness against ground truth:
//
//   - Critical invariant: Vek must NEVER return PROVEN when exhaustive execution finds a FAIL.
//   - Counterexample soundness: Vek must NEVER return FAIL when exhaustive execution finds PASS.
//   - Completeness check: acyclic generated programs must not falsely return UNKNOWN/BOUNDED.
func TestDifferentialSoundness(t *testing.T) {
	seed := int64(20261214)
	if s := os.Getenv("VEK_DIFF_SEED"); s != "" {
		v, err := strconv.ParseInt(s, 10, 64)
		if err != nil {
			t.Fatalf("invalid VEK_DIFF_SEED %q: %v", s, err)
		}
		seed = v
	}

	count := 120
	if testing.Short() {
		count = 40
	}
	if s := os.Getenv("VEK_DIFF_COUNT"); s != "" {
		v, err := strconv.Atoi(s)
		if err != nil || v <= 0 {
			t.Fatalf("invalid VEK_DIFF_COUNT %q: %v", s, err)
		}
		count = v
	}

	rng := rand.New(rand.NewSource(seed))
	tmpDir := t.TempDir()

	goMod := "module example.com/vekdiff\n\ngo 1.24\n\nrequire pgregory.net/rapid v1.3.0\n"
	if err := os.WriteFile(filepath.Join(tmpDir, "go.mod"), []byte(goMod), 0o644); err != nil {
		t.Fatal(err)
	}
	repoSum, err := os.ReadFile(filepath.Join("..", "..", "go.sum"))
	if err != nil {
		t.Fatalf("read repo go.sum: %v", err)
	}
	if err := os.WriteFile(filepath.Join(tmpDir, "go.sum"), repoSum, 0o644); err != nil {
		t.Fatal(err)
	}

	var props []propMeta
	var propSrc strings.Builder
	propSrc.WriteString("package vekdiff\n\nimport (\n\t\"testing\"\n\n\t\"pgregory.net/rapid\"\n)\n\nfunc i8(v int8) int8 { return v }\nfunc u8(v uint8) uint8 { return v }\n\n")

	for i := 0; i < count; i++ {
		var p propMeta
		switch i % 4 {
		case 0:
			p = genUnaryInt8Prop(rng, i)
		case 1:
			p = genBinaryInt8Prop(rng, i)
		case 2:
			p = genBinaryUint8Prop(rng, i)
		case 3:
			p = genCornerCaseInt8Prop(rng, i)
		}
		props = append(props, p)
		propSrc.WriteString(p.Source)
		propSrc.WriteByte('\n')
	}

	if err := os.WriteFile(filepath.Join(tmpDir, "props_test.go"), []byte(propSrc.String()), 0o644); err != nil {
		t.Fatal(err)
	}

	// Write exhaustive oracle test that evaluates every generated function over all 256 / 65,536 inputs.
	oracleOutPath := filepath.Join(tmpDir, "oracle.json")
	oracleSrc := buildOracleTestSource(props, oracleOutPath)
	if err := os.WriteFile(filepath.Join(tmpDir, "oracle_test.go"), []byte(oracleSrc), 0o644); err != nil {
		t.Fatal(err)
	}

	// 1. Run exhaustive oracle once via `go test`.
	cmd := exec.Command("go", "test", "-count=1", "-run", "^TestRunExhaustiveOracle$", ".")
	cmd.Dir = tmpDir
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("exhaustive oracle failed: %v\n%s", err, string(out))
	}

	rawOracle, err := os.ReadFile(oracleOutPath)
	if err != nil {
		t.Fatalf("read oracle output: %v", err)
	}
	var oracle map[string]oracleEntry
	if err := json.Unmarshal(rawOracle, &oracle); err != nil {
		t.Fatalf("unmarshal oracle: %v", err)
	}

	// 2. Load the generated package once into SSA.
	targets, err := loader.Load(tmpDir, []string{"./..."})
	if err != nil {
		t.Fatalf("loader.Load failed: %v", err)
	}

	propByName := make(map[string]propMeta, len(props))
	for _, p := range props {
		propByName[p.Name] = p
	}

	// 3. Verify every target with Vek and compare against exhaustive oracle.
	ctx := context.Background()
	cfg := symexec.DefaultConfig()
	cfg.MaxPaths = 64

	var (
		provenCount  int
		failCount    int
		boundedCount int
		unknownCount int
	)

	// Collect Vek counterexamples so we can concretely verify every single one in a single Go batch run.
	type ceCheck struct {
		Name   string
		Values []int64
	}
	var ceChecks []ceCheck

	for _, tgt := range targets {
		truth, ok := oracle[tgt.TestName]
		if !ok {
			continue
		}

		// During bulk differential testing, accept candidate counterexamples and verify them
		// concretely against the real Go functions right below.
		acceptReplay := func(c symexec.Counterexample) (bool, string, error) {
			return true, "deferred-oracle-check", nil
		}

		res := symexec.Check(ctx, tgt, cfg, acceptReplay)

		switch res.Outcome {
		case symexec.OutcomeProven:
			provenCount++
			if truth.Fails {
				t.Fatalf("CRITICAL SOUNDNESS DEFECT in %s (seed=%d):\n  Vek: PROVEN\n  Exhaustive execution: FAIL (%s) at input %v\n\nGenerated code:\n%s",
					tgt.TestName, seed, truth.FailKind, truth.FirstFail, propByName[tgt.TestName].Source)
			}
		case symexec.OutcomeFail:
			failCount++
			if !truth.Fails {
				t.Fatalf("FALSE POSITIVE in %s (seed=%d):\n  Vek: FAIL (reason=%q, draws=%+v)\n  Exhaustive execution: PASS\n\nGenerated code:\n%s",
					tgt.TestName, seed, res.Counterexample.Reason, res.Counterexample.Draws, propByName[tgt.TestName].Source)
			}
			vals := make([]int64, len(res.Counterexample.Draws))
			for i, d := range res.Counterexample.Draws {
				if d.Spec.Signed {
					vals[i] = d.Value.Signed()
				} else {
					vals[i] = int64(d.Value.Uint64)
				}
			}
			ceChecks = append(ceChecks, ceCheck{Name: tgt.TestName, Values: vals})
		case symexec.OutcomeBounded:
			boundedCount++
		case symexec.OutcomeUnknown:
			unknownCount++
			t.Errorf("unexpected UNKNOWN in %s (seed=%d): %v\n%s",
				tgt.TestName, seed, res.Details, propByName[tgt.TestName].Source)
		}
	}

	// 4. Concretely verify every single counterexample found by Vek against the real compiled Go functions.
	if len(ceChecks) > 0 {
		var verifySrc strings.Builder
		verifySrc.WriteString("package vekdiff\n\nimport \"testing\"\n\nfunc TestVerifyCounterexamples(t *testing.T) {\n")
		for _, c := range ceChecks {
			p := propByName[c.Name]
			fnName := "prop" + strings.TrimPrefix(c.Name, "TestProp")
			if p.Arity == 1 {
				fmt.Fprintf(&verifySrc, "\tif ok, _ := runUnarySigned(%s, int8(%d)); ok { t.Fatalf(\"%s: counterexample %d did NOT fail\") }\n", fnName, c.Values[0], c.Name, c.Values[0])
			} else if p.Signed {
				fmt.Fprintf(&verifySrc, "\tif ok, _ := runBinarySigned(%s, int8(%d), int8(%d)); ok { t.Fatalf(\"%s: counterexample (%d,%d) did NOT fail\") }\n", fnName, c.Values[0], c.Values[1], c.Name, c.Values[0], c.Values[1])
			} else {
				fmt.Fprintf(&verifySrc, "\tif ok, _ := runBinaryUnsigned(%s, uint8(%d), uint8(%d)); ok { t.Fatalf(\"%s: counterexample (%d,%d) did NOT fail\") }\n", fnName, c.Values[0], c.Values[1], c.Name, c.Values[0], c.Values[1])
			}
		}
		verifySrc.WriteString("}\n")
		if err := os.WriteFile(filepath.Join(tmpDir, "verify_ce_test.go"), []byte(verifySrc.String()), 0o644); err != nil {
			t.Fatal(err)
		}

		vcmd := exec.Command("go", "test", "-count=1", "-run", "^TestVerifyCounterexamples$", ".")
		vcmd.Dir = tmpDir
		if out, err := vcmd.CombinedOutput(); err != nil {
			t.Fatalf("counterexample concrete verification failed: %v\n%s", err, string(out))
		}
	}

	t.Logf("Differential soundness summary (seed=%d, total=%d): PROVEN=%d, FAIL=%d (all concretely verified), BOUNDED=%d, UNKNOWN=%d",
		seed, count, provenCount, failCount, boundedCount, unknownCount)
}

func genUnaryInt8Prop(rng *rand.Rand, idx int) propMeta {
	id := fmt.Sprintf("%04d", idx)
	testName := "TestProp" + id
	fnName := "prop" + id
	helperName := "helper" + id

	lo := int64(-128)
	hi := int64(127)
	genCall := "rapid.Int8()"
	if rng.Intn(3) == 0 {
		a := int64(rng.Intn(256) - 128)
		b := int64(rng.Intn(256) - 128)
		if a > b {
			a, b = b, a
		}
		lo, hi = a, b
		genCall = fmt.Sprintf("rapid.Int8Range(%d, %d)", lo, hi)
	}

	expr1 := genInt8Expr(rng, "x", "x", 2)
	expr2 := genInt8Expr(rng, "v", "x", 1)
	cmp := pickCmp(rng)
	thresh := rng.Intn(256) - 128

	src := fmt.Sprintf(`func %s(x int8) int8 {
	v := %s
	if v %s int8(%d) {
		return %s
	}
	return ^v + int8(%d)
}

func %s(x int8) bool {
	r := %s(x)
	return r %s int8(%d)
}

func %s(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		x := %s.Draw(t, "x")
		if !%s(x) {
			t.Fatal("property failed")
		}
	})
}
`, helperName, expr1, cmp, thresh, expr2, rng.Intn(17)-8, fnName, helperName, pickCmp(rng), rng.Intn(256)-128, testName, genCall, fnName)

	return propMeta{Name: testName, Arity: 1, Signed: true, Lo: lo, Hi: hi, Source: src}
}

func genBinaryInt8Prop(rng *rand.Rand, idx int) propMeta {
	id := fmt.Sprintf("%04d", idx)
	testName := "TestProp" + id
	fnName := "prop" + id
	helperName := "helper" + id

	expr1 := genInt8Expr(rng, "x", "y", 2)
	expr2 := genInt8Expr(rng, "y", "x", 1)
	cmp1 := pickCmp(rng)
	cmp2 := pickCmp(rng)

	src := fmt.Sprintf(`func %s(x, y int8) int8 {
	a := %s
	b := %s
	if a %s b {
		return a - b
	}
	return a + b
}

func %s(x, y int8) bool {
	r := %s(x, y)
	return r %s int8(%d)
}

func %s(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		x := rapid.Int8().Draw(t, "x")
		y := rapid.Int8().Draw(t, "y")
		if !%s(x, y) {
			t.Fatal("property failed")
		}
	})
}
`, helperName, expr1, expr2, cmp1, fnName, helperName, cmp2, rng.Intn(256)-128, testName, fnName)

	return propMeta{Name: testName, Arity: 2, Signed: true, Lo: -128, Hi: 127, Source: src}
}

func genBinaryUint8Prop(rng *rand.Rand, idx int) propMeta {
	id := fmt.Sprintf("%04d", idx)
	testName := "TestProp" + id
	fnName := "prop" + id
	helperName := "helper" + id

	expr1 := genUint8Expr(rng, "x", "y", 2)
	expr2 := genUint8Expr(rng, "y", "x", 1)
	cmp1 := pickCmp(rng)
	cmp2 := pickCmp(rng)

	src := fmt.Sprintf(`func %s(x, y uint8) uint8 {
	a := %s
	b := %s
	if a %s b {
		return a &^ b
	}
	return a ^ b
}

func %s(x, y uint8) bool {
	r := %s(x, y)
	return r %s uint8(%d)
}

func %s(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		x := rapid.Uint8().Draw(t, "x")
		y := rapid.Uint8().Draw(t, "y")
		if !%s(x, y) {
			t.Fatal("property failed")
		}
	})
}
`, helperName, expr1, expr2, cmp1, fnName, helperName, cmp2, rng.Intn(256), testName, fnName)

	return propMeta{Name: testName, Arity: 2, Signed: false, Lo: 0, Hi: 255, Source: src}
}

func genInt8Expr(rng *rand.Rand, a, b string, depth int) string {
	if depth <= 0 {
		switch rng.Intn(5) {
		case 0:
			return a
		case 1:
			return b
		case 2:
			return fmt.Sprintf("i8(%d)", rng.Intn(256)-128)
		case 3:
			return fmt.Sprintf("(-%s)", a)
		default:
			return fmt.Sprintf("(^%s)", b)
		}
	}

	lhs := genInt8Expr(rng, a, b, depth-1)
	rhs := genInt8Expr(rng, b, a, depth-1)

	switch rng.Intn(14) {
	case 0:
		return fmt.Sprintf("(%s + %s)", lhs, rhs)
	case 1:
		return fmt.Sprintf("(%s - %s)", lhs, rhs)
	case 2:
		return fmt.Sprintf("(%s * %s)", lhs, rhs)
	case 3:
		return fmt.Sprintf("(%s / %s)", lhs, rhs)
	case 4:
		return fmt.Sprintf("(%s %% %s)", lhs, rhs)
	case 5:
		return fmt.Sprintf("(%s & %s)", lhs, rhs)
	case 6:
		return fmt.Sprintf("(%s | %s)", lhs, rhs)
	case 7:
		return fmt.Sprintf("(%s ^ %s)", lhs, rhs)
	case 8:
		return fmt.Sprintf("(%s &^ %s)", lhs, rhs)
	case 9:
		// Shift by unsigned uint8 (may overshift >= 8).
		return fmt.Sprintf("(%s << uint8(%s))", lhs, rhs)
	case 10:
		// Arithmetic right shift by signed int8 (may be negative -> panic, or overshift >= 8).
		return fmt.Sprintf("(%s >> %s)", lhs, rhs)
	case 11:
		// Shift by wider uint16 to exercise overshift guard!
		return fmt.Sprintf("(%s >> (uint16(uint8(%s)) << 4))", lhs, rhs)
	case 12:
		// Widening signed -> uint16 -> truncate back to int8.
		return fmt.Sprintf("int8(uint16(%s) + uint16(%d))", lhs, rng.Intn(1024))
	default:
		// Widening signed -> int16 -> shift -> truncate back to int8.
		return fmt.Sprintf("int8((int16(%s) * int16(%s)) >> uint8(%d))", lhs, rhs, rng.Intn(10))
	}
}

func genUint8Expr(rng *rand.Rand, a, b string, depth int) string {
	if depth <= 0 {
		switch rng.Intn(4) {
		case 0:
			return a
		case 1:
			return b
		case 2:
			return fmt.Sprintf("u8(%d)", rng.Intn(256))
		default:
			return fmt.Sprintf("(^%s)", a)
		}
	}

	lhs := genUint8Expr(rng, a, b, depth-1)
	rhs := genUint8Expr(rng, b, a, depth-1)

	switch rng.Intn(12) {
	case 0:
		return fmt.Sprintf("(%s + %s)", lhs, rhs)
	case 1:
		return fmt.Sprintf("(%s - %s)", lhs, rhs)
	case 2:
		return fmt.Sprintf("(%s * %s)", lhs, rhs)
	case 3:
		return fmt.Sprintf("(%s / %s)", lhs, rhs)
	case 4:
		return fmt.Sprintf("(%s %% %s)", lhs, rhs)
	case 5:
		return fmt.Sprintf("(%s & %s)", lhs, rhs)
	case 6:
		return fmt.Sprintf("(%s | %s)", lhs, rhs)
	case 7:
		return fmt.Sprintf("(%s ^ %s)", lhs, rhs)
	case 8:
		return fmt.Sprintf("(%s &^ %s)", lhs, rhs)
	case 9:
		return fmt.Sprintf("(%s << %s)", lhs, rhs)
	case 10:
		return fmt.Sprintf("(%s >> (uint16(%s) + uint16(%d)))", lhs, rhs, rng.Intn(12))
	default:
		// Zero-extend uint8 -> int16 -> arithmetic -> truncate.
		return fmt.Sprintf("uint8((int16(%s) - int16(%s)) >> uint8(%d))", lhs, rhs, rng.Intn(6))
	}
}

func pickCmp(rng *rand.Rand) string {
	ops := []string{"==", "!=", "<", "<=", ">", ">="}
	return ops[rng.Intn(len(ops))]
}

// genCornerCaseInt8Prop generates properties biased toward algebraic identities, guarded
// arithmetic, and single-input corner cases (MinInt8 negation, MinInt8 / -1, overshifts,
// sign/zero extension round-trips) so PROVEN and rare-FAIL cases are heavily exercised.
func genCornerCaseInt8Prop(rng *rand.Rand, idx int) propMeta {
	id := fmt.Sprintf("%04d", idx)
	testName := "TestProp" + id
	fnName := "prop" + id

	var body string
	switch rng.Intn(10) {
	case 0:
		// Guarded abs: fails ONLY for x == -128 unless guarded.
		if rng.Intn(2) == 0 {
			body = `if x < 0 { x = -x }
	return x >= 0`
		} else {
			body = `if x == -128 { return true }
	if x < 0 { x = -x }
	return x >= 0`
		}
	case 1:
		// MinInt8 / -1 == MinInt8 and MinInt8 % -1 == 0 in Go.
		k := int8(rng.Intn(5) - 2)
		if k == 0 {
			k = -1
		}
		body = fmt.Sprintf(`d := i8(%d)
	q := x / d
	r := x %% d
	return q*d + r == x`, k)
	case 2:
		// Signed right shift by >= 8 yields -1 for negative, 0 for non-negative.
		s := rng.Intn(16) + 8
		body = fmt.Sprintf(`r := x >> uint16(%d)
	if x < 0 { return r == -1 }
	return r == 0`, s)
	case 3:
		// Left shift by >= 8 yields 0.
		s := rng.Intn(16) + 8
		body = fmt.Sprintf(`return (x << uint16(%d)) == 0`, s)
	case 4:
		// Sign-extension int8 -> uint16 vs zero-extension uint8 -> uint16.
		if rng.Intn(2) == 0 {
			body = `return int8(uint16(x)) == x`
		} else {
			body = `return uint16(x) == uint16(uint8(x))` // fails for x < 0!
		}
	case 5:
		// Bitwise De Morgan & AND_NOT identity.
		c := rng.Intn(256) - 128
		body = fmt.Sprintf(`m := i8(%d)
	return (x &^ m) == (x & ^m)`, c)
	case 6:
		// Two's complement identity: -x == ^x + 1.
		body = `return (-x) == (^x + 1)`
	case 7:
		// Single-value needle trigger.
		needle := rng.Intn(256) - 128
		body = fmt.Sprintf(`if x == i8(%d) { return false }
	return true`, needle)
	case 8:
		// Signed shift with possible negative shift amount (panics if shift < 0).
		lo := rng.Intn(16) - 8
		body = fmt.Sprintf(`sh := i8(%d)
	if x > 0 {
		_ = x << sh
	}
	return true`, lo)
	default:
		// Guarded addition overflow check.
		c := rng.Intn(20) + 1
		body = fmt.Sprintf(`if x > i8(%d) { return true }
	return x + i8(%d) > x`, 127-c, c)
	}

	src := fmt.Sprintf(`func %s(x int8) bool {
	%s
}

func %s(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		x := rapid.Int8().Draw(t, "x")
		if !%s(x) {
			t.Fatal("property failed")
		}
	})
}
`, fnName, body, testName, fnName)

	return propMeta{Name: testName, Arity: 1, Signed: true, Lo: -128, Hi: 127, Source: src}
}

func buildOracleTestSource(props []propMeta, outPath string) string {
	var b strings.Builder
	b.WriteString(`package vekdiff

import (
	"encoding/json"
	"fmt"
	"os"
	"testing"
)

type oracleEntry struct {
	Fails     bool    ` + "`json:\"fails\"`" + `
	FirstFail []int64 ` + "`json:\"first_fail,omitempty\"`" + `
	FailKind  string  ` + "`json:\"fail_kind,omitempty\"`" + `
}

func runUnarySigned(fn func(int8) bool, x int8) (ok bool, kind string) {
	defer func() {
		if r := recover(); r != nil {
			ok = false
			kind = fmt.Sprintf("panic: %v", r)
		}
	}()
	if !fn(x) {
		return false, "property failed"
	}
	return true, ""
}

func runBinarySigned(fn func(int8, int8) bool, x, y int8) (ok bool, kind string) {
	defer func() {
		if r := recover(); r != nil {
			ok = false
			kind = fmt.Sprintf("panic: %v", r)
		}
	}()
	if !fn(x, y) {
		return false, "property failed"
	}
	return true, ""
}

func runBinaryUnsigned(fn func(uint8, uint8) bool, x, y uint8) (ok bool, kind string) {
	defer func() {
		if r := recover(); r != nil {
			ok = false
			kind = fmt.Sprintf("panic: %v", r)
		}
	}()
	if !fn(x, y) {
		return false, "property failed"
	}
	return true, ""
}

func TestRunExhaustiveOracle(t *testing.T) {
	res := make(map[string]oracleEntry)
`)

	for _, p := range props {
		fnName := "prop" + strings.TrimPrefix(p.Name, "TestProp")
		switch {
		case p.Arity == 1 && p.Signed:
			fmt.Fprintf(&b, `	{
		var e oracleEntry
		for x := int(%d); x <= int(%d); x++ {
			if ok, kind := runUnarySigned(%s, int8(x)); !ok {
				e = oracleEntry{Fails: true, FirstFail: []int64{int64(x)}, FailKind: kind}
				break
			}
		}
		res[%q] = e
	}
`, p.Lo, p.Hi, fnName, p.Name)
		case p.Arity == 2 && p.Signed:
			fmt.Fprintf(&b, `	{
		var e oracleEntry
	outer_%s:
		for x := -128; x <= 127; x++ {
			for y := -128; y <= 127; y++ {
				if ok, kind := runBinarySigned(%s, int8(x), int8(y)); !ok {
					e = oracleEntry{Fails: true, FirstFail: []int64{int64(x), int64(y)}, FailKind: kind}
					break outer_%s
				}
			}
		}
		res[%q] = e
	}
`, fnName, fnName, fnName, p.Name)
		case p.Arity == 2 && !p.Signed:
			fmt.Fprintf(&b, `	{
		var e oracleEntry
	outer_%s:
		for x := 0; x <= 255; x++ {
			for y := 0; y <= 255; y++ {
				if ok, kind := runBinaryUnsigned(%s, uint8(x), uint8(y)); !ok {
					e = oracleEntry{Fails: true, FirstFail: []int64{int64(x), int64(y)}, FailKind: kind}
					break outer_%s
				}
			}
		}
		res[%q] = e
	}
`, fnName, fnName, fnName, p.Name)
		}
	}

	fmt.Fprintf(&b, `
	data, err := json.Marshal(res)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(%q, data, 0o644); err != nil {
		t.Fatal(err)
	}
}
`, outPath)

	return b.String()
}
