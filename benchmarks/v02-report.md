# Vek v0.2 Benchmark Report

Data-driven evaluation of Vek v0.1 across real-world open-source Go projects using `pgregory.net/rapid` and a controlled mutation testing experiment comparing `Rapid (100k checks)` against `Vek`.

## 1. Mutation Testing Experiment: Rapid (100k checks × 5 seeds) vs Vek

Five realistic mutations were introduced into working integer functions in [`benchmarks/mutation/testdata/mutants/mutants_test.go`](mutation/testdata/mutants/mutants_test.go) and evaluated with `go run ./benchmarks/mutation` (pre-compiled test binary for Rapid with `-rapid.checks=100000 -rapid.nofailfile` across seeds `1..5`; full symbolic execution + mandatory concrete replay for Vek):

| Mutation | Defect Pattern | Rapid (100k × 5 seeds) | Vek (with concrete replay) |
|---|---|---|---|
| **Off-by-one error** | `n <= 65536` instead of `n <= 65535` over `[0, 1_000_000]` | **0/5 seeds** (avg 70ms) | **CAUGHT + REPLAY** (371ms) |
| **Rare integer overflow** | `a <= 1.5e9 && b <= 1.5e9` still overflows `int32` sum | **5/5 seeds** (avg 8ms) | **CAUGHT + REPLAY** (238ms) |
| **Incorrect comparison** | `units <= 100000` instead of `units < 100000` | **0/5 seeds** (avg 25ms) | **CAUGHT + REPLAY** (247ms) |
| **Rare combination of inputs** | `version == 3 && flags == 7 && length == 4096` | **0/5 seeds** (avg 46ms) | **CAUGHT + REPLAY** (238ms) |
| **Missing validation branch** | Unchecked `num / (denom - offset)` divide-by-zero | **5/5 seeds** (avg 5ms) | **CAUGHT + REPLAY** (247ms) |

**Takeaway:** Across 500,000 total Rapid checks (5 seeds × 100k), Rapid consistently catches broad/extreme-value bugs (2/5 mutants, 5/5 seeds in <10ms) and consistently misses interior domain boundaries (`65536`, `100000`) and multi-variable combinations (`3, 7, 4096`) on **0/5 seeds**. Vek deterministically catches and concretely replays all 5/5 in ~240–370ms each.

---

## 2. Real-World OSS Benchmark (`pgregory.net/rapid`)

Ran `vek -json -timeout=10s ./...` against five open-source Go repositories using `pgregory.net/rapid` (unmodified tests):

| Repository | Properties Discovered | Analyzed (non-UNKNOWN) | UNKNOWN | Avg / Max Time | Notes |
|---|---:|---:|---:|---:|---|
| `flyingmutant/rapid` | 46 | 0 | 46 | 20.7ms / 896.7ms | 1 replay-caught skip (`TestRapidInt` has `t.Skip()` before `Check`) |
| `ConduitIO/conduit-commons` | 8 | 0 | 8 | 2.5ms / 7.4ms | Structs, slices, nil interface/pointer constants |
| `exergy-dev/go-topology-suite` | 33 | 0 | 33 | 1.5ms / 4.1ms | Mostly `Float64Range` + `geom.XY` structs |
| `cplieger/deadset-go` | 0 | 0 | 0 | — | Uses `rapid.Check` inside subtests/helpers (not top-level `Test*`) |
| `bronlabs/bron-crypto` | — | — | — | — | Load error: Go workspace (`go.work`) incompatible with `-mod=mod` |
| **Total** | **87** | **0 (0.0%)** | **87 (100%)** | **1.4ms median / 11.7ms avg** | **0 false positives** |

### Key Observations

1. **Zero false positives & mandatory replay proved its value immediately**:
   - On `flyingmutant/rapid`'s `TestRapidInt`, Vek's symbolic engine found the intentional failing input inside `checkInt`, attempted concrete replay, and observed that `TestRapidInt` calls `t.Skip()` before `Check(t, checkInt)`. Because concrete replay is mandatory, Vek rejected the unconfirmed failure and reported `UNKNOWN` rather than a false `FAIL`.
2. **Discovery gap (`deadset-go`)**:
   - `internal/loader` currently only scans top-level `Test*(t *testing.T)` functions for direct `rapid.Check` calls. Real projects also call `rapid.Check` inside `t.Run(...)` subtests, `rapid.MakeCheck(...)`, and test helper functions.
3. **Fast fail on unsupported constructs**:
   - Median time per property was **1.4ms** (average **11.7ms**), confirming that `UNKNOWN` detection is cheap and does not waste solver budget.

### Post-Priority 1–4 Re-Benchmark (Closure Captures, Local Allocs/Structs, Dependent Bounds, `rapid.Filter`, Subtest/`MakeCheck` Discovery)

After implementing Priorities 1–4:
- Discovered properties on the 3 baseline OSS repos increased from **87 → 108** (via `t.Run` + `rapid.MakeCheck` discovery).
- First real-world OSS property verified as **`PROVEN`**: `flyingmutant/rapid`'s `TestFailure_ImpossibleData` (`failure_external_test.go:25`, 5.0ms, 0 lines changed).
- Conclusive rate on the 3 baseline repos is **1/108 (0.9%)**, with **0 false positives**.
- Expanded sample with 3 additional OSS repos (`greatliontech/pb`: 45 properties, `sam-fakhreddine/fast-file-deletion`: 35 properties, `donvargax/itos`: 0 properties): **0/80 conclusive** — dominated by `[]string` / `[N]string` arrays, `rapid.StringMatching`, `rapid.Custom`, and captured `*testing.T` (`t.TempDir()`).

**Conclusion:** Removing Priorities 1–4 exposed the true second-layer wall: real-world Go Rapid suites rarely test pure integers/structs in isolation. Hitting ≥20% conclusive verification on real-world OSS repos requires **bounded slices + strings + `SampledFrom`/`Custom` + core `strings.*` stdlib models** (Priorities 5–6).

### Baseline Pareto Breakdown of `UNKNOWN` Reasons (87 properties)

| Count | Category / Reason |
|---:|---|
| 35 | Floating-point generators (`Float64Range`: 27, `Float64`: 3, `Float32`: 2, `Float32Min`: 2, `Float64Min`: 1) |
| 14 | `rapid.Check` closures capturing outer variables (free variables in `*ssa.MakeClosure`) |
| 11 | Stack/struct allocations & field pointers (`*ssa.Alloc`, `*ssa.FieldAddr`: `*int`, `*uint64`, `*geom.XY`, `*opencdc.Record`, etc.) |
| 7 | Slices & slice generators (`*ssa.MakeSlice`: 3, `SliceOfN`: 2, `SliceOf`: 1, nil slice/options constants: 4) |
| 4 | Strings & string generators (`rapid.String`: 3, `rapid.StringMatching`: 1) |
| 2 | `rapid.Filter` combinator |
| 2 | Dependent / non-constant bounds in `rapid.IntRange` |
| 1 | Unconfirmed concrete replay (`t.Skip()` before `rapid.Check`) |
| 1 | Package globals (`*ssa.Global`) |

---

## 3. Data-Driven Adjustments to v0.2 Priorities

Comparing the tentative v0.2 priority list against real-world blockers:

1. **Discovery & Closure Captures (high ROI, small effort — add before/alongside #1)**
   - **14/87 (16%)** of real properties failed immediately because the `rapid.Check` callback captured an outer variable, and `deadset-go` had 0 discovered tests because it uses subtests/helpers. Supporting `rapid.MakeCheck`, `t.Run` subtests, and constant/immutable closure captures unlocks a large chunk of real tests cheaply.
2. **Dependent Generator Bounds (`rapid.IntRange(lo, hi)` with symbolic bounds)**
   - Directly observed in real tests (`non-constant bounds in rapid.IntRange`), and essential for realistic constrained inputs.
3. **Bounded Loops & Stack-Allocated Locals (`*ssa.Alloc` for scalars/structs)**
   - Even simple Go tests emit `*ssa.Alloc` for `*int`/`*uint64` locals and struct literals (`*ssa.FieldAddr`). Modeling local scalar/struct memory unlocks both iterative algorithms and domain models.
4. **Bounded Slices + Strings & Byte Operations**
   - Unlocks collections, parsers, and the `editlab` (`TestBuggyEdit`) milestone (`file = "aaa", old = "aa", replacement = ""`).
5. **Standard-Library Models & `rapid.Filter`**
   - Modeling `strings.*` (`Index`, `Count`, `Replace`, `Contains`, `HasPrefix`/`HasSuffix`) and `rapid.Filter` directly unlocks `editlab` and real-world text/parser tests.
6. **Floating-Point Generators (optional / domain-dependent)**
   - Dominated `go-topology-suite` (35/87), though SMT-LIB2 `QF_FP` is slower than `QF_BV` and not required for the `editlab` milestone.
