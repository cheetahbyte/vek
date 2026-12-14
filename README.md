# Vek

Vek is a solver-backed symbolic execution companion for [`pgregory.net/rapid`](https://pkg.go.dev/pgregory.net/rapid) property-based tests in Go. It analyzes unmodified `rapid.Check` and `rapid.MakeCheck` tests using Go static single assignment (SSA) intermediate representation and Z3 over SMT-LIB2 without CGo, then confirms every reported failure through concrete Rapid replay.

## Prerequisites

- Go 1.24 or later
- [Z3](https://github.com/Z3Prover/z3) installed on your `PATH` (or specified with `--z3` or the `VEK_Z3` environment variable)

On macOS with Homebrew, install Z3:

```sh
brew install z3
```

## Install

Build the `vek` binary from source:

```sh
go install github.com/cheetahbyte/vek/cmd/vek@latest
```

## Run Vek

Run `vek` against any Go package pattern containing `rapid.Check` or `rapid.MakeCheck` tests:

```sh
vek ./...
```

Pass `--json` to emit machine-readable results with per-property durations and details:

```sh
vek --json ./...
```

### Example output

Given an unmodified Rapid test:

```go
func TestCalculate(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		x := rapid.Int32().Draw(t, "x")
		if Calculate(x) < 0 {
			t.Fatal("unexpected negative result")
		}
	})
}

func Calculate(x int32) int32 {
	if x == 847291537 {
		return -1
	}
	return 42
}
```

Running `vek ./...` finds the counterexample symbolically and replays it against the unmodified test via Rapid's `-rapid.failfile` flag:

```text
FAIL    TestCalculate
  calculate_test.go:4

  Counterexample:
    x = 847291537

  Reason: unexpected negative result
  Concrete replay: confirmed
```

## Verification outcomes

Vek classifies every discovered property into one of four explicit outcomes:

| Outcome | Meaning |
| --- | --- |
| `FAIL` | Symbolic execution found a failing input, and concrete Rapid replay confirmed it. |
| `PROVEN` | All supported paths were exhaustively verified with at least one satisfiable non-skipped path. |
| `BOUNDED` | No failure was found within stated bounds (such as loop limits or bounded string and slice lengths). |
| `UNKNOWN` | Analysis encountered an unsupported operation, vacuous preconditions, an unconfirmed replay, or an exhausted budget. |

Vek never silently skips unsupported operations and never reports `FAIL` without concrete replay confirmation.

## Current status and scope

Vek is an early research prototype. Currently supported features:

- Fixed-width signed and unsigned Go integers (`int8` through `int64`, `uint8` through `uint64`, `int`, `uint`, `byte`, `uintptr`), exact wraparound arithmetic, shifts, bitwise operations, conversions, and division-by-zero checks
- Booleans, comparisons, branches, direct calls to pure helper functions, and read-only closure captures
- Local scalar and struct allocations, pointers, and field operations
- Bounded arrays, bounded slices, and bounded ASCII byte-level strings
- Rapid generators: `Bool`, `Byte`, `Int*`, `Uint*`, `Uintptr` (including `Min`, `Max`, and dependent `Range` bounds), `Filter`, `String`, `StringN`, `SampledFrom`, `SliceOf`, `SliceOfN`, and `Custom`
- Standard library models for `strings.Index`, `strings.LastIndex`, `strings.Count`, `strings.Contains`, `strings.HasPrefix`, `strings.HasSuffix`, `strings.Replace`, and `strings.ReplaceAll`

Currently unsupported features report `UNKNOWN`, including floating-point numbers, maps, interfaces, reflection, concurrency, general unbounded loops, and most standard library packages.

## Run tests

Run the unit, acceptance, and differential soundness test suites:

```sh
go test -count=1 ./...
```

Run the Rapid vs. Vek mutation benchmark:

```sh
go run ./benchmarks/mutation
```

See [benchmarks/v02-report.md](benchmarks/v02-report.md) for current benchmark results.
