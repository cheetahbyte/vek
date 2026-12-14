package smt

import (
	"bufio"
	"bytes"
	"context"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"strings"
	"time"
)

// Status is the result of a check-sat query.
type Status int

const (
	StatusSat Status = iota
	StatusUnsat
	StatusUnknown
)

func (s Status) String() string {
	switch s {
	case StatusSat:
		return "sat"
	case StatusUnsat:
		return "unsat"
	case StatusUnknown:
		return "unknown"
	default:
		return "invalid"
	}
}

// Value holds a concrete value extracted from an SMT model.
type Value struct {
	Sort   Sort
	Bool   bool
	Uint64 uint64 // raw bit-pattern for SortBV
}

// Signed returns the two's-complement signed int64 value for a bitvector Value.
func (v Value) Signed() int64 {
	return SignExtendValue(v.Uint64, v.Sort.Width)
}

// Solver is the incremental SMT solver interface used by the symbolic executor.
type Solver interface {
	Push() error
	Pop() error
	DeclareConst(v Var) error
	Assert(e Expr) error
	CheckSat(ctx context.Context) (Status, error)
	GetValues(ctx context.Context, vars []Var) (map[string]Value, error)
	Close() error
}

// FindZ3 locates the z3 binary via explicit path, VEK_Z3 env var, PATH, or common install locations.
func FindZ3(explicit string) (string, error) {
	if explicit != "" {
		if _, err := os.Stat(explicit); err != nil {
			return "", fmt.Errorf("z3 not found at %q: %w", explicit, err)
		}
		return explicit, nil
	}
	if env := os.Getenv("VEK_Z3"); env != "" {
		if _, err := os.Stat(env); err != nil {
			return "", fmt.Errorf("VEK_Z3=%q not found: %w", env, err)
		}
		return env, nil
	}
	if p, err := exec.LookPath("z3"); err == nil {
		return p, nil
	}
	for _, candidate := range []string{
		"/opt/homebrew/bin/z3",
		"/usr/local/bin/z3",
		"/usr/bin/z3",
	} {
		if info, err := os.Stat(candidate); err == nil && !info.IsDir() {
			return candidate, nil
		}
	}
	return "", errors.New("z3 binary not found in PATH or standard locations (install z3 or set VEK_Z3 / --z3)")
}

// Z3 is a persistent incremental Z3 solver speaking SMT-LIB2 over stdin/stdout.
type Z3 struct {
	cmd    *exec.Cmd
	stdin  io.WriteCloser
	stdout *bufio.Reader
	stderr bytes.Buffer

	// declared tracks declared variable names per push/pop scope.
	declared []map[string]struct{}
	closed   bool
}

// Z3Options configures a Z3 subprocess session.
type Z3Options struct {
	BinaryPath   string
	QueryTimeout time.Duration // per check-sat timeout (default 5s)
}

// NewZ3 starts a new persistent Z3 subprocess in SMT-LIB2 incremental mode.
func NewZ3(opts Z3Options) (*Z3, error) {
	bin, err := FindZ3(opts.BinaryPath)
	if err != nil {
		return nil, err
	}
	timeout := opts.QueryTimeout
	if timeout <= 0 {
		timeout = 5 * time.Second
	}

	cmd := exec.Command(bin, "-in", "-smt2")
	stdin, err := cmd.StdinPipe()
	if err != nil {
		return nil, fmt.Errorf("z3 stdin pipe: %w", err)
	}
	stdoutPipe, err := cmd.StdoutPipe()
	if err != nil {
		return nil, fmt.Errorf("z3 stdout pipe: %w", err)
	}

	z := &Z3{
		cmd:      cmd,
		stdin:    stdin,
		stdout:   bufio.NewReader(stdoutPipe),
		declared: []map[string]struct{}{make(map[string]struct{})},
	}
	cmd.Stderr = &z.stderr

	if err := cmd.Start(); err != nil {
		return nil, fmt.Errorf("start z3 (%s): %w", bin, err)
	}

	initCmds := fmt.Sprintf("(set-option :produce-models true)\n(set-option :timeout %d)\n(set-logic QF_BV)\n", timeout.Milliseconds())
	if _, err := io.WriteString(z.stdin, initCmds); err != nil {
		_ = z.Close()
		return nil, fmt.Errorf("init z3: %w", err)
	}
	return z, nil
}

func (z *Z3) isDeclared(name string) bool {
	for i := len(z.declared) - 1; i >= 0; i-- {
		if _, ok := z.declared[i][name]; ok {
			return true
		}
	}
	return false
}

// DeclareConst declares v in the current scope if not already declared in an enclosing scope.
func (z *Z3) DeclareConst(v Var) error {
	if z.isDeclared(v.Name) {
		return nil
	}
	z.declared[len(z.declared)-1][v.Name] = struct{}{}
	_, err := fmt.Fprintf(z.stdin, "(declare-const %s %s)\n", v.Name, v.Sort_.SMT())
	return err
}

// Push opens a new incremental assertion scope.
func (z *Z3) Push() error {
	z.declared = append(z.declared, make(map[string]struct{}))
	_, err := io.WriteString(z.stdin, "(push 1)\n")
	return err
}

// Pop closes the most recent incremental assertion scope.
func (z *Z3) Pop() error {
	if len(z.declared) <= 1 {
		return errors.New("smt: pop on empty stack")
	}
	z.declared = z.declared[:len(z.declared)-1]
	_, err := io.WriteString(z.stdin, "(pop 1)\n")
	return err
}

// Assert adds a boolean constraint to the current scope.
func (z *Z3) Assert(e Expr) error {
	_, err := fmt.Fprintf(z.stdin, "(assert %s)\n", e.SMT())
	return err
}

// CheckSat checks satisfiability of the current assertion stack.
func (z *Z3) CheckSat(ctx context.Context) (Status, error) {
	if err := ctx.Err(); err != nil {
		return StatusUnknown, err
	}
	if _, err := io.WriteString(z.stdin, "(check-sat)\n"); err != nil {
		return StatusUnknown, fmt.Errorf("z3 write check-sat: %w", err)
	}

	expr, err := z.readResponse(ctx)
	if err != nil {
		return StatusUnknown, err
	}
	if !expr.isAtom() {
		if len(expr.list) >= 2 && expr.list[0].isAtom() && expr.list[0].atom == "error" {
			return StatusUnknown, fmt.Errorf("z3 error: %s", strings.Trim(expr.list[1].atom, `"`))
		}
		return StatusUnknown, fmt.Errorf("z3 unexpected check-sat response")
	}
	switch expr.atom {
	case "sat":
		return StatusSat, nil
	case "unsat":
		return StatusUnsat, nil
	case "unknown":
		return StatusUnknown, nil
	default:
		return StatusUnknown, fmt.Errorf("z3 unexpected check-sat atom %q", expr.atom)
	}
}

// GetValues retrieves model assignments for vars after CheckSat returned StatusSat.
func (z *Z3) GetValues(ctx context.Context, vars []Var) (map[string]Value, error) {
	result := make(map[string]Value, len(vars))
	if len(vars) == 0 {
		return result, nil
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}

	var b strings.Builder
	b.WriteString("(get-value (")
	for i, v := range vars {
		if i > 0 {
			b.WriteByte(' ')
		}
		b.WriteString(v.Name)
	}
	b.WriteString("))\n")

	if _, err := io.WriteString(z.stdin, b.String()); err != nil {
		return nil, fmt.Errorf("z3 write get-value: %w", err)
	}

	expr, err := z.readResponse(ctx)
	if err != nil {
		return nil, err
	}
	if expr.isAtom() {
		return nil, fmt.Errorf("z3 unexpected get-value atom %q", expr.atom)
	}
	if len(expr.list) >= 2 && expr.list[0].isAtom() && expr.list[0].atom == "error" {
		return nil, fmt.Errorf("z3 get-value error: %s", strings.Trim(expr.list[1].atom, `"`))
	}

	sortByName := make(map[string]Sort, len(vars))
	for _, v := range vars {
		sortByName[v.Name] = v.Sort_
	}

	for _, pair := range expr.list {
		if len(pair.list) != 2 || !pair.list[0].isAtom() {
			return nil, fmt.Errorf("z3 malformed get-value pair")
		}
		name := pair.list[0].atom
		sort, ok := sortByName[name]
		if !ok {
			continue
		}
		val, err := parseSMTValue(pair.list[1], sort)
		if err != nil {
			return nil, fmt.Errorf("z3 parse value for %s: %w", name, err)
		}
		result[name] = val
	}
	return result, nil
}

func (z *Z3) readResponse(ctx context.Context) (sexpr, error) {
	type res struct {
		expr sexpr
		err  error
	}
	ch := make(chan res, 1)
	go func() {
		e, err := readSExpr(z.stdout)
		ch <- res{expr: e, err: err}
	}()

	select {
	case r := <-ch:
		if r.err != nil {
			stderrMsg := strings.TrimSpace(z.stderr.String())
			if stderrMsg != "" {
				return sexpr{}, fmt.Errorf("z3 read: %w (stderr: %s)", r.err, stderrMsg)
			}
			return sexpr{}, fmt.Errorf("z3 read: %w", r.err)
		}
		return r.expr, nil
	case <-ctx.Done():
		_ = z.Close()
		return sexpr{}, ctx.Err()
	}
}

// Close terminates the Z3 subprocess.
func (z *Z3) Close() error {
	if z.closed {
		return nil
	}
	z.closed = true
	_, _ = io.WriteString(z.stdin, "(exit)\n")
	_ = z.stdin.Close()
	if z.cmd.Process != nil {
		done := make(chan error, 1)
		go func() { done <- z.cmd.Wait() }()
		select {
		case <-done:
		case <-time.After(500 * time.Millisecond):
			_ = z.cmd.Process.Kill()
			<-done
		}
	}
	return nil
}
