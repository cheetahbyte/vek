package smt

import (
	"bufio"
	"fmt"
	"io"
	"strconv"
	"strings"
)

// sexpr represents a parsed SMT-LIB2 S-expression.
type sexpr struct {
	atom string
	list []sexpr
}

func (s sexpr) isAtom() bool { return s.list == nil }

// readSExpr reads a single balanced S-expression from r.
func readSExpr(r *bufio.Reader) (sexpr, error) {
	skipWS(r)
	ch, err := r.ReadByte()
	if err != nil {
		return sexpr{}, err
	}
	switch ch {
	case '(':
		var items []sexpr
		for {
			skipWS(r)
			next, err := r.Peek(1)
			if err != nil {
				return sexpr{}, err
			}
			if next[0] == ')' {
				_, _ = r.ReadByte()
				return sexpr{list: items}, nil
			}
			item, err := readSExpr(r)
			if err != nil {
				return sexpr{}, err
			}
			items = append(items, item)
		}
	case '"':
		var b strings.Builder
		b.WriteByte('"')
		for {
			c, err := r.ReadByte()
			if err != nil {
				return sexpr{}, err
			}
			b.WriteByte(c)
			if c == '"' {
				// SMT-LIB2 escapes quotes by doubling "".
				next, err := r.Peek(1)
				if err == nil && next[0] == '"' {
					_, _ = r.ReadByte()
					b.WriteByte('"')
					continue
				}
				return sexpr{atom: b.String()}, nil
			}
		}
	case '|':
		var b strings.Builder
		b.WriteByte('|')
		for {
			c, err := r.ReadByte()
			if err != nil {
				return sexpr{}, err
			}
			b.WriteByte(c)
			if c == '|' {
				return sexpr{atom: b.String()}, nil
			}
		}
	default:
		var b strings.Builder
		b.WriteByte(ch)
		for {
			c, err := r.ReadByte()
			if err == io.EOF {
				break
			}
			if err != nil {
				return sexpr{}, err
			}
			if isDelim(c) {
				_ = r.UnreadByte()
				break
			}
			b.WriteByte(c)
		}
		return sexpr{atom: b.String()}, nil
	}
}

func skipWS(r *bufio.Reader) {
	for {
		c, err := r.ReadByte()
		if err != nil {
			return
		}
		if c == ';' {
			// Skip SMT-LIB2 line comment.
			for {
				cc, err := r.ReadByte()
				if err != nil || cc == '\n' {
					break
				}
			}
			continue
		}
		if c != ' ' && c != '\t' && c != '\r' && c != '\n' {
			_ = r.UnreadByte()
			return
		}
	}
}

func isDelim(c byte) bool {
	return c == ' ' || c == '\t' || c == '\r' || c == '\n' || c == '(' || c == ')' || c == ';'
}

// parseSMTValue converts an SMT-LIB2 value S-expression into a Value for the expected Sort.
func parseSMTValue(s sexpr, sort Sort) (Value, error) {
	switch sort.Kind {
	case SortBool:
		if !s.isAtom() {
			return Value{}, fmt.Errorf("expected bool atom, got list")
		}
		switch s.atom {
		case "true":
			return Value{Sort: sort, Bool: true}, nil
		case "false":
			return Value{Sort: sort, Bool: false}, nil
		default:
			return Value{}, fmt.Errorf("unexpected bool value %q", s.atom)
		}
	case SortBV:
		if s.isAtom() {
			switch {
			case strings.HasPrefix(s.atom, "#x"):
				u, err := strconv.ParseUint(s.atom[2:], 16, 64)
				if err != nil {
					return Value{}, fmt.Errorf("parse hex bv %q: %w", s.atom, err)
				}
				return Value{Sort: sort, Uint64: maskBits(u, sort.Width)}, nil
			case strings.HasPrefix(s.atom, "#b"):
				u, err := strconv.ParseUint(s.atom[2:], 2, 64)
				if err != nil {
					return Value{}, fmt.Errorf("parse bin bv %q: %w", s.atom, err)
				}
				return Value{Sort: sort, Uint64: maskBits(u, sort.Width)}, nil
			default:
				return Value{}, fmt.Errorf("unexpected bv atom %q", s.atom)
			}
		}
		// (_ bv<dec> <width>)
		if len(s.list) == 3 && s.list[0].isAtom() && s.list[0].atom == "_" &&
			s.list[1].isAtom() && strings.HasPrefix(s.list[1].atom, "bv") {
			u, err := strconv.ParseUint(s.list[1].atom[2:], 10, 64)
			if err != nil {
				return Value{}, fmt.Errorf("parse indexed bv %q: %w", s.list[1].atom, err)
			}
			return Value{Sort: sort, Uint64: maskBits(u, sort.Width)}, nil
		}
		return Value{}, fmt.Errorf("unexpected bv value expression")
	default:
		return Value{}, fmt.Errorf("unsupported sort %v", sort)
	}
}
