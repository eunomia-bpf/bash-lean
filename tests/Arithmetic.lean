import BashLean.Semantics.Arithmetic
import BashLean.Semantics.ArithReplay

/-! Differential checks for verified 64-bit shell arithmetic expansion
(`$(( ... ))`), against the values Bash 5.2 produces for the same
expressions. Checks drive `evalArithText` / `evalArithTextString` /
`parseNumber` / `parseArith` directly; assignment checks thread the
`Env` so later evaluations see earlier writes. -/

open BashLean.Semantics BashLean.OS

namespace ArithmeticTests

/-- The value of an expression evaluated in an empty environment. -/
def value (src : String) : Option Int :=
  (evalArithTextOk [] src).map Prod.fst

/-- The `(value, environment)` pair of an expression in an
environment, or `none` when Bash would error. -/
def inEnv (env : Env) (src : String) : Option (Int × Env) :=
  evalArithTextOk env src

-- Precedence and associativity.
#guard value "1 + 2 * 3" = some 7
#guard value "(1 + 2) * 3" = some 9
#guard value "10 - 4 - 3" = some 3
#guard value "2 * 3 ** 2" = some 18
#guard value "2 ** 3 * 4" = some 32
#guard value "2 ** 3 ** 2" = some 512
#guard value "-2 ** 2" = some 4
#guard value "(-2) ** 3" = some (-8)
#guard value "1 << 2 + 1" = some 8
#guard value "1 + 2 << 1" = some 6
#guard value "1 < 2 == 1" = some 1
#guard value "1 || 0 && 0" = some 1
#guard value "1 & 2 == 2" = some 1
#guard value "1 ^ 2 & 3" = some 3
#guard value "1 | 2 ^ 3" = some 1
#guard value "5, 6, 7" = some 7
#guard value "0 ? 1, 2 : 3" = some 3
#guard value "1 ? 1, 2 : 3" = some 2
#guard value "1 ? 2 : 3 ? 4 : 5" = some 2
#guard value "0 ? 2 : 0 ? 4 : 5" = some 5

-- Unary operators.
#guard value "--5" = some 5
#guard value "++5" = some 5
#guard value "+-5" = some (-5)
#guard value "~5" = some (-6)
#guard value "~0" = some (-1)
#guard value "!0" = some 1
#guard value "!7" = some 0
#guard value "- -5" = some 5

-- Numeric literals: decimal, octal, hex, and base#digits.
#guard value "010" = some 8
#guard value "017" = some 15
#guard value "00" = some 0
#guard value "0x10" = some 16
#guard value "0XaF" = some 175
#guard value "0x" = some 0
#guard value "16#ff" = some 255
#guard value "2#1010" = some 10
#guard value "10#19" = some 19
#guard value "36#z" = some 35
#guard value "64#10" = some 64
#guard value "08" = none
#guard value "08#17" = none
#guard value "65#10" = none
#guard value "1#1" = none
#guard value "2#" = none
#guard value "10#" = none
#guard value "2#102" = none
#guard value "1x" = none

-- Wrapping into signed 64 bits.
#guard value "9223372036854775807 + 1" = some (-9223372036854775808)
#guard value "-9223372036854775808 - 1" = some 9223372036854775807
#guard value "18446744073709551615" = some (-1)
#guard value "18446744073709551616" = some 0
#guard value "2 ** 63" = some (-9223372036854775808)
#guard value "2 ** 64" = some 0
#guard value "10 ** 20" = some 7766279631452241920
#guard value "4611686018427387904 * 4" = some 0
#guard value "-9223372036854775808 / -1" = some (-9223372036854775808)
#guard value "-9223372036854775808 % -1" = some 0

-- Truncated division and remainder; division by zero is an error.
#guard value "-5 / 2" = some (-2)
#guard value "-5 % 2" = some (-1)
#guard value "5 % -2" = some 1
#guard value "-5 % -2" = some (-1)
#guard value "10 / 3" = some 3
#guard value "-10 / 3" = some (-3)
#guard value "-10 % 3" = some (-1)
#guard value "1 / 0" = none
#guard value "1 % 0" = none

-- Shifts: count masked modulo 64, right shift arithmetic.
#guard value "1 << 64" = some 1
#guard value "1 << 65" = some 2
#guard value "1 << -1" = some (-9223372036854775808)
#guard value "8 >> -1" = some 0
#guard value "-8 >> -1" = some (-1)
#guard value "-8 >> 1" = some (-4)
#guard value "-1 >> 1" = some (-1)
#guard value "256 >> 8" = some 1

-- Exponentiation.
#guard value "0 ** 0" = some 1
#guard value "0 ** 5" = some 0
#guard value "2 ** 0" = some 1
#guard value "(-1) ** 5" = some (-1)
#guard value "2 ** -1" = none
#guard value "5 ** -1" = none

-- Bitwise and logical operators.
#guard value "5 & 3" = some 1
#guard value "5 | 3" = some 7
#guard value "5 ^ 3" = some 6
#guard value "-1 & 255" = some 255
#guard value "1 && 2" = some 1
#guard value "0 || 7" = some 1
#guard value "0 && 1" = some 0
#guard value "1 < 2" = some 1
#guard value "2 <= 2" = some 1
#guard value "3 == 3" = some 1
#guard value "3 != 3" = some 0
#guard value "3 > 2" = some 1
#guard value "3 >= 4" = some 0

-- Short-circuiting and lazy ternary branches.
#guard value "0 && 1 / 0" = some 0
#guard value "1 || 1 / 0" = some 1
#guard value "0 ? 1 / 0 : 5" = some 5
#guard value "1 ? 10 : 1 / 0" = some 10

-- Variables: unset and non-numeric values are 0; text is re-parsed.
#guard value "X" = some 0
#guard value "X + 1" = some 1
#guard inEnv [("A", "1+2")] "A" = some (3, [("A", "1+2")])
#guard inEnv [("A", "1+2")] "A * 2" = some (6, [("A", "1+2")])
#guard inEnv [("A", " 5")] "A" = some (5, [("A", " 5")])
#guard inEnv [("A", "0x10")] "A" = some (16, [("A", "0x10")])
#guard inEnv [("A", "010")] "A" = some (8, [("A", "010")])
#guard inEnv [("A", "foo")] "A" = some (0, [("A", "foo")])
#guard inEnv [("A", "08")] "A" = none
#guard inEnv [("A", "1+")] "A" = none

-- Assignments write decimal text back, threading the environment.
#guard inEnv [] "x=1, x+=2" = some (3, [("x", "3")])
#guard inEnv [] "a=b=4" = some (4, [("b", "4"), ("a", "4")])
#guard inEnv [("x", "3")] "x++" = some (3, [("x", "4")])
#guard inEnv [("x", "3")] "++x" = some (4, [("x", "4")])
#guard inEnv [("x", "4")] "x--" = some (4, [("x", "3")])
#guard inEnv [] "y+=3" = some (3, [("y", "3")])
#guard inEnv [("x", "2")] "x <<= 3" = some (16, [("x", "16")])
#guard inEnv [("x", "-8")] "x >>= 1" = some (-4, [("x", "-4")])
#guard inEnv [("x", "10")] "x %= 3" = some (1, [("x", "1")])
#guard inEnv [("x", "7")] "x /= 2" = some (3, [("x", "3")])
#guard inEnv [("x", "5")] "x &= 6" = some (4, [("x", "4")])
#guard inEnv [("x", "5")] "x |= 4" = some (5, [("x", "5")])
#guard inEnv [("x", "5")] "x ^= 6" = some (3, [("x", "3")])
#guard inEnv [("x", "1")] "x /= 0" = none
#guard inEnv [] "x++ * 2" = some (0, [("x", "1")])
#guard inEnv [("x", "1")] "x+++1" = some (2, [("x", "2")])
#guard inEnv [("A", "1+2")] "A += 1" = some (4, [("A", "4")])
#guard inEnv [("Q", "foo")] "Q++" = some (0, [("Q", "1")])
#guard inEnv [("Q", "08")] "Q++" = none

-- Ternary with assignment, and the assignment-on-non-variable error.
#guard inEnv [] "1 ? a=2 : 3" = some (2, [("a", "2")])
#guard inEnv [] "0 ? 1 : a=2" = none
#guard inEnv [] "(x=5) + 1" = some (6, [("x", "5")])

-- Empty expansion is 0; `()` and trailing tokens are errors.
#guard value "" = some 0
#guard value "   " = some 0
#guard value "()" = none
#guard value "1 2" = none
#guard value "1 +" = none

-- Arithmetic whitespace is space, tab and newline only. A
-- carriage return, vertical tab or form feed is an invalid
-- operator wherever it appears, so the expansion is rejected;
-- the sign-run forms show the same matrix after a `++` pair.
#guard value "1 + 2" = some 3
#guard value "1\t+ 2" = some 3
#guard value "1\n+ 2" = some 3
#guard value "1\r+ 2" = none
#guard value "1\u000B+ 2" = none
#guard value "1\u000C+ 2" = none
#guard value "1\r++2" = none
#guard value "\r1" = none
#guard value "1\r" = none
#guard value "1++\r2" = none
#guard value "1++2" = some 3
#guard value "1++\t2" = some 3
#guard value "1++\n2" = some 3
#guard value "1 + + 2" = some 3
#guard evalArithTextString [] "1\t+ 2" = some ("3", [])
#guard evalArithTextString [] "1\r+ 2" = none

-- String form splices the decimal value.
#guard evalArithTextString [] "1 + 2" = some ("3", [])
#guard evalArithTextString [] "x=41+1" = some ("42", [("x", "42")])

-- Bases above 36: uppercase letters are digits 36-61, lowercase
-- stay 10-35, and `@`/`_` are 62/63.
#guard evalArithTextOk [] "62#A" = some (36, [])
#guard evalArithTextOk [] "62#Z" = some (61, [])
#guard evalArithTextOk [] "37#Z" = none
#guard evalArithTextOk [] "37#A" = some (36, [])
#guard evalArithTextOk [] "63#@" = some (62, [])
#guard evalArithTextOk [] "64#_" = some (63, [])
#guard evalArithTextOk [] "62#@" = none
#guard evalArithTextOk [] "62#AA" = some (2268, [])
#guard parseNumber "64#@" = some 62
#guard parseNumber "64#_" = some 63
#guard parseNumber "62#A" = some 36

-- A variable whose text names itself does not recurse forever.
#guard inEnv [("self", "self")] "self" = none

-- Prefix sign runs group their pairs from the right.
#guard inEnv [("y", "-3")] "---y" = some (4, [("y", "-4")])
#guard inEnv [("y", "5")] "---y" = some (-4, [("y", "4")])
#guard inEnv [("y", "5")] "----y" = some (4, [("y", "4")])
#guard inEnv [("y", "5")] "++-y" = some (-5, [("y", "5")])
#guard inEnv [("y", "5")] "--++y" = some (6, [("y", "6")])

-- Sign runs after a number split into binary and unary signs.
#guard inEnv [] "1--1" = some (2, [])
#guard inEnv [] "1++1" = some (2, [])
#guard inEnv [] "1---1" = some (0, [])

-- A doubled postfix before a number splits into signs.
#guard inEnv [("x", "5")] "x+++++0x1F" = some (36, [("x", "6")])
#guard inEnv [("x", "5")] "x++++1" = some (6, [("x", "6")])
#guard inEnv [("x", "5")] "x++ ++1" = some (6, [("x", "6")])
#guard inEnv [("x", "5")] "x++ ++ 1" = some (6, [("x", "6")])
#guard inEnv [("x", "5")] "x++ + ++x" = some (12, [("x", "7")])
#guard inEnv [("x", "5")] "x++++" = none
#guard inEnv [("x", "5")] "x+++" = none
#guard inEnv [("x", "5")] "x++ ++ x" = none
#guard inEnv [("x", "5")] "x++++x" = none

-- Exponentiation wraps and survives huge exponents.
#guard evalArithTextOk [] "2 ** 63" = some (-9223372036854775808, [])
#guard evalArithTextOk [] "3 ** 41" = some (-420491770248316829, [])
#guard evalArithTextOk [] "2 ** 9223372036854775807" = some (0, [])

-- A `++`/`--` pair directly after a number: a name start after the
-- pair is a syntax error; anything else makes only the first sign
-- an operator, and a further pair may still prefix a name.
-- After one binary sign and a space, `++`/`--` before a name is a
-- prefix increment (Bash lexes the pair once a unary operator can
-- follow), not two unary signs; before a number it stays two signs.
#guard inEnv [("N", "1")] "N+ ++N" = some (3, [("N", "2")])
#guard inEnv [("N", "1")] "N- --N" = some (1, [("N", "0")])
#guard inEnv [("N", "1")] "N+ -- N" = some (1, [("N", "0")])
#guard inEnv [("N", "1")] "N+ ++ N" = some (3, [("N", "2")])
#guard inEnv [("N", "1")] "N+ --N" = some (1, [("N", "0")])
#guard inEnv [("N", "1")] "N- ++N" = some (-1, [("N", "2")])
#guard inEnv [("N", "1")] "N+++N" = some (3, [("N", "2")])
#guard inEnv [("N", "1")] "N+++ N" = some (3, [("N", "2")])
#guard inEnv [("N", "1")] "1+ ++N" = some (3, [("N", "2")])
#guard inEnv [("N", "1")] "(1)+ ++N" = some (3, [("N", "2")])
#guard inEnv [("N", "1")] "N * ++N" = some (2, [("N", "2")])
#guard inEnv [("N", "1")] "N++ + ++N" = some (4, [("N", "3")])
#guard inEnv [("N", "1")] "N+ + ++N" = some (3, [("N", "2")])
#guard inEnv [("N", "1")] "N+ ++ ++N" = some (3, [("N", "2")])
#guard inEnv [("N", "1")] "N+ -- ++N" = some (3, [("N", "2")])
#guard inEnv [("N", "1")] "N+ ++ --N" = some (1, [("N", "0")])
#guard inEnv [("N", "1")] "N+ +++N" = some (3, [("N", "2")])
#guard inEnv [("N", "1")] "N+ ----N" = some (1, [("N", "0")])
#guard inEnv [("N", "1")] "N+ ++N[0]" = some (3, [("N", "2")])
#guard inEnv [("N", "1")] "N+ ++N[1]" = some (2, [("N", "1")])
#guard inEnv [("N", "1")] "N+ ++N + 1" = some (4, [("N", "2")])
#guard inEnv [("N", "1")] "N+ ++1" = some (2, [("N", "1")])
#guard inEnv [("N", "1")] "N+ --1" = some (2, [("N", "1")])
#guard inEnv [("N", "1")] "N+ +N" = some (2, [("N", "1")])
#guard inEnv [("N", "1")] "N+ ++(N)" = some (2, [("N", "1")])
#guard inEnv [("N", "1")] "N+ ++" = none
#guard inEnv [("N", "1")] "N+ ++N ++" = none
#guard parseArith "N+ ++N" = some (.add (.var "N") (.preInc "N"))
#guard parseArith "N- --N" = some (.sub (.var "N") (.preDec "N"))
#guard parseArith "N+ ++1" = some (.add (.var "N") (.pos (.pos (.lit 1))))
#guard inEnv [("B", "5")] "1++B" = none
#guard inEnv [("B", "5")] "1++ B" = none
#guard inEnv [("B", "5")] "1--B" = none
#guard inEnv [("B", "5")] "1 ++B" = none
#guard inEnv [("B", "5")] "1+++B" = some (7, [("B", "6")])
#guard inEnv [("B", "5")] "1++++B" = some (7, [("B", "6")])
#guard inEnv [("B", "5")] "1++1" = some (2, [("B", "5")])
#guard inEnv [("B", "5")] "1++(B)" = some (6, [("B", "5")])
#guard inEnv [("B", "5")] "1- -B" = some (6, [("B", "5")])
#guard inEnv [("B", "5")] "1++-B" = some (-4, [("B", "5")])
#guard inEnv [("B", "5")] "1---B" = some (-3, [("B", "4")])
#guard parseArith "1++B" = none
#guard parseArith "1+++B" = some (.add (.lit 1) (.preInc "B"))

-- A statically negative exponent is an error even in a branch
-- `&&`, `||` or `?:` never evaluates; a named exponent is not
-- flagged statically.
#guard value "0 && 2 ** -1" = none
#guard value "1 ? 255 : 2 ** -1" = none
#guard value "1 ? 2 ** -1 : 3" = none
#guard value "0 ? 2 ** -1 : 3" = none
-- Bash 5.2 fails at the skipped branch, before the assignment. Later versions do not.
#guard evalArithText [("B", "5")] "0 ? 2 ** -1 : (B = 2)" == .err [("B", "5")]
#guard value "1 || 2 ** -1" = none
#guard value "0 && 2 ** - 1" = none
#guard value "0 && 2 ** -+1" = none
#guard value "0 && 2 ** (-1)" = none
#guard value "0 && 2 ** -1 ** 2" = some 0
#guard value "0 && 2 ** 3 ** -1" = none
#guard value "0 && 2 ** -0" = some 0
#guard value "0 && 2 ** -1 + 2" = none
#guard value "2 ** - 1" = none
#guard inEnv [("X", "-1")] "0 && 2 ** X" = some (0, [("X", "-1")])
#guard inEnv [("X", "-1")] "0 && 2 ** -X" = some (0, [("X", "-1")])
#guard inEnv [("Y", "3")] "0 && 2 ** -Y" = some (0, [("Y", "3")])
#guard parseArith "0 && 2 ** -1" = some (.land (.lit 0) (.pow (.lit 2) (.neg (.lit 1))))
#guard parseArith "2 ** -1" = some (.pow (.lit 2) (.neg (.lit 1)))
#guard parseArith "2 ** -X" = some (.pow (.lit 2) (.neg (.var "X")))

-- A `++`/`--` pair after `)` follows the same rule as after a number:
-- only the first sign is an operator, and a pair before a name is an
-- error; `]` keeps its own rule, so `x[0]++1` stays an error.
#guard inEnv [("B", "5")] "(1)++1" = some (2, [("B", "5")])
#guard inEnv [("B", "5")] "(1)--1" = some (2, [("B", "5")])
#guard inEnv [("B", "5")] "(1)++B" = none
#guard inEnv [("B", "5")] "(1)++ B" = none
#guard inEnv [("B", "5")] "(1)+++B" = some (7, [("B", "6")])
#guard inEnv [("B", "5")] "(1)-- --B" = some (5, [("B", "4")])
#guard inEnv [("B", "5")] "(1)++ ++B" = some (7, [("B", "6")])
#guard inEnv [("B", "5")] "(1)++-B" = some (-4, [("B", "5")])
#guard inEnv [("B", "5")] "(1)++(B)" = some (6, [("B", "5")])
#guard inEnv [("x", "5")] "x[0]++1" = none
#guard parseArith "(1)++1" = some (.add (.lit 1) (.pos (.lit 1)))
#guard parseArith "(1)++B" = none

-- A constant exponent that folds to a negative value errors when
-- evaluation reaches the `**`, even inside a branch never evaluated
-- (gated by `gateNegExp`, without running the branch); a constant
-- exponent that folds non-negative evaluates normally, and a
-- division by zero in a skipped branch never runs.
#guard value "2 ** (1-2)" = none
#guard value "2 ** (0-1)" = none
#guard value "2 ** (1+1)" = some 4
#guard value "2 ** (2*2)" = some 16
#guard value "2 ** (8>>1)" = some 16
#guard value "2 ** ~-2" = some 2
#guard value "2 ** -2 ** 3" = none
#guard value "2 ** -2 ** 2" = some 16
#guard value "2 ** (2 ** -1)" = none
#guard value "2 ** ((1-2) ** 2)" = some 2
#guard value "2 ** (1, -1)" = none
#guard value "2 ** (1, 2)" = some 4
#guard value "2 ** (1/0)" = none
#guard value "0 && 2 ** (1-2)" = none
#guard value "0 && 2 ** (1/0)" = some 0
#guard value "1 ? 2 : 2 ** (1-2)" = none
#guard value "0 && 2 ** ((1-2) ** 2)" = some 0

-- A skipped `&&`, `||` or `?:` branch still errors on a `**`
-- exponent that folds, with every variable read as `0`, to a
-- negative value; no assignment or increment in the skipped
-- branch commits. Division and remainder by zero in the fold
-- yield the dividend, `&&`/`||`/`?:` fold only the selected
-- side, and a subscript index stays opaque.
#guard inEnv [("B", "2")] "1 || 2 ** ~B" = none
#guard inEnv [("B", "2")] "1 || 2 ** (B - 1)" = none
#guard inEnv [("B", "2")] "1 ? 1 : 2 ** --B" = none
#guard inEnv [("B", "2")] "1 || 2 ** (B=-1)" = none
#guard inEnv [("B", "2")] "1 || 2 ** -B" = some (1, [("B", "2")])
#guard inEnv [("B", "2")] "0 && 2 ** ~B" = none
#guard inEnv [("B", "2")] "1 || 2 ** (B - 2)" = none
#guard inEnv [("B", "2")] "1 || 2 ** ++B" = some (1, [("B", "2")])
#guard inEnv [("B", "2")] "1 || 2 ** (B-- - 1)" = none
#guard inEnv [("B", "2")] "1 || 2 ** (B+1)" = some (1, [("B", "2")])
#guard inEnv [("B", "2")] "1 || 2 ** (B+= -2)" = none
#guard inEnv [("B", "2")] "1 || 2 ** (B-=1)" = none
#guard inEnv [("B", "2")] "1 || 2 ** (B*=2)" = some (1, [("B", "2")])
#guard inEnv [("B", "2")] "1 || 2 ** (B/=0)" = some (1, [("B", "2")])
#guard inEnv [("B", "2")] "1 || 2 ** (B%=0)" = some (1, [("B", "2")])
#guard inEnv [("B", "2")] "1 || 2 ** (B&= -1)" = some (1, [("B", "2")])
#guard inEnv [("B", "2")] "1 || 2 ** (B|= -1)" = none
#guard inEnv [("B", "2")] "1 || 2 ** (B^= -1)" = none
#guard inEnv [("B", "2")] "1 || 2 ** (B[0] = -1)" = none
#guard inEnv [("B", "2")] "1 || 2 ** (B[2 ** -1] = 5)" = some (1, [("B", "2")])
#guard inEnv [("B", "2")] "1 || 2 ** (B[0] += 2 ** -1)" = none
#guard inEnv [("B", "2")] "1 || 2 ** --B[0]" = none
#guard inEnv [("B", "2")] "1 || 2 ** ++B[0]" = some (1, [("B", "2")])
#guard value "1 || 2 ** (1/0 - 1)" = some 1
#guard value "1 || 2 ** (1/0 - 2)" = none
#guard value "1 || 2 ** (2/0 - 2)" = some 1
#guard value "1 || 2 ** (2/0 - 3)" = none
#guard value "1 || 2 ** (3%0)" = some 1
#guard value "1 || 2 ** (3%0 - 1)" = none
#guard value "1 || 2 ** (5/0 - 5)" = some 1
#guard value "1 || 2 ** (5/0 - 6)" = none
#guard value "1 || 2 ** (1/0 * -1)" = none
#guard value "1 || 2 ** (1/0 * 2)" = some 1
#guard value "1 || 2 ** ((1/0) ? -1 : 1)" = none
#guard value "1 || 2 ** ((1/0) ? 1 : -1)" = some 1
#guard value "1 || 2 ** (3%0 ? 1 : -1)" = none
#guard value "1 || 2 ** ((X=5) ? -1 : 1)" = none
#guard value "1 || 2 ** ((X=0) ? -1 : 1)" = some 1
#guard value "1 || 2 ** (1 ? -1 : 1)" = none
#guard value "1 || 2 ** (0 ? -1 : 1)" = some 1
#guard value "1 || 2 ** (1 && -1)" = some 1
#guard value "1 || 2 ** (1 || -1)" = some 1
#guard value "1 || 2 ** ((2 ** -1) && 1)" = none
#guard value "1 || 2 ** ((2 ** -1) ? 1 : 2)" = none
#guard value "1 || 2 ** ((1, -1))" = none
#guard value "1 || 2 ** (2 ** (1/0 - 1))" = some 1
#guard value "1 || 2 ** (2 ** (1/0))" = some 1
#guard value "1 || 2 ** (X[1/0])" = some 1
#guard value "1 || 2 ** (X[2 ** -1])" = some 1
#guard value "0 && (1 && 2 ** -1)" = none
#guard value "1 || (0 ? 2 ** -1 : 3)" = none
#guard value "1 || (1 ? 3 : 2 ** -1)" = none
#guard value "1 || 2 ** (1 ? 2 : -1)" = some 1
#guard value "1 || 2 ** (0 ? 1 : -1)" = none
#guard parseArith "2 ** (1-2)" = some (.pow (.lit 2) (.sub (.lit 1) (.lit 2)))
#guard parseArith "2 ** (1+1)" = some (.pow (.lit 2) (.add (.lit 1) (.lit 1)))

-- Direct number and parse checks.
#guard parseNumber "0x10" = some 16
#guard parseNumber "08" = none
#guard parseNumber "16#ff" = some 255
#guard parseArith "1+2" = some (.add (.lit 1) (.lit 2))
#guard parseArith "2 ** 3 ** 2" = some (.pow (.lit 2) (.pow (.lit 3) (.lit 2)))
#guard parseArith "x++" = some (.postInc "x")
#guard parseArith "++x" = some (.preInc "x")
#guard parseArith "x <<= 3" = some (.shlAssign "x" (.lit 3))

-- Subscripted names: index `0` reads and writes the scalar,
-- every other index reads as `0`, and a write at index `-1` on
-- a set scalar writes the scalar, as in Bash's one-element array.
#guard inEnv [("x", "5")] "x[0]" = some (5, [("x", "5")])
#guard inEnv [("x", "5")] "x[00]" = some (5, [("x", "5")])
#guard inEnv [("x", "5")] "x[1]" = some (0, [("x", "5")])
#guard inEnv [("x", "5")] "x[-1]" = some (0, [("x", "5")])
#guard inEnv [("x", "5")] "x[1+1]" = some (0, [("x", "5")])
#guard inEnv [("x", "5"), ("i", "1")] "x[i]" = some (0, [("x", "5"), ("i", "1")])
#guard inEnv [] "unset[3]" = some (0, [])
#guard inEnv [("x", "5")] "x[0]+1" = some (6, [("x", "5")])
#guard inEnv [("x", "5")] "x[0] ** 2" = some (25, [("x", "5")])
#guard inEnv [("x", "5")] "x[0] ? 1 : 2" = some (1, [("x", "5")])
#guard inEnv [("x", "5")] "x[1,2]" = some (0, [("x", "5")])
#guard inEnv [("x", "5")] "x[0][0]" = none
#guard inEnv [("x", "5")] "x[ ]" = some (5, [("x", "5")])
-- Bash prints an error for these three, but uses the value 0 and continues.
#guard inEnv [("x", "5")] "x[]" = some (0, [("x", "5")])
#guard inEnv [("x", "5")] "x[@]" = some (0, [("x", "5")])
#guard inEnv [("x", "5")] "x[*]" = some (0, [("x", "5")])
#guard inEnv [("x", "5")] "x[08]" = none
#guard inEnv [("x", "5")] "x[1/0]" = none
#guard inEnv [("x", "5")] "x[2**-1]" = none
#guard inEnv [("x", "5")] "x[y=2]" = some (0, [("x", "5"), ("y", "2")])
#guard inEnv [("x", "5"), ("y", "0")] "x[y++]" = some (5, [("x", "5"), ("y", "1")])
#guard inEnv [("x", "5"), ("i", "0")] "x[i]++" = some (5, [("x", "6"), ("i", "0")])
#guard inEnv [("x", "5")] "x[0]++" = some (5, [("x", "6")])
#guard inEnv [("x", "5")] "x[1]++" = some (0, [("x", "5")])
#guard inEnv [("x", "5")] "x[-1]++" = some (0, [("x", "1")])
#guard inEnv [("x", "5")] "++x[0]" = some (6, [("x", "6")])
#guard inEnv [("x", "5")] "--x[1]" = some (-1, [("x", "5")])
#guard inEnv [("x", "5")] "++x[-1]" = some (1, [("x", "1")])
#guard inEnv [("x", "5")] "--x[-1]" = some (-1, [("x", "-1")])
#guard inEnv [("x", "5")] "x[-1]--" = some (0, [("x", "-1")])
#guard inEnv [("x", "5"), ("i", "0")] "x[i++]++" = some (5, [("x", "6"), ("i", "1")])
#guard inEnv [("x", "5"), ("i", "0")] "++x[i++]" = some (6, [("x", "6"), ("i", "1")])
#guard inEnv [("x", "5")] "x[0]=9" = some (9, [("x", "9")])
#guard inEnv [("x", "5")] "x[1]=9" = some (9, [("x", "5")])
#guard inEnv [("x", "5")] "x[-1]=9" = some (9, [("x", "9")])
#guard inEnv [("x", "5")] "x[0]+=2" = some (7, [("x", "7")])
#guard inEnv [("x", "5")] "x[1]+=2" = some (2, [("x", "5")])
#guard inEnv [("x", "5")] "x[-1]+=2" = some (2, [("x", "2")])
#guard inEnv [("x", "5")] "x[-2]-=1" = some (-1, [("x", "5")])
#guard inEnv [("x", "5"), ("i", "0")] "x[i]+=2" = some (7, [("x", "7"), ("i", "0")])
#guard inEnv [("x", "5")] "x[0]/=2" = some (2, [("x", "2")])
#guard inEnv [("x", "5")] "x[1]/=2" = some (0, [("x", "5")])
#guard inEnv [("x", "5")] "x[0]/=0" = none
#guard inEnv [("x", "5")] "x[0]-=2" = some (3, [("x", "3")])
#guard inEnv [("x", "5")] "x[0]*=2" = some (10, [("x", "10")])
#guard inEnv [("x", "5")] "x[0]%=3" = some (2, [("x", "2")])
#guard inEnv [("x", "5")] "x[0]<<=2" = some (20, [("x", "20")])
#guard inEnv [("x", "5")] "x[0]>>=1" = some (2, [("x", "2")])
#guard inEnv [("x", "5")] "x[0]&=6" = some (4, [("x", "4")])
#guard inEnv [("x", "5")] "x[0]|=4" = some (5, [("x", "5")])
#guard inEnv [("x", "5")] "x[0]^=6" = some (3, [("x", "3")])
#guard inEnv [("x", "5"), ("i", "0")] "x[i]=i++" = some (0, [("x", "5"), ("i", "1")])
#guard inEnv [("x", "5"), ("i", "0")] "x[i++]=i" = some (0, [("x", "0"), ("i", "1")])
#guard inEnv [("x", "5"), ("i", "0")] "x[i++]+=2" = some (7, [("x", "7"), ("i", "1")])
#guard inEnv [("x", "5"), ("i", "0")] "x[i]+=i++" = some (5, [("x", "5"), ("i", "1")])
#guard inEnv [("x", "5")] "x[0]=x[1]" = some (0, [("x", "0")])
#guard inEnv [("x", "5")] "x[1]=x[0]" = some (5, [("x", "5")])
#guard inEnv [("x", "5")] "x[0]+=x[0]" = some (10, [("x", "10")])
#guard inEnv [("x", "5")] "x[0]++ + x[0]" = some (11, [("x", "6")])
#guard parseArith "x[0]" = some (.subscript "x" (.lit 0))
#guard parseArith "x[i+1]" = some (.subscript "x" (.add (.var "i") (.lit 1)))
#guard parseArith "x[0]++" = some (.postIncSub "x" (.lit 0))
#guard parseArith "++x[0]" = some (.preIncSub "x" (.lit 0))
#guard parseArith "x[0]=9" = some (.assignSub "x" (.lit 0) (.lit 9))
#guard parseArith "x[0]+=2" = some (.addAssignSub "x" (.lit 0) (.lit 2))

-- Negative subscripts on a set scalar: every negative index reads
-- as `0` (Bash reports a bad subscript, which this boundary does
-- not carry), but a write at index exactly `-1` lands on the
-- scalar's single array element, so plain and compound writes and
-- increments update it, whether the index is a literal, a
-- computation, or a variable. A write below `-1` or on an unset
-- variable is rejected and leaves the environment alone.
#guard inEnv [("x", "5")] "x[-2]" = some (0, [("x", "5")])
#guard inEnv [("x", "5")] "x[1-2]" = some (0, [("x", "5")])
#guard inEnv [("x", "5"), ("i", "-1")] "x[i]" = some (0, [("x", "5"), ("i", "-1")])
#guard inEnv [] "x[-1]" = some (0, [])
#guard inEnv [] "x[-2]=9" = some (9, [])
#guard inEnv [] "x[-1]=9" = some (9, [])
#guard inEnv [] "x[-1]+=2" = some (2, [])
#guard inEnv [] "x[-1]++" = some (0, [])
#guard inEnv [("x", "5")] "x[-1]=9, x[-1]" = some (0, [("x", "9")])
#guard inEnv [("x", "5")] "x[-1]=9, x[-1]++" = some (0, [("x", "1")])
#guard inEnv [("x", "5")] "x[-1]=x[-1]+1" = some (1, [("x", "1")])
#guard inEnv [("x", "5")] "x[-1] ? 1 : 2" = some (2, [("x", "5")])
#guard inEnv [("x", "5")] "1 ? x[-1] : 3" = some (0, [("x", "5")])
#guard inEnv [("x", "5")] "0 ? x[-1] : 3" = some (3, [("x", "5")])
#guard inEnv [("x", "5")] "x[-1] ** 2" = some (0, [("x", "5")])
#guard inEnv [("x", "5")] "x[-1]++ + x[-1]" = some (0, [("x", "1")])
#guard inEnv [("x", "5"), ("i", "-1")] "x[i]=9" = some (9, [("x", "9"), ("i", "-1")])
#guard inEnv [("x", "5"), ("i", "-1")] "x[i]+=2" = some (2, [("x", "2"), ("i", "-1")])
#guard inEnv [("x", "5"), ("i", "-1")] "x[i]++" = some (0, [("x", "1"), ("i", "-1")])
#guard inEnv [("x", "5"), ("i", "-2")] "x[i]=9" = some (9, [("x", "5"), ("i", "-2")])
#guard inEnv [("x", "5"), ("i", "-2")] "x[i]+=2" = some (2, [("x", "5"), ("i", "-2")])
#guard inEnv [("x", "5")] "x[-2]=9" = some (9, [("x", "5")])
#guard inEnv [("x", "5")] "x[-1]*=3" = some (0, [("x", "0")])
#guard inEnv [("x", "5")] "x[-1]/=2" = some (0, [("x", "0")])
#guard inEnv [("x", "5")] "x[-1]/=0" = none
#guard inEnv [("x", "foo")] "x[-1]=9" = some (9, [("x", "9")])
#guard inEnv [("x", "")] "x[-1]=9" = some (9, [("x", "9")])
#guard inEnv [("x", "5")] "x[-1] / 0" = none
#guard inEnv [("x", "5")] "x[0] + x[-1]" = some (5, [("x", "5")])

end ArithmeticTests

-- Arithmetic errors keep the environment reached at the failure:
-- completed assignments survive, the failing write never commits,
-- and a later comma operand never runs. `evalArithText` carries
-- that environment in `.err`; `evalArithTextOk` collapses it.
#guard evalArithText [("B", "9")] "B=2, 1 / 0" = .err [("B", "2")]
#guard evalArithText [("B", "9")] "B=2, 2 ** -1" = .err [("B", "2")]
#guard evalArithText [("B", "9"), ("C", "9")] "B=2, C /= (D=0)" = .err [("B", "2"), ("C", "9"), ("D", "0")]
#guard evalArithText [("B", "9")] "B=2, 1 / 0, C=3" = .err [("B", "2")]
#guard evalArithText [("B", "9")] "(B=2, 1 / 0)" = .err [("B", "2")]
#guard evalArithText [("B", "9")] "B=2, 0 && 2 ** -1" = .err [("B", "2")]
#guard evalArithText [("B", "9")] "0 && (B=2, 2 ** -1)" = .err [("B", "9")]
#guard evalArithText [("B", "9")] "1 || (B=2, 2 ** -1)" = .err [("B", "9")]
#guard evalArithText [("B", "9")] "0 ? (B=2) : 2 ** -1" = .err [("B", "9")]
#guard evalArithText [("B", "9")] "1 ? 2 ** -1 : (B=2)" = .err [("B", "9")]
#guard evalArithText [("B", "9")] "0 && 2 ** (B[2 ** -1])" = .ok 0 [("B", "9")]
#guard evalArithText [("B", "9")] "2 ** (B[2 ** -1])" = .err [("B", "9")]
#guard evalArithText [("B", "9")] "B[2 ** -1]" = .err [("B", "9")]
#guard evalArithText [("B", "9")] "0 && B[2 ** -1]" = .ok 0 [("B", "9")]
#guard evalArithText [("B", "9")] "1 || B[2 ** -1]" = .ok 1 [("B", "9")]
#guard evalArithText [("B", "9")] "0 ? B[2 ** -1] : 7" = .ok 7 [("B", "9")]
#guard evalArithText [("B", "9")] "1 ? 7 : B[2 ** -1]" = .ok 7 [("B", "9")]
#guard evalArithText [("B", "9"), ("j", "0")] "0 && B[j++]" = .ok 0 [("B", "9"), ("j", "0")]
#guard evalArithText [("B", "9"), ("j", "0")] "B[j++]" = .ok 9 [("B", "9"), ("j", "1")]
#guard evalArithText [("B", "9")] "2 ** (B[0-1])" = .ok 1 [("B", "9")]
#guard evalArithText [("B", "9")] "0 && 2 ** (B[0-1])" = .ok 0 [("B", "9")]
#guard evalArithTextOk [("B", "9")] "B=2, 1 / 0" = none
#guard evalArithTextOk [("B", "9")] "0 && B[2 ** -1]" = some (0, [("B", "9")])

-- A negative exponent reached by evaluation reports the environment
-- as it stood after the operands evaluated before the `**`: the
-- base and the exponent run left to right, so `--B`, `(B=5)`,
-- `B++` and an exponent assignment all persist, while an operand
-- after the `**` never runs. A skipped branch errors through
-- `gateNegExp` with its base assignment unrun.
#guard evalArithText [("B", "2")] "--B ** -1" = .err [("B", "1")]
#guard evalArithText [("B", "2")] "(B=5) ** -1 + 1" = .err [("B", "5")]
#guard evalArithText [("B", "2")] "B++, 2 ** -1" = .err [("B", "3")]
#guard evalArithText [("B", "2")] "1 + (B=5) ** -1" = .err [("B", "5")]
#guard evalArithText [("B", "2")] "(B=5) * 2 ** -1" = .err [("B", "5")]
#guard evalArithText [("B", "2")] "2 ** -1 + (B=5)" = .err [("B", "2")]
#guard evalArithText [("B", "2")] "2 ** (B= -1)" = .err [("B", "-1")]
#guard evalArithText [("B", "2")] "B++ ** (1-2)" = .err [("B", "3")]
#guard evalArithText [("B", "2")] "0 && (--B ** -1)" = .err [("B", "2")]
#guard evalArithText [("B", "9")] "1 || (B=5) ** -1" = .err [("B", "9")]
#guard evalArithText [("B", "9")] "0 ? (B=5) : 2 ** -1" = .err [("B", "9")]

-- Syntax errors keep the environment Bash reaches while reading:
-- a complete comma segment before the error commits, the
-- interrupted segment's top-level assignment does not, but a
-- complete parenthesized group inside it does.
#guard evalArithText [("B", "2")] "1\r+ 2" = .err [("B", "2")]
#guard evalArithText [("B", "2")] "B=5, " = .err [("B", "5")]
#guard evalArithText [("B", "2")] "(B=5) + " = .err [("B", "5")]
#guard evalArithText [("B", "2")] "B=5, 1 + " = .err [("B", "5")]
#guard evalArithText [("B", "2")] "B=5, 08" = .err [("B", "5")]
#guard evalArithText [("B", "2")] "B=5 +" = .err [("B", "2")]
#guard evalArithText [("B", "2")] "B=5, C=7, " = .err [("B", "5"), ("C", "7")]
#guard evalArithText [("B", "2")] "B++, " = .err [("B", "3")]
#guard evalArithText [("B", "2")] "B=5 + * 2" = .err [("B", "2")]
#guard evalArithText [("B", "2")] "B=5 + 1 * " = .err [("B", "2")]
#guard evalArithText [("B", "2")] "B=5, C=7 + " = .err [("B", "5")]
#guard evalArithText [("B", "2")] "B=5 + (C=7) * " = .err [("B", "2"), ("C", "7")]
#guard evalArithText [("B", "2")] "(B=5) + (C=7) * " = .err [("B", "5"), ("C", "7")]
#guard evalArithText [("B", "2")] "B=5, C=7, D=9 + " = .err [("B", "5"), ("C", "7")]
#guard evalArithText [("B", "2")] "B=5 ? 1 : 2 + " = .err [("B", "2")]
#guard evalArithText [("B", "2")] "B=5 ? (C=7) : 2 + " = .err [("B", "2"), ("C", "7")]
#guard evalArithText [("B", "2")] "(B=5) ? 1 : 2 + " = .err [("B", "5")]
#guard evalArithText [("B", "2")] "B=5 ? 1 : (C=7) + " = .err [("B", "2")]
#guard evalArithText [("B", "2")] "1 ? B=5 : 2 + " = .err [("B", "5")]
#guard evalArithText [("B", "2")] "(B=5) ? 1 : 2 + " = .err [("B", "5")]
#guard evalArithText [("B", "2")] "1 ? (B=5) : 2 + " = .err [("B", "5")]
#guard evalArithText [("B", "2")] "1 || (B=5) + " = .err [("B", "2")]
#guard evalArithText [("B", "2")] "0 && (B=5) + " = .err [("B", "2")]
#guard evalArithText [("B", "2")] "1 + (B=5) * " = .err [("B", "5")]
#guard evalArithText [("B", "2")] "B=5, (C=7) + " = .err [("B", "5"), ("C", "7")]
#guard evalArithText [("B", "2")] "((B=5) + )" = .err [("B", "5")]
#guard evalArithText [("B", "2")] "1 + B=5" = .err [("B", "2")]
#guard evalArithText [("B", "2")] "B=5; " = .err [("B", "2")]
#guard evalArithText [("B", "2")] "B=08" = .err [("B", "2")]
#guard evalArithText [("B", "2")] "B=5 + 1, C=7" = .ok 7 [("B", "6"), ("C", "7")]
#guard evalArithTextOk [("B", "2")] "B=5, " = none
