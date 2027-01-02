import BashLean.Semantics.Redirection
import BashLean.Semantics.StaticWordLength
import BashLean.Semantics.StageWire
import BashLean.Semantics.PipelineWire
import BashLean.Semantics.ForkStage

/-! Differential and unit checks for generic word expansion and
redirection setup. Parsing tests drive `parseScript`; expansion and
planning tests use the parsed words directly; execution tests drive
`runRedirs` through `OS.run` requests. -/

open BashLean.Syntax BashLean.Parser BashLean.OS BashLean.Semantics BashLean.PosixFS

namespace RedirectionTests

abbrev Test := StateT World Option Unit

def expect {α : Type} [DecidableEq α] (request : Request α) (result : Result α) : Test := do
  let w ← get
  let (actual, events, next) := OS.run w request
  guard (actual == result && events.length == 1)
  match actual with
  | .ok _ => set next
  | _ => guard (w == next)

def call (op : PosixOp) (r : PosixResult := .okUnit) : Test :=
  expect (.syscall op) (.ok r)

def passes (t : Test) : Bool := (t.run {}).isSome

def rw : OpenFlags := { access := .rdwr, creat := true }

/-- A word built from literal parts only. -/
def lit (s : String) : Word := ⟨⟨0, 0⟩, [.literal s.toUTF8]⟩

/-- The first command of a parsed script. -/
def firstCommand (src : String) : Option Command := Id.run do
  let .parsed script _ := parseScript {} src.toUTF8 | return none
  match script.body.commands.head? with
  | some ⟨_, Command.simple parts⟩ => return Command.simple parts
  | _ => return none

/-- The immediate redirections of a parsed script's first command. -/
def firstRedirs (src : String) : Option (List Redirection) := Id.run do
  let .parsed script _ := parseScript {} src.toUTF8 | return none
  match script.body.commands.head? with
  | some ⟨_, cmd⟩ => return cmd.immediateRedirections
  | _ => return none

-- Pure arithmetic: `$(( ... ))` and `$[...]` expand through the
-- verified arithmetic evaluator. Mutating forms, errors and bodies
-- whose expansion is dynamic reject with `none`.
def arithWord (parts : List WordPart) : Word := ⟨⟨0, 0⟩, [.arithmetic .doubleParen parts]⟩
def bracketWord (parts : List WordPart) : Word := ⟨⟨0, 0⟩, [.arithmetic .brackets parts]⟩

#guard staticWord? [] (arithWord [.literal "1+2".toUTF8]) == some "3".toUTF8.toList
#guard staticWord? [] (arithWord [.literal "1 + 2 * 3".toUTF8]) == some "7".toUTF8.toList
#guard staticWord? [] (arithWord [.literal "(1+2)*3".toUTF8]) == some "9".toUTF8.toList
#guard staticWord? [] (arithWord [.literal "5 % 3".toUTF8]) == some "2".toUTF8.toList
#guard staticWord? [] (arithWord [.literal "-7 / 2".toUTF8]) == some "-3".toUTF8.toList
#guard staticWord? [] (arithWord [.literal "-7 % 2".toUTF8]) == some "-1".toUTF8.toList
#guard staticWord? [] (arithWord [.literal "2 ** 10".toUTF8]) == some "1024".toUTF8.toList
#guard staticWord? [] (arithWord [.literal "16#ff".toUTF8]) == some "255".toUTF8.toList
#guard staticWord? [] (arithWord [.literal "2#1010".toUTF8]) == some "10".toUTF8.toList
#guard staticWord? [] (arithWord [.literal "010".toUTF8]) == some "8".toUTF8.toList
#guard staticWord? [] (arithWord [.literal " ".toUTF8]) == some "0".toUTF8.toList
#guard staticWord? [] (arithWord [.literal "1 < 2 ? 10 : 20".toUTF8]) == some "10".toUTF8.toList
#guard staticWord? [] (arithWord [.literal "0 && (1 / 0)".toUTF8]) == some "0".toUTF8.toList
#guard staticWord? [] (arithWord [.literal "1 || (1 / 0)".toUTF8]) == some "1".toUTF8.toList
#guard staticWord? [] (bracketWord [.literal "1+2".toUTF8]) == some "3".toUTF8.toList
-- Double quotes are removed from the body. Single quotes and backslashes stay.
#guard staticWord? [] (arithWord [.doubleQuoted [.literal "1".toUTF8]]) == some "1".toUTF8.toList
#guard staticWord? [] (arithWord [.singleQuoted "1".toUTF8]) == none
#guard staticWord? [] (arithWord [.ansiCQuoted "1".toUTF8]) == none
#guard staticWord? [] (arithWord [.escaped 49]) == none
#guard staticWord? [] (arithWord [.parameter (.braced false (.variable "x".toUTF8 none)
  (.defaulting .useDefault true [.singleQuoted "1".toUTF8]))]) == none
#guard staticWord? [("x", "5")] (arithWord [.parameter (.bare (.variable "x".toUTF8 none)),
  .literal "+1".toUTF8]) == some "6".toUTF8.toList
#guard staticWord? [] (arithWord [.parameter (.bare (.variable "u".toUTF8 none)),
  .literal "+1".toUTF8]) == some "1".toUTF8.toList
#guard staticWord? [("x", "1+2")] (arithWord [.parameter (.bare (.variable "x".toUTF8 none))])
  == some "3".toUTF8.toList
#guard staticWord? [("x", "5")] (arithWord [.parameter (.braced false (.variable "x".toUTF8 none)
  (.defaulting .useDefault true [.literal "9".toUTF8])), .literal "+1".toUTF8])
  == some "6".toUTF8.toList
#guard staticWord? [] (arithWord [.parameter (.braced false (.variable "x".toUTF8 none)
  (.defaulting .useDefault true [.literal "9".toUTF8])), .literal "+1".toUTF8])
  == some "10".toUTF8.toList
#guard staticWord? [] (arithWord [.literal " ".toUTF8,
  .arithmetic .doubleParen [.literal "1+1".toUTF8], .literal " + 1".toUTF8])
  == some "3".toUTF8.toList
#guard staticWord? [] (arithWord [.literal "x=3".toUTF8]) == none
#guard staticWord? [] (arithWord [.literal "x+=1".toUTF8]) == none
#guard staticWord? [] (arithWord [.literal "x++".toUTF8]) == none
#guard staticWord? [] (arithWord [.literal "++x".toUTF8]) == none
#guard staticWord? [] (arithWord [.literal "x--".toUTF8]) == none
#guard staticWord? [] (arithWord [.literal "1/0".toUTF8]) == none
#guard staticWord? [] (arithWord [.literal "2 ** -1".toUTF8]) == none
#guard staticWord? [] (arithWord [.literal "08".toUTF8]) == none
-- Arithmetic whitespace: tab and newline expand like a space;
-- a carriage return is not whitespace and rejects the word.
#guard staticWord? [] (arithWord [.literal "1\t+ 2".toUTF8]) == some "3".toUTF8.toList
#guard staticWord? [] (arithWord [.literal "1\n+ 2".toUTF8]) == some "3".toUTF8.toList
#guard staticWord? [] (arithWord [.literal "1\r+ 2".toUTF8]) == none
#guard staticWord? [] (arithWord [.literal "1\r++2".toUTF8]) == none
#guard staticWord? [] (arithWord [.literal "1++\r2".toUTF8]) == none
#guard staticWord? [] (bracketWord [.literal "1\r+ 2".toUTF8]) == none

#guard staticWord? [] (arithWord [.literal "1 +".toUTF8]) == none
-- Subscript reads with a pure index expand; mutating subscript
-- forms and impure indices reject.
#guard staticWord? [("x", "5")] (arithWord [.literal "x[0]".toUTF8]) == some "5".toUTF8.toList
#guard staticWord? [("x", "5")] (arithWord [.literal "x[1]".toUTF8]) == some "0".toUTF8.toList
#guard staticWord? [("x", "5")] (arithWord [.literal "x[1+1]".toUTF8]) == some "0".toUTF8.toList
#guard staticWord? [("x", "5"), ("i", "0")] (arithWord [.literal "x[i]".toUTF8]) == some "5".toUTF8.toList
#guard staticWord? [] (arithWord [.literal "unset[3]".toUTF8]) == some "0".toUTF8.toList
#guard staticWord? [("x", "5")] (arithWord [.literal "x[0]+1".toUTF8]) == some "6".toUTF8.toList
#guard staticWord? [] (arithWord [.literal "x[0]".toUTF8]) == some "0".toUTF8.toList
#guard staticWord? [("x", "5")] (arithWord [.literal "x[i++]".toUTF8]) == none
#guard staticWord? [("x", "5")] (arithWord [.literal "x[0]++".toUTF8]) == none
#guard staticWord? [("x", "5")] (arithWord [.literal "++x[0]".toUTF8]) == none
#guard staticWord? [("x", "5")] (arithWord [.literal "x[0]=9".toUTF8]) == none
#guard staticWord? [("x", "5")] (arithWord [.literal "x[0]+=2".toUTF8]) == none
#guard staticWord? [("x", "5")] (arithWord [.literal "x[@]".toUTF8]) == none
#guard staticWord? [("x", "5")] (arithWord [.literal "x[]".toUTF8]) == none
#guard staticWord? [("x", "5")] (arithWord [.literal "x[1/0]".toUTF8]) == none
#guard staticWord? [] (arithWord [.parameter (.bare (.variable "x".toUTF8 none))]) == some "0".toUTF8.toList
#guard staticWord? [("x", "y"), ("y", "z=1")] (arithWord [.parameter (.bare (.variable "x".toUTF8 none))]) == none
#guard staticWord? [("x", "1/0")] (arithWord [.parameter (.bare (.variable "x".toUTF8 none))]) == none
#guard staticWord? [] (arithWord [.star]) == none
#guard staticWord? [] (arithWord [.command .dollarParen ⟨[], none⟩]) == none
#guard staticWord? [] ⟨⟨0, 0⟩, [.literal "x=".toUTF8,
  .arithmetic .doubleParen [.literal "1+2".toUTF8]]⟩ == some "x=3".toUTF8.toList

-- Static expansion: literals, quotes and escapes concatenate in order.
#guard staticWord? [] (lit "hello") == some "hello".toUTF8.toList
#guard staticWord? [] ⟨⟨0, 0⟩, [.literal "a".toUTF8, .singleQuoted "b".toUTF8,
  .escaped 99, .continuation, .literal "d".toUTF8]⟩ == some "abcd".toUTF8.toList
#guard staticWord? [("HOME", "/work")] ⟨⟨0, 0⟩, [.parameter (.bare (.variable "HOME".toUTF8 none))]⟩
    == some "/work".toUTF8.toList
#guard staticWord? [("HOME", "/work")] ⟨⟨0, 0⟩, [.parameter (.braced false (.variable "HOME".toUTF8 none) .value)]⟩
    == some "/work".toUTF8.toList
#guard staticWord? [("HOME", "/work")] ⟨⟨0, 0⟩, [.parameter (.braced false (.variable "HOME".toUTF8 none) .length)]⟩
    == some "5".toUTF8.toList
#guard staticWord? [] ⟨⟨0, 0⟩, [.parameter (.bare (.variable "MISSING".toUTF8 none))]⟩ == some []
-- `staticLength?` counts characters, not bytes, of the expansion.
#guard staticLength? [] (lit "hello") == some 5
#guard staticLength? [] (lit "") == some 0
#guard staticLength? [] (lit "héllo wörld") == some 11
#guard staticLength? [] (lit "😀😀") == some 2
#guard staticLength? [] ⟨⟨0, 0⟩, [.literal "a".toUTF8, .singleQuoted "é".toUTF8, .escaped 33]⟩ == some 3
#guard staticLength? [("HOME", "/work")] ⟨⟨0, 0⟩, [.parameter (.bare (.variable "HOME".toUTF8 none))]⟩ == some 5
#guard staticLength? [("V", "héllo")] ⟨⟨0, 0⟩, [.parameter (.bare (.variable "V".toUTF8 none))]⟩ == some 5
#guard staticLength? [("V", "")] ⟨⟨0, 0⟩, [.parameter (.bare (.variable "V".toUTF8 none))]⟩ == some 0
#guard staticLength? [] ⟨⟨0, 0⟩, [.parameter (.bare (.variable "MISSING".toUTF8 none))]⟩ == some 0
#guard staticLength? [("HOME", "/work")] ⟨⟨0, 0⟩, [.parameter (.braced false (.variable "HOME".toUTF8 none) .value)]⟩ == some 5
#guard staticLength? [("V", "héllo")] ⟨⟨0, 0⟩, [.parameter (.braced false (.variable "V".toUTF8 none) .value)]⟩ == some 5
#guard staticLength? [] ⟨⟨0, 0⟩, [.parameter (.braced false (.variable "V".toUTF8 none) (.defaulting .useDefault true [.literal "héllo".toUTF8]))]⟩ == some 5
#guard staticLength? [] ⟨⟨0, 0⟩, [.star]⟩ == none
#guard staticLength? [("V", "x")] ⟨⟨0, 0⟩, [.parameter (.braced false (.variable "V".toUTF8 none) (.transform .attributes))]⟩ == none
#guard staticLength? [] ⟨⟨0, 0⟩, [.escaped 195, .escaped 169]⟩ == some 1
#guard staticLength? [] ⟨⟨0, 0⟩, [.escaped 255]⟩ == none
/-- A `${V…operand}` defaulting word. -/
def dfltWord (op : DefaultOp) (colon : Bool) (operand : List WordPart) : Word :=
  ⟨⟨0, 0⟩, [.parameter (.braced false (.variable "V".toUTF8 none)
    (.defaulting op colon operand))]⟩

-- Defaulting: colon tests null as well as unset; operands expand recursively.
#guard staticWord? [] (dfltWord .useDefault true [.literal "dflt".toUTF8]) == some "dflt".toUTF8.toList
#guard staticWord? [] (dfltWord .useDefault false [.literal "dflt".toUTF8]) == some "dflt".toUTF8.toList
#guard staticWord? [] (dfltWord .useAlternate true [.literal "alt".toUTF8]) == some []
#guard staticWord? [] (dfltWord .useAlternate false [.literal "alt".toUTF8]) == some []
#guard staticWord? [("V", "")] (dfltWord .useDefault true [.literal "dflt".toUTF8]) == some "dflt".toUTF8.toList
#guard staticWord? [("V", "")] (dfltWord .useDefault false [.literal "dflt".toUTF8]) == some []
#guard staticWord? [("V", "")] (dfltWord .useAlternate true [.literal "alt".toUTF8]) == some []
#guard staticWord? [("V", "")] (dfltWord .useAlternate false [.literal "alt".toUTF8]) == some "alt".toUTF8.toList
#guard staticWord? [("V", "x")] (dfltWord .useDefault true [.literal "dflt".toUTF8]) == some "x".toUTF8.toList
#guard staticWord? [("V", "x")] (dfltWord .useDefault false [.literal "dflt".toUTF8]) == some "x".toUTF8.toList
#guard staticWord? [("V", "x")] (dfltWord .useAlternate true [.literal "alt".toUTF8]) == some "alt".toUTF8.toList
#guard staticWord? [("V", "x")] (dfltWord .useAlternate false [.literal "alt".toUTF8]) == some "alt".toUTF8.toList
-- Nested defaults and operand expansion.
#guard staticWord? [] (dfltWord .useDefault true
    [.parameter (.braced false (.variable "W".toUTF8 none)
      (.defaulting .useDefault true [.literal "/fallback".toUTF8]))]) == some "/fallback".toUTF8.toList
#guard staticWord? [("W", "x")] (dfltWord .useDefault true
    [.parameter (.braced false (.variable "W".toUTF8 none)
      (.defaulting .useDefault true [.literal "/fallback".toUTF8]))]) == some "x".toUTF8.toList
#guard staticWord? [("HOME", "/work")] (dfltWord .useDefault true
    [.parameter (.bare (.variable "HOME".toUTF8 none))]) == some "/work".toUTF8.toList
-- An unselected operand is not expanded, so dynamic parts in it are harmless.
#guard staticWord? [("V", "x")] (dfltWord .useDefault true [.star]) == some "x".toUTF8.toList
#guard staticWord? [] (dfltWord .useAlternate true [.star]) == some []
-- Inside double quotes and heredocs, Bash keeps some quotes of the operand.
-- It removes the others first, so `"$X"b` there reads the variable `Xb`.
-- Those operands are rejected. The rest expand as they do unquoted.
def hereBytes (src : String) : Option (List UInt8) := do
  let [r] ← firstRedirs src | none
  match r.op with
  | .hereString w => staticWord? [("E", ""), ("X", "a b")] w
  | .hereDoc doc => hereBodyBytes [("E", ""), ("X", "a b")] doc
  | _ => none

#guard ["'q'", "'$X'", "\\a", "\\*", "\\'", "$'q'", "${V-'q'}",
    "\"$X\"b", "$X\"b\"", "\"$X\"\"\"_", "a\"$\"X"].all fun w =>
  hereBytes ("cat <<<\"${E:-" ++ w ++ "}\"") == none &&
  hereBytes ("cat <<EOF\n${E:-" ++ w ++ "}\nEOF\n") == none &&
  (hereBytes ("cat <<<${E:-" ++ w ++ "}")).isSome
#guard [("q", "q"), ("$X", "a b"), ("\"$X\"", "a b"), ("\"a'b\"", "a'b"), ("\\$X", "$X"),
    ("\\\\", "\\"), ("\\}", "}"), ("${V-\"q\"}", "q"),
    ("\"$X\"-b", "a b-b"), ("\"${X}\"b", "a bb"), ("\"$\"", "$")].all fun (w, out) =>
  hereBytes ("cat <<<\"${E:-" ++ w ++ "}\"") == some out.toUTF8.toList &&
  hereBytes ("cat <<EOF\n${E:-" ++ w ++ "}\nEOF\n") == some (out ++ "\n").toUTF8.toList

/-- A transform word `${V@…}` on a plain variable. -/
def trWord (t : Transform) : Word :=
  ⟨⟨0, 0⟩, [.parameter (.braced false (.variable "V".toUTF8 none) (.transform t))]⟩

-- Transforms: @U and @L map every character, @u only the first; unset is empty.
#guard staticWord? [("V", "hello World")] (trWord .upper) == some "HELLO WORLD".toUTF8.toList
#guard staticWord? [("V", "MiXeD 123 !")] (trWord .lower) == some "mixed 123 !".toUTF8.toList
#guard staticWord? [("V", "hello World")] (trWord .upperFirst) == some "Hello World".toUTF8.toList
#guard staticWord? [("V", "aBC d")] (trWord .upperFirst) == some "ABC d".toUTF8.toList
#guard staticWord? [("V", "1ab")] (trWord .upperFirst) == some "1ab".toUTF8.toList
#guard staticWord? [] (trWord .upper) == some []
#guard staticWord? [] (trWord .lower) == some []
#guard staticWord? [] (trWord .upperFirst) == some []
-- Latin-1 pairs case-convert byte-wise; three-byte characters the maps
-- leave unchanged convert, but Greek letters and characters whose case
-- changes shape (ÿ to Ÿ) reject.
#guard staticWord? [("V", "é")] (trWord .upper) == some "É".toUTF8.toList
#guard staticWord? [("V", "É")] (trWord .lower) == some "é".toUTF8.toList
#guard staticWord? [("V", "éabc")] (trWord .upperFirst) == some "Éabc".toUTF8.toList
#guard staticWord? [("V", "héllo")] (trWord .upper) == some "HÉLLO".toUTF8.toList
#guard staticWord? [("V", "héllo")] (trWord .lower) == some "héllo".toUTF8.toList
#guard staticWord? [("V", "héllo")] (trWord .upperFirst) == some "Héllo".toUTF8.toList
#guard staticWord? [("V", "aé")] (trWord .upper) == some "AÉ".toUTF8.toList
#guard staticWord? [("V", "é")] (trWord .quoted) == some "'é'".toUTF8.toList
#guard staticWord? [("V", "€")] (trWord .upper) == some "€".toUTF8.toList
#guard staticWord? [("V", "€")] (trWord .lower) == some "€".toUTF8.toList
#guard staticWord? [("V", "€")] (trWord .upperFirst) == some "€".toUTF8.toList
#guard staticWord? [("V", "α")] (trWord .upper) == none
#guard staticWord? [("V", "α")] (trWord .lower) == none
#guard staticWord? [("V", "α")] (trWord .upperFirst) == none
#guard staticWord? [("V", "ÿ")] (trWord .upper) == none
#guard staticWord? [("V", "Ÿ")] (trWord .lower) == none
#guard staticWord? [("V", "a\x01b")] (trWord .upper) == some "A\x01B".toUTF8.toList
-- @Q: printable values take single quotes, with embedded quotes escaped.
#guard staticWord? [("V", "abc")] (trWord .quoted) == some "'abc'".toUTF8.toList
#guard staticWord? [("V", "")] (trWord .quoted) == some "''".toUTF8.toList
#guard staticWord? [("V", "a b")] (trWord .quoted) == some "'a b'".toUTF8.toList
#guard staticWord? [("V", "a'b")] (trWord .quoted) == some "'a'\\''b'".toUTF8.toList
#guard staticWord? [("V", "a\\b")] (trWord .quoted) == some "'a\\b'".toUTF8.toList
#guard staticWord? [] (trWord .quoted) == some []
-- @Q: any control or high byte takes the $'…' form, byte-wise.
#guard staticWord? [("V", "a\nb")] (trWord .quoted) == some "$'a\\nb'".toUTF8.toList
#guard staticWord? [("V", "a\tb")] (trWord .quoted) == some "$'a\\tb'".toUTF8.toList
#guard staticWord? [("V", "a\x01b")] (trWord .quoted) == some "$'a\\001b'".toUTF8.toList
#guard staticWord? [("V", "a\x7fb")] (trWord .quoted) == some "$'a\\177b'".toUTF8.toList
-- A value that is exactly one single quote prints as `\'`, not `''\'''`.
#guard staticWord? [("V", "'")] (trWord .quoted) == some "\\'".toUTF8.toList
#guard staticWord? [("V", "''")] (trWord .quoted) == some "''\\'''\\'''".toUTF8.toList
#guard staticWord? [("V", "a'")] (trWord .quoted) == some "'a'\\'''".toUTF8.toList
#guard staticWord? [("V", "héllo")] (trWord .quoted) == some "'héllo'".toUTF8.toList
#guard staticWord? [("V", "€")] (trWord .quoted) == some "'€'".toUTF8.toList
#guard staticWord? [("V", "α")] (trWord .quoted) == some "'α'".toUTF8.toList
#guard staticWord? [("V", "a\t\u00e9b")] (trWord .quoted) == some "$'a\\téb'".toUTF8.toList
#guard staticWord? [("V", "a\t\u00e9b")] (trWord .quotedPairs) == some "$'a\\téb'".toUTF8.toList
#guard staticWord? [("V", "a\t\u00e9b")] (trWord .splitPairs) == some "$'a\\téb'".toUTF8.toList
#guard staticWord? [("V", "\u0080")] (trWord .quoted) == some [36, 39, 194, 92, 50, 48, 48, 39]
#guard staticWord? [("V", "a\u00a0b")] (trWord .quoted) == some "'a\u00a0b'".toUTF8.toList
-- @E decodes ANSI-C escapes in the value, as `decodeAnsiC` does.
#guard staticWord? [("V", "a\\tb\\nc")] (trWord .escaped) == some "a\tb\nc".toUTF8.toList
#guard staticWord? [("V", "a\\x41\\x4a\\101\\e[1m")] (trWord .escaped) ==
  some "aAJA\x1b[1m".toUTF8.toList
#guard staticWord? [("V", "\\u0041\\u00e9")] (trWord .escaped) == some "Aé".toUTF8.toList
#guard staticWord? [("V", "\\U0001F600")] (trWord .escaped) == some "😀".toUTF8.toList
#guard staticWord? [("V", "\\cz\\c?")] (trWord .escaped) == some "\x1a\x7f".toUTF8.toList
#guard staticWord? [("V", "\\q\\xZZ\\u")] (trWord .escaped) == some "\\q\\xZZ\\u".toUTF8.toList
#guard staticWord? [("V", "abc\\")] (trWord .escaped) == some "abc\\".toUTF8.toList
#guard staticWord? [("V", "a\\0b")] (trWord .escaped) == some "a".toUTF8.toList
-- @E: an escape producing a NUL byte ends the decoded value and discards
-- the suffix; a nonzero low byte keeps decoding. A `\c` control whose
-- byte is 0 (`\c@`, `\c `), `\400` (256), `\u0000` and `\U00000000`
-- truncate; `\401` is 1, `\377` and `\777` are 255, `\c?` is 127.
#guard staticWord? [("V", "a\\c@b")] (trWord .escaped) == some "a".toUTF8.toList
#guard staticWord? [("V", "a\\c b")] (trWord .escaped) == some "a".toUTF8.toList
#guard staticWord? [("V", "a\\c?b")] (trWord .escaped) == some "a\x7fb".toUTF8.toList
#guard staticWord? [("V", "a\\cAb")] (trWord .escaped) == some "a\x01b".toUTF8.toList
#guard staticWord? [("V", "a\\400b")] (trWord .escaped) == some "a".toUTF8.toList
#guard staticWord? [("V", "a\\401b")] (trWord .escaped) == some "a\x01b".toUTF8.toList
#guard staticWord? [("V", "a\\377b")] (trWord .escaped) == some [97, 255, 98]
#guard staticWord? [("V", "a\\777b")] (trWord .escaped) == some [97, 255, 98]
#guard staticWord? [("V", "a\\u0000b")] (trWord .escaped) == some "a".toUTF8.toList
#guard staticWord? [("V", "a\\U00000000b")] (trWord .escaped) == some "a".toUTF8.toList
#guard staticWord? [("V", "a\\u0001b")] (trWord .escaped) == some "a\x01b".toUTF8.toList
#guard staticWord? [("V", "a\\x00b")] (trWord .escaped) == some "a".toUTF8.toList
#guard staticWord? [("V", "a\\000b")] (trWord .escaped) == some "a".toUTF8.toList
#guard staticWord? [("V", "\\x0")] (trWord .escaped) == some []
#guard staticWord? [("V", "\\1011")] (trWord .escaped) == some "A1".toUTF8.toList
#guard staticWord? [("V", "\\x4")] (trWord .escaped) == some "\x04".toUTF8.toList
#guard staticWord? [("V", "abc")] (trWord .escaped) == some "abc".toUTF8.toList
#guard staticWord? [] (trWord .escaped) == some []
#guard staticWord? [("V", "\\n\u00e9")] (trWord .escaped) == some "\n\u00e9".toUTF8.toList
-- @E: long \U encodings use Bash 5.2's five- and six-byte forms at
-- the 2^21, 2^26 and 2^31 thresholds; an oversized escape is
-- dropped and the suffix survives (these bytes are not valid
-- standard UTF-8, so the guards assert the byte list directly).
#guard staticWord? [("V", "a\\U00200000z")] (trWord .escaped) ==
  some [97, 248, 136, 128, 128, 128, 122]
#guard staticWord? [("V", "a\\U007FFFFFz")] (trWord .escaped) ==
  some [97, 248, 159, 191, 191, 191, 122]
#guard staticWord? [("V", "a\\U00800000z")] (trWord .escaped) ==
  some [97, 248, 160, 128, 128, 128, 122]
#guard staticWord? [("V", "a\\U00FFFFFFz")] (trWord .escaped) ==
  some [97, 248, 191, 191, 191, 191, 122]
#guard staticWord? [("V", "a\\U01000000z")] (trWord .escaped) ==
  some [97, 249, 128, 128, 128, 128, 122]
#guard staticWord? [("V", "a\\U03FFFFFFz")] (trWord .escaped) ==
  some [97, 251, 191, 191, 191, 191, 122]
#guard staticWord? [("V", "a\\U04000000z")] (trWord .escaped) ==
  some [97, 252, 132, 128, 128, 128, 128, 122]
#guard staticWord? [("V", "a\\U3FFFFFFFz")] (trWord .escaped) ==
  some [97, 252, 191, 191, 191, 191, 191, 122]
#guard staticWord? [("V", "a\\U40000000z")] (trWord .escaped) ==
  some [97, 253, 128, 128, 128, 128, 128, 122]
#guard staticWord? [("V", "a\\U7FFFFFFFz")] (trWord .escaped) ==
  some [97, 253, 191, 191, 191, 191, 191, 122]
#guard staticWord? [("V", "a\\U80000000z")] (trWord .escaped) == some "az".toUTF8.toList
#guard staticWord? [("V", "a\\UFFFFFFFFz")] (trWord .escaped) == some "az".toUTF8.toList
-- The same byte result is not a UTF-8 string, so the command path
-- (which reads argv through `staticString?`) rejects it.
#guard staticString? [("V", "a\\U00200000z")] (trWord .escaped) == none
-- @A reports the export attribute, which Env does not record, so a set
-- variable rejects; an unset variable expands to empty, as Bash does.
#guard staticWord? [("V", "abc")] (trWord .assignment) == none
#guard staticWord? [("V", "")] (trWord .assignment) == none
#guard staticWord? [("V", "a b")] (trWord .assignment) == none
#guard staticWord? [("V", "a'b")] (trWord .assignment) == none
#guard staticWord? [("V", "a\nb")] (trWord .assignment) == none
#guard staticWord? [("V", "'")] (trWord .assignment) == none
#guard staticWord? [] (trWord .assignment) == some []
#guard staticWord? [("V", "é")] (trWord .assignment) == none
-- @a reports the attribute flags, which Env does not record, so a set
-- variable rejects; an unset variable expands to empty, as Bash does.
#guard staticWord? [("V", "abc")] (trWord .attributes) == none
#guard staticWord? [("V", "")] (trWord .attributes) == none
#guard staticWord? [("V", "a b")] (trWord .attributes) == none
#guard staticWord? [] (trWord .attributes) == some []
#guard staticWord? [("V", "é")] (trWord .attributes) == none
-- @K and @k quote a scalar exactly as @Q does.
#guard staticWord? [("V", "abc")] (trWord .quotedPairs) == some "'abc'".toUTF8.toList
#guard staticWord? [("V", "")] (trWord .quotedPairs) == some "''".toUTF8.toList
#guard staticWord? [("V", "a b")] (trWord .quotedPairs) == some "'a b'".toUTF8.toList
#guard staticWord? [("V", "a'b")] (trWord .quotedPairs) == some "'a'\\''b'".toUTF8.toList
#guard staticWord? [("V", "a\nb")] (trWord .quotedPairs) == some "$'a\\nb'".toUTF8.toList
#guard staticWord? [("V", "'")] (trWord .quotedPairs) == some "\\'".toUTF8.toList
#guard staticWord? [] (trWord .quotedPairs) == some []
#guard staticWord? [("V", "é")] (trWord .quotedPairs) == some "'é'".toUTF8.toList
#guard staticWord? [("V", "abc")] (trWord .splitPairs) == some "'abc'".toUTF8.toList
#guard staticWord? [("V", "")] (trWord .splitPairs) == some "''".toUTF8.toList
#guard staticWord? [("V", "a b")] (trWord .splitPairs) == some "'a b'".toUTF8.toList
#guard staticWord? [("V", "a'b")] (trWord .splitPairs) == some "'a'\\''b'".toUTF8.toList
#guard staticWord? [("V", "a\nb")] (trWord .splitPairs) == some "$'a\\nb'".toUTF8.toList
#guard staticWord? [("V", "'")] (trWord .splitPairs) == some "\\'".toUTF8.toList
#guard staticWord? [] (trWord .splitPairs) == some []
#guard staticWord? [("V", "é")] (trWord .splitPairs) == some "'é'".toUTF8.toList
-- @P decodes the state-free fragment of the prompt-string escapes.
#guard staticWord? [("V", "abc")] (trWord .promptString) == some "abc".toUTF8.toList
#guard staticWord? [("V", "a\\ab\\ec\\nd\\re")] (trWord .promptString) ==
  some "a\x07b\x1bc\nd\re".toUTF8.toList
#guard staticWord? [("V", "\\[x\\]y")] (trWord .promptString) == some "xy".toUTF8.toList
#guard staticWord? [("V", "a\\\nb")] (trWord .promptString) == some "ab".toUTF8.toList
#guard staticWord? [("V", "a\\\\b")] (trWord .promptString) == some "a\\b".toUTF8.toList
#guard staticWord? [("V", "\\1012\\377\\400\\0\\1")] (trWord .promptString) ==
  some [65, 50, 255, 92, 48, 1]
#guard staticWord? [("V", "\\12")] (trWord .promptString) == some "\n".toUTF8.toList
#guard staticWord? [("V", "\\12x")] (trWord .promptString) == some "\\12x".toUTF8.toList
#guard staticWord? [("V", "\\q\\x41")] (trWord .promptString) == some "\\q\\x41".toUTF8.toList
#guard staticWord? [("V", "\\`y")] (trWord .promptString) == some "`y".toUTF8.toList
#guard staticWord? [("V", "abc\\")] (trWord .promptString) == some "abc\\".toUTF8.toList
#guard staticWord? [] (trWord .promptString) == some []
#guard staticWord? [("V", "é")] (trWord .promptString) == none
-- @P keeps supported octal bytes: letters, digits, control bytes and high bytes.
#guard staticWord? [("V", "\\036x")] (trWord .promptString) == some [30, 120]
#guard staticWord? [("V", "\\377x")] (trWord .promptString) == some [255, 120]
#guard staticWord? [("V", "\\101")] (trWord .promptString) == some "A".toUTF8.toList
-- @P rejects state escapes and any raw `$` or backtick (a substitution).
#guard staticWord? [("V", "\\u")] (trWord .promptString) == none
#guard staticWord? [("V", "\\!")] (trWord .promptString) == none
#guard staticWord? [("V", "\\H")] (trWord .promptString) == none
#guard staticWord? [("V", "\\t")] (trWord .promptString) == none
#guard staticWord? [("V", "\\w")] (trWord .promptString) == none
#guard staticWord? [("V", "\\v")] (trWord .promptString) == none
#guard staticWord? [("V", "\\D{%Y}")] (trWord .promptString) == none
#guard staticWord? [("V", "$x")] (trWord .promptString) == none
#guard staticWord? [("V", "`echo hi`")] (trWord .promptString) == none
#guard staticWord? [("V", "$(echo hi)")] (trWord .promptString) == none
-- @P rejects `\$` (root-dependent) and octal bytes Bash re-expands or
-- treats specially: `$`, space, quote, backslash, markers, backtick.
#guard staticWord? [("V", "\\$x")] (trWord .promptString) == none
#guard staticWord? [("V", "\\044{X}")] (trWord .promptString) == none
#guard staticWord? [("V", "\\044?")] (trWord .promptString) == none
#guard staticWord? [("V", "\\044")] (trWord .promptString) == none
#guard staticWord? [("V", "\\040x")] (trWord .promptString) == none
#guard staticWord? [("V", "\\047x")] (trWord .promptString) == none
#guard staticWord? [("V", "\\134x")] (trWord .promptString) == none
#guard staticWord? [("V", "\\133x")] (trWord .promptString) == none
#guard staticWord? [("V", "\\135x")] (trWord .promptString) == none
#guard staticWord? [("V", "\\140x")] (trWord .promptString) == none
-- A quoted @P redirection plans no open for an unsupported value.
#guard planFile [("V", "\\044{X}")] .output .implicitFd .write
    ⟨⟨0, 0⟩, [.doubleQuoted [.parameter (.braced false (.variable "V".toUTF8 none)
      (.transform .promptString))]]⟩ == none
#guard planFile [("V", "\\101")] .output .implicitFd .write
    ⟨⟨0, 0⟩, [.doubleQuoted [.parameter (.braced false (.variable "V".toUTF8 none)
      (.transform .promptString))]]⟩ ==
  some [.open "A" { access := .wronly, creat := true, trunc := true } [1]]
#guard (firstRedirs "cmd >\"${V@P}\"").map (planRedirs [("V", "\\044{X}")] ·) == some none
#guard (firstRedirs "cmd >\"${V@P}\"").map (planRedirs [("V", "plain")] ·) ==
  some (some [.open "plain" { access := .wronly, creat := true, trunc := true } [1]])
#guard staticWord? [] ⟨⟨0, 0⟩, [.parameter (.braced false (Parameter.positional 1) (.transform .upper))]⟩ == none

-- Assigning and error operators have no pure expansion.
#guard staticWord? [] (dfltWord .assignDefault true [.literal "dflt".toUTF8]) == none
#guard staticWord? [("V", "x")] (dfltWord .assignDefault false [.literal "dflt".toUTF8]) == none
#guard staticWord? [] (dfltWord .errorIfUnset true [.literal "boom".toUTF8]) == none
#guard staticWord? [("V", "x")] (dfltWord .errorIfUnset false [.literal "boom".toUTF8]) == none
-- Non-variable parameters stay rejected; an unset indirect referrer is rejected too.
#guard staticWord? [] ⟨⟨0, 0⟩, [.parameter (.braced false (Parameter.positional 1)
    (.defaulting .useDefault true [.literal "dflt".toUTF8]))]⟩ == none
#guard staticWord? [] ⟨⟨0, 0⟩, [.parameter (.braced true (.variable "V".toUTF8 none)
    (.defaulting .useDefault true [.literal "dflt".toUTF8]))]⟩ == none
#guard staticWord? [] ⟨⟨0, 0⟩, [.parameter (.bare (Parameter.positional 1))]⟩ == none
#guard staticWord? [] ⟨⟨0, 0⟩, [.star]⟩ == none
#guard staticWord? [] ⟨⟨0, 0⟩, [.ansiCQuoted "\\n".toUTF8]⟩ == some [10]
#guard staticWord? [] ⟨⟨0, 0⟩, [.doubleQuoted [.literal "x".toUTF8,
  .parameter (.bare (.variable "V".toUTF8 none))]]⟩ == some "x".toUTF8.toList

/-- A `${!REF…}` indirect word. -/
def indirectWord (op : ParamOp (List WordPart)) : Word :=
  ⟨⟨0, 0⟩, [.parameter (.braced true (.variable "REF".toUTF8 none) op)]⟩

-- Indirect: one level of resolution, through the direct expanders.
#guard staticWord? [("REF", "X"), ("X", "hello")] (indirectWord .value) == some "hello".toUTF8.toList
#guard staticWord? [("REF", "X"), ("X", "abc")] (indirectWord (.transform .attributes)) == none
#guard staticWord? [("REF", "X")] (indirectWord (.transform .attributes)) == some []
#guard staticWord? [("REF", "X")] (indirectWord .value) == some []
#guard staticWord? [("REF", "X"), ("X", "hello"), ("REF2", "REF")]
    (indirectWord .value) == some "hello".toUTF8.toList
#guard staticWord? [("REF", "REF"), ("REF2", "REF")] ⟨⟨0, 0⟩, [.parameter (.braced true
    (.variable "REF2".toUTF8 none) .value)]⟩ == some "REF".toUTF8.toList
#guard staticWord? [("REF", "X"), ("X", "héllo")] (indirectWord .length) == some "5".toUTF8.toList
#guard staticWord? [("REF", "X")] (indirectWord .length) == some "0".toUTF8.toList
#guard staticWord? [] (indirectWord .value) == none
#guard staticWord? [("REF", "")] (indirectWord .value) == none
#guard staticWord? [("REF", "1X")] (indirectWord .value) == none
#guard staticWord? [("REF", "X Y"), ("X", "hello")] (indirectWord .value) == none
#guard staticWord? [("REF", "_X"), ("_X", "hi")] (indirectWord .value) == some "hi".toUTF8.toList
#guard staticWord? [("REF", "X"), ("X", "hello")]
    (indirectWord (.defaulting .useDefault true [.literal "dflt".toUTF8])) == some "hello".toUTF8.toList
#guard staticWord? [("REF", "X"), ("X", "")]
    (indirectWord (.defaulting .useDefault true [.literal "dflt".toUTF8])) == some "dflt".toUTF8.toList
#guard staticWord? [("REF", "X"), ("X", "")]
    (indirectWord (.defaulting .useDefault false [.literal "dflt".toUTF8])) == some []
#guard staticWord? [("REF", "X")]
    (indirectWord (.defaulting .useDefault true [.literal "dflt".toUTF8])) == some "dflt".toUTF8.toList
#guard staticWord? [("REF", "X")]
    (indirectWord (.defaulting .useAlternate true [.literal "alt".toUTF8])) == some []
#guard staticWord? [("REF", "X"), ("X", "hello")]
    (indirectWord (.defaulting .useAlternate true [.literal "alt".toUTF8])) == some "alt".toUTF8.toList
#guard staticWord? [("REF", "X"), ("X", "")]
    (indirectWord (.defaulting .useAlternate true [.literal "alt".toUTF8])) == some []
#guard staticWord? [("REF", "X"), ("X", "")]
    (indirectWord (.defaulting .useAlternate false [.literal "alt".toUTF8])) == some "alt".toUTF8.toList
#guard staticWord? [("REF", "X")]
    (indirectWord (.defaulting .assignDefault true [.literal "dflt".toUTF8])) == none
#guard staticWord? [("REF", "X"), ("X", "hello")]
    (indirectWord (.defaulting .errorIfUnset true [.literal "boom".toUTF8])) == none
#guard staticWord? [("REF", "X"), ("X", "hello")]
    (indirectWord (.remove .start false [.literal "h".toUTF8])) == some "ello".toUTF8.toList
#guard staticWord? [("REF", "X"), ("X", "hello")]
    (indirectWord (.remove .finish true [.literal "lo".toUTF8])) == some "hel".toUTF8.toList
#guard staticWord? [("REF", "X")]
    (indirectWord (.remove .start false [.literal "h".toUTF8])) == some []
#guard staticWord? [("REF", "X"), ("X", "hello")]
    (indirectWord (.replace .first [.literal "l".toUTF8] (some [.literal "L".toUTF8]))) ==
      some "heLlo".toUTF8.toList
#guard staticWord? [("REF", "X"), ("X", "hello")]
    (indirectWord (.replace .all [.literal "l".toUTF8] (some [.literal "L".toUTF8]))) ==
      some "heLLo".toUTF8.toList
#guard staticWord? [("REF", "X"), ("X", "hello")]
    (indirectWord (.replace .first [.literal "l".toUTF8] none)) == some "helo".toUTF8.toList
#guard staticWord? [("REF", "X"), ("X", "hello")]
    (indirectWord (.replace .first [.star] (some [.literal "L".toUTF8]))) == none
-- Indirect substring, case conversion and toggle apply to the resolved
-- variable, through the same expanders as the direct forms.
#guard staticWord? [("REF", "X"), ("X", "hello")]
    (indirectWord (.substring [.literal "1".toUTF8] none)) == some "ello".toUTF8.toList
#guard staticWord? [("REF", "X"), ("X", "hello")]
    (indirectWord (.substring [.literal "1".toUTF8] (some [.literal "3".toUTF8])))
    == some "ell".toUTF8.toList
#guard staticWord? [("REF", "X"), ("X", "hello")]
    (indirectWord (.substring [.literal "-2".toUTF8] none)) == some "lo".toUTF8.toList
#guard staticWord? [("REF", "X"), ("X", "héllo")]
    (indirectWord (.substring [.literal "1".toUTF8] (some [.literal "2".toUTF8])))
    == some "él".toUTF8.toList
#guard staticWord? [("REF", "X")]
    (indirectWord (.substring [.literal "1".toUTF8] none)) == some []
#guard staticWord? [("REF", "X"), ("X", "hello")]
    (indirectWord (.substring [.literal "0".toUTF8] (some [.literal "-6".toUTF8]))) == none
#guard staticWord? [("REF", "X"), ("X", "hello")]
    (indirectWord (.substring [.literal "x".toUTF8] none)) == none
#guard staticWord? []
    (indirectWord (.substring [.literal "1".toUTF8] none)) == none
#guard staticWord? [("REF", "1X"), ("X", "hello")]
    (indirectWord (.substring [.literal "1".toUTF8] none)) == none
#guard staticWord? [("REF", "X"), ("X", "hello")]
    (indirectWord (.changeCase true false none)) == some "Hello".toUTF8.toList
#guard staticWord? [("REF", "X"), ("X", "hello")]
    (indirectWord (.changeCase true true none)) == some "HELLO".toUTF8.toList
#guard staticWord? [("REF", "X"), ("X", "Hello")]
    (indirectWord (.changeCase false true none)) == some "hello".toUTF8.toList
#guard staticWord? [("REF", "X"), ("X", "hello")]
    (indirectWord (.changeCase true true (some [.literal "l".toUTF8])))
    == some "heLLo".toUTF8.toList
#guard staticWord? [("REF", "X"), ("X", "hello")]
    (indirectWord (.changeCase true false (some [.literal "h".toUTF8])))
    == some "Hello".toUTF8.toList
#guard staticWord? [("REF", "X"), ("X", "hello")]
    (indirectWord (.changeCase true true (some [.literal "z".toUTF8])))
    == some "hello".toUTF8.toList
#guard staticWord? [("REF", "X")]
    (indirectWord (.changeCase true true none)) == some []
#guard staticWord? []
    (indirectWord (.changeCase true true none)) == none
#guard staticWord? [("REF", "X"), ("X", "HeLLo")]
    (indirectWord (.toggleCase true none)) == some "hEllO".toUTF8.toList
#guard staticWord? [("REF", "X"), ("X", "HeLLo")]
    (indirectWord (.toggleCase false none)) == some "heLLo".toUTF8.toList
#guard staticWord? [("REF", "X"), ("X", "hello")]
    (indirectWord (.toggleCase true (some [.literal "l".toUTF8])))
    == some "heLLo".toUTF8.toList
#guard staticWord? [("REF", "X"), ("X", "aAbB1!x")]
    (indirectWord (.toggleCase true none)) == some "AaBb1!X".toUTF8.toList
#guard staticWord? [("REF", "X")]
    (indirectWord (.toggleCase true none)) == some []
#guard staticWord? []
    (indirectWord (.toggleCase true none)) == none
#guard staticWord? [("REF", "X"), ("X", "hello")]
    (indirectWord (.changeCase true true (some [.star]))) == some "HELLO".toUTF8.toList
#guard staticWord? [("REF", "X"), ("X", "hello")]
    (indirectWord (.changeCase true true (some [.parameter (.bare (.variable "Y".toUTF8 none))])))
    == some "HELLO".toUTF8.toList
-- Indirect transforms apply the transform to the resolved variable.
#guard staticWord? [("REF", "X"), ("X", "hello World")]
    (indirectWord (.transform .upper)) == some "HELLO WORLD".toUTF8.toList
#guard staticWord? [("REF", "X"), ("X", "a\\tb")]
    (indirectWord (.transform .escaped)) == some "a\tb".toUTF8.toList
#guard staticWord? [("REF", "X"), ("X", "a b")]
    (indirectWord (.transform .assignment)) == none
#guard staticWord? [("REF", "X"), ("X", "abc")]
    (indirectWord (.transform .quoted)) == some "'abc'".toUTF8.toList
#guard staticWord? [("REF", "X")]
    (indirectWord (.transform .assignment)) == some []
#guard staticWord? []
    (indirectWord (.transform .escaped)) == none
#guard staticWord? [("REF", "X"), ("X", "a\\nb")]
    (indirectWord (.transform .promptString)) == some "a\nb".toUTF8.toList
#guard staticWord? [("REF", "X"), ("X", "abc")]
    (indirectWord (.transform .promptString)) == some "abc".toUTF8.toList
#guard staticWord? [("REF", "X"), ("X", "\\u")]
    (indirectWord (.transform .promptString)) == none
/-- A `${X:offset}` / `${X:offset:length}` word. -/
def substrWord (offset : List WordPart) (length : Option (List WordPart)) : Word :=
  ⟨⟨0, 0⟩, [.parameter (.braced false (.variable "X".toUTF8 none)
    (.substring offset length))]⟩

/-- A literal bound word, e.g. `1` or ` -2 `. -/
def bound (s : String) : List WordPart := [.literal s.toUTF8]

-- Substring: positive offsets and lengths count characters from the start.
#guard staticWord? [("X", "hello")] (substrWord (bound "1") (some (bound "3")))
    == some "ell".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "1") none)
    == some "ello".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "0") none)
    == some "hello".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "5") (some (bound "1")))
    == some []
#guard staticWord? [("X", "hello")] (substrWord (bound "6") none) == some []
#guard staticWord? [("X", "hello")] (substrWord (bound "1") (some (bound "0")))
    == some []
#guard staticWord? [("X", "hello")] (substrWord (bound " 1 ") (some (bound " 3 ")))
    == some "ell".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound " +1 ") none)
    == some "ello".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "") (some (bound "2")))
    == some "he".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "  ") none)
    == some "hello".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "1") (some (bound "")))
    == some []
#guard staticWord? [("X", "hello")] (substrWord (bound "00") none)
    == some "hello".toUTF8.toList
#guard staticWord? [("X", "héllo")] (substrWord (bound "1") (some (bound "2")))
    == some "él".toUTF8.toList
#guard staticWord? [("X", "héllo")] (substrWord (bound " -2 ") none)
    == some "lo".toUTF8.toList
-- Bound whitespace is space, tab and newline only, before and after a
-- sign and after the digits; CR, VT and FF reject, as does whitespace
-- between digits (probed against GNU Bash).
#guard staticWord? [("X", "hello")] (substrWord (bound "\t1") none)
    == some "ello".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "\n-1") none)
    == some "o".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound " -\t1") none)
    == some "o".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "1\t") none)
    == some "ello".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "1") (some (bound "\t2")))
    == some "el".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "\t\n ") none)
    == some "hello".toUTF8.toList
-- Unary signs fold like arithmetic: any number of signs, whitespace
-- between them; a lone sign rejects (probed against GNU Bash).
#guard staticWord? [("X", "hello")] (substrWord (bound "--1") none)
    == some "ello".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "---1") none)
    == some "o".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "- -1") none)
    == some "ello".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "+-1") none)
    == some "o".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "-+1") none)
    == some "o".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "++1") none)
    == some "ello".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound " - 2 ") none)
    == some "lo".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "--0x1") none)
    == some "ello".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "0") (some (bound "--2")))
    == some "he".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound " - --1 ") none)
    == some "o".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "-- --1") none)
    == some "ello".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "1") (some (bound "--1")))
    == some "e".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "-") none) == none
#guard staticWord? [("X", "hello")] (substrWord (bound "+") none) == none
#guard staticWord? [("X", "hello")] (substrWord (bound " - ") none) == none
#guard staticWord? [("X", "hello")] (substrWord (bound "0") (some (bound "-"))) == none
#guard staticWord? [("X", "hello")] (substrWord (bound "\r1") none) == none
#guard staticWord? [("X", "hello")] (substrWord (bound "1\r") none) == none
#guard staticWord? [("X", "hello")] (substrWord (bound "\u000B1") none) == none
#guard staticWord? [("X", "hello")] (substrWord (bound "\u000C1") none) == none
#guard staticWord? [("X", "hello")] (substrWord (bound "\r") none) == none
#guard staticWord? [("X", "hello")] (substrWord (bound "1 2") none) == none
-- Negative offsets count from the end; a start before the value is empty.
#guard staticWord? [("X", "hello")] (substrWord (bound " -1 ") (some (bound "1 ")))
    == some "o".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound " -2 ") (some (bound "1 ")))
    == some "l".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound " -5 ") (some (bound "1 ")))
    == some "h".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound " -6 ") (some (bound "1 ")))
    == some []
#guard staticWord? [("X", "hello")] (substrWord (bound " -10 ") (some (bound "2 ")))
    == some []
#guard staticWord? [("X", "hello")] (substrWord (bound " -6 ") none) == some []
#guard staticWord? [] (substrWord (bound "1") (some (bound "2"))) == some []
#guard staticWord? [] (substrWord (bound " -1 ") none) == some []
-- Negative lengths drop characters from the end of the value.
#guard staticWord? [("X", "hello")] (substrWord (bound "1") (some (bound " -1 ")))
    == some "ell".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "1") (some (bound " -2 ")))
    == some "el".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "1") (some (bound " -3 ")))
    == some "e".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "1") (some (bound " -4 ")))
    == some []
#guard staticWord? [("X", "hello")] (substrWord (bound "0") (some (bound " -1 ")))
    == some "hell".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "0") (some (bound " -5 ")))
    == some []
#guard staticWord? [("X", "hello")] (substrWord (bound " -1 ") (some (bound " -1 ")))
    == some []
#guard staticWord? [("X", "hello")] (substrWord (bound " -2 ") (some (bound " -1 ")))
    == some "l".toUTF8.toList
-- An end before the start rejects the word.
#guard staticWord? [("X", "hello")] (substrWord (bound "0") (some (bound " -6 "))) == none
#guard staticWord? [("X", "hello")] (substrWord (bound "1") (some (bound " -5 "))) == none
#guard staticWord? [("X", "hello")] (substrWord (bound " -1 ") (some (bound " -2 "))) == none
#guard staticWord? [("X", "hello")] (substrWord (bound " -6 ") (some (bound " -1 "))) == some []
#guard staticWord? [("X", "hello")] (substrWord (bound "5") (some (bound " -1 "))) == none
-- A start past the end is empty before the negative-length end check.
#guard staticWord? [("X", "hello")] (substrWord (bound "100") (some (bound " -1 "))) == some []
#guard staticWord? [("X", "hello")] (substrWord (bound "6") (some (bound " -1 "))) == some []
#guard staticWord? [("X", "hello")] (substrWord (bound "100") (some (bound "2"))) == some []
#guard staticWord? [("X", "hello")] (substrWord (bound "100") none) == some []
#guard staticWord? [] (substrWord (bound "100") (some (bound " -1 "))) == some []
#guard staticWord? [("X", "hello")] (substrWord (bound "5") (some (bound " -1 "))) == none
#guard staticWord? [("X", "hello")] (substrWord (bound " -100 ") none) == some []
#guard staticWord? [("X", "hello")] (substrWord (bound " -100 ") (some (bound "2"))) == some []
#guard staticWord? [("X", "hello")] (substrWord (bound " -6 ") (some (bound " -1 "))) == some []
#guard staticWord? [("X", "héllo")] (substrWord (bound "100") (some (bound " -1 "))) == some []
#guard staticWord? [("X", "hello")] (substrWord (bound "2") (some (bound " -4 "))) == none
#guard staticWord? [("X", "hello")] (substrWord (bound "1") (some (bound " -9223372036854775808 "))) == none
-- The length is read only when the start is inside the value: a start
-- strictly past the end or before the value expands to empty without
-- ever evaluating the length, so invalid constants, arithmetic
-- errors and dynamic length parts still succeed there. A start at
-- the end is inside, so the length is read (and may reject) there.
#guard staticWord? [("X", "hello")] (substrWord (bound "6") (some (bound "08"))) == some []
#guard staticWord? [("X", "hello")] (substrWord (bound "100") (some (bound "08"))) == some []
#guard staticWord? [("X", "hello")] (substrWord (bound " -6 ") (some (bound "08"))) == some []
#guard staticWord? [("X", "hello")] (substrWord (bound " -10 ") (some (bound "08"))) == some []
#guard staticWord? [("X", "hello")] (substrWord (bound "6") (some (bound "2#"))) == some []
#guard staticWord? [("X", "hello")] (substrWord (bound "6") (some (bound "1 2"))) == some []
#guard staticWord? [("X", "hello")] (substrWord (bound "6") (some [.doubleQuoted [.literal "08".toUTF8]])) == some []
#guard staticWord? [("X", "hello")] (substrWord (bound "6") (some [.parameter (.bare (.variable "UNSET".toUTF8 none))])) == some []
#guard staticWord? [("X", "hello")] (substrWord (bound "5") (some (bound "08"))) == none
#guard staticWord? [("X", "hello")] (substrWord (bound " -5 ") (some (bound "08"))) == none
#guard staticWord? [("X", "hello")] (substrWord (bound "4") (some (bound "08"))) == none
#guard staticWord? [("X", "hello")] (substrWord (bound "5") (some [.doubleQuoted [.literal "08".toUTF8]])) == none
-- Integer constants: hex, base#digits and leading-zero octal, as in
-- arithmetic expansion.
#guard staticWord? [("X", "hello")] (substrWord (bound "0x1") none)
    == some "ello".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "0x2") none)
    == some "llo".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "0X1f") none) == some []
#guard staticWord? [("X", "hello")] (substrWord (bound "0x") none)
    == some "hello".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound " -0x1 ") none)
    == some "o".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "2#101") none) == some []
#guard staticWord? [("X", "hello")] (substrWord (bound "16#ff") none) == some []
#guard staticWord? [("X", "hello")] (substrWord (bound "36#z") none) == some []
#guard staticWord? [("X", "hello")] (substrWord (bound "37#1") none)
    == some "ello".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "64#_") none) == some []
#guard staticWord? [("X", "hello")] (substrWord (bound "010") none) == some []
#guard staticWord? [("X", "hello")] (substrWord (bound "011") none) == some []
#guard staticWord? [("X", "hello")] (substrWord (bound "01") none) == some "ello".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound " -010 ") none) == some []
#guard staticWord? [("X", "hello")] (substrWord (bound " - 1 ") none) == some "o".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound " + 1 ") none)
    == some "ello".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "1") (some (bound "0x2")))
    == some "el".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "1") (some (bound "2#10")))
    == some "el".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "0") (some (bound "0x2")))
    == some "he".toUTF8.toList
-- A digit too large for its base, a base outside 2..64, a base# with
-- no digits, or an operator or name bound rejects the word.
#guard staticWord? [("X", "hello")] (substrWord (bound "08") none) == none
#guard staticWord? [("X", "hello")] (substrWord (bound "0xG") none) == none
#guard staticWord? [("X", "hello")] (substrWord (bound "1#1") none) == none
#guard staticWord? [("X", "hello")] (substrWord (bound "65#1") none) == none
#guard staticWord? [("X", "hello")] (substrWord (bound "2#102") none) == none
#guard staticWord? [("X", "hello")] (substrWord (bound "2#") none) == none
#guard staticWord? [("X", "hello")] (substrWord (bound "-") none) == none
#guard staticWord? [("X", "hello")] (substrWord (bound "1+1") none) == none
#guard staticWord? [("X", "hello")] (substrWord (bound "x") none) == none
#guard staticWord? [("X", "hello")] (substrWord (bound "1.5") none) == none
#guard staticWord? [("X", "hello")] (substrWord (bound "1") (some (bound "2x"))) == none
#guard staticWord? [("X", "hello")] (substrWord [.parameter (.bare (.variable "Y".toUTF8 none))] none)
    == some "hello".toUTF8.toList
#guard staticWord? [("X", "hello"), ("Y", "2")] (substrWord [.parameter (.bare (.variable "Y".toUTF8 none))] none)
    == some "llo".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord [.parameter (.braced false (.variable "Y".toUTF8 none)
    (.defaulting .useDefault true [.literal "2".toUTF8]))] none) == some "llo".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord [.doubleQuoted [.literal " 1 ".toUTF8]] none)
    == some "ello".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord [.star] none) == none
-- Bash keeps single quotes and backslashes in a bound, which is then an error.
#guard staticWord? [("X", "hello")] (substrWord [.singleQuoted "1".toUTF8] none) == none
#guard staticWord? [("X", "hello")] (substrWord [.escaped 49] none) == none
#guard staticWord? [("X", "hello")] (substrWord (bound "1") (some [.singleQuoted "1".toUTF8])) == none
-- An empty offset reads as `0` before a length; `${X:}` is a bad
-- substitution in Bash.
#guard staticWord? [("X", "hello")] (substrWord [] none) == none
#guard staticWord? [("X", "hello")] (substrWord [] (some (bound "2"))) == some "he".toUTF8.toList
-- Bounds wrap into signed 64 bits, as in arithmetic expansion:
-- `9223372036854775808` is `-2^63`, `18446744073709551615` is `-1`,
-- `18446744073709551617` is `1`.
#guard staticWord? [("X", "hello")] (substrWord (bound "0") (some (bound "9223372036854775807")))
    == some "hello".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "9223372036854775808") none) == some []
#guard staticWord? [("X", "hello")] (substrWord (bound "18446744073709551615") none)
    == some "o".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "18446744073709551617") none)
    == some "ello".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "01000000000000000000000") none) == some []
#guard staticWord? [("X", "hello")] (substrWord (bound "-9223372036854775809") none) == some []
#guard staticWord? [("X", "hello")] (substrWord (bound "1") (some (bound "18446744073709551617")))
    == some "e".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "1") (some (bound "9223372036854775808"))) == none
#guard staticWord? [] ⟨⟨0, 0⟩, [.parameter (.braced true (.variable "X".toUTF8 none)
    (.substring (bound "1") none))]⟩ == none
#guard staticWord? [] ⟨⟨0, 0⟩, [.parameter (.braced false (Parameter.positional 1)
    (.substring (bound "1") none))]⟩ == none
-- A plain named scalar length `${#NAME}` reads as the character count
-- of the named value in either bound, `0` when unset; a multibyte
-- value counts characters, not bytes.
def lengthBound (name : String) : List WordPart :=
  [.parameter (.braced false (.variable name.toUTF8 none) .length)]
#guard staticWord? [("X", "hello"), ("N", "ab")] (substrWord (lengthBound "N") (some (bound "1")))
    == some "l".toUTF8.toList
#guard staticWord? [("X", "hello"), ("N", "ab")] (substrWord (bound "1") (some (lengthBound "N")))
    == some "el".toUTF8.toList
#guard staticWord? [("X", "hello"), ("N", "ab")] (substrWord (bound "0") (some (lengthBound "N")))
    == some "he".toUTF8.toList
#guard staticWord? [("X", "hello"), ("N", "ab")] (substrWord (lengthBound "N") none)
    == some "llo".toUTF8.toList
#guard staticWord? [("X", "hello"), ("N", "héllo")] (substrWord (lengthBound "N") (some (bound "1")))
    == some []
#guard staticWord? [("X", "hello"), ("N", "héllo")] (substrWord (bound "1") (some (lengthBound "N")))
    == some "ello".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (lengthBound "UNSET") (some (bound "1")))
    == some "h".toUTF8.toList
#guard staticWord? [("X", "hello")] (substrWord (bound "1") (some (lengthBound "UNSET")))
    == some []
#guard staticWord? [("X", "hello"), ("N", "ab")] (substrWord (lengthBound "N") (some (lengthBound "N")))
    == some "ll".toUTF8.toList
#guard staticWord? [("X", "hello"), ("N", "ab")]
    (substrWord (lengthBound "N" ++ lengthBound "N") none) == some []
#guard staticWord? [("X", "hello"), ("N", "ab")]
    (substrWord [.parameter (.braced false (.variable "N".toUTF8 (some (.index [.literal "0".toUTF8]))) .length)] none) == none
#guard staticWord? [("X", "hello"), ("N", "ab")]
    (substrWord [.parameter (.braced true (.variable "N".toUTF8 none) .length)] none) == none
#guard staticWord? [("X", "hello"), ("N", "ab")]
    (substrWord [.parameter (.braced false (.variable "N".toUTF8 (some (.all .at))) .length)] none) == none
#guard staticWord? [("X", "hello"), ("N", "ab")]
    (substrWord [.parameter (.braced false (.special .status) .length)] none) == none
#guard staticWord? [("X", "hello"), ("N", "ab")]
    (substrWord [.parameter (.names "N".toUTF8 .at)] none) == none
#guard staticWord? [("X", "hello"), ("N", "ab")]
    (substrWord [.command .dollarParen ⟨[], none⟩] none) == none

/-- A `${X#pat}` / `${X##pat}` / `${X%pat}` / `${X%%pat}` word. -/
def removeWord (side : Side) (longest : Bool) (pat : List WordPart) : Word :=
  ⟨⟨0, 0⟩, [.parameter (.braced false (.variable "X".toUTF8 none)
    (.remove side longest pat))]⟩

/-- A `${X/pat/repl}` / `${X//pat/repl}` / `${X/#pat/repl}` / `${X/%pat/repl}` word. -/
def replaceWord (mode : ReplaceMode) (pat : List WordPart)
    (repl : Option (List WordPart)) : Word :=
  ⟨⟨0, 0⟩, [.parameter (.braced false (.variable "X".toUTF8 none)
    (.replace mode pat repl))]⟩

/-- The last word of a parsed script's first command. -/
def lastWord (src : String) : Option Word := Id.run do
  let .parsed script _ := parseScript {} src.toUTF8 | return none
  match script.body.commands.head? with
  | some ⟨_, Command.simple parts⟩ =>
    return (parts.toList.reverse.find? fun p => match p with | .word _ => true | _ => false).bind
      fun p => match p with | .word w => some w | _ => none
  | _ => return none

def patExpand (src : String) (env : Env := [("X", "hello")]) : Option (List UInt8) :=
  (lastWord src).bind (staticWord? env)

-- Parsed indirect forms agree with the hand-built words.
#guard patExpand "cmd ${!REF}" [("REF", "X"), ("X", "hello")] == some "hello".toUTF8.toList
#guard patExpand "cmd ${!REF}" [("REF", "X")] == some []
#guard patExpand "cmd ${!REF}" [] == none
#guard patExpand "cmd ${!REF#h}" [("REF", "X"), ("X", "hello")] == some "ello".toUTF8.toList
#guard patExpand "cmd ${!REF:-dflt}" [("REF", "X")] == some "dflt".toUTF8.toList

-- Tilde prefixes: `~` reads `HOME`, `~+` reads `PWD` and `~-` reads
-- `OLDPWD`; the tail after the prefix is a separate literal part.
#guard patExpand "cmd ~" [("HOME", "/h")] == some "/h".toUTF8.toList
#guard patExpand "cmd ~/x" [("HOME", "/h")] == some "/h/x".toUTF8.toList
#guard patExpand "cmd ~" [] == none
#guard patExpand "cmd ~+" [("PWD", "/p")] == some "/p".toUTF8.toList
#guard patExpand "cmd ~+/x" [("PWD", "/p")] == some "/p/x".toUTF8.toList
#guard patExpand "cmd ~+" [] == some "~+".toUTF8.toList
#guard patExpand "cmd ~-" [("OLDPWD", "/o")] == some "/o".toUTF8.toList
#guard patExpand "cmd ~-/x" [("OLDPWD", "/o")] == some "/o/x".toUTF8.toList
#guard patExpand "cmd ~-" [] == some "~-".toUTF8.toList
-- Named stems need a user database `Env` does not model: reject.
#guard patExpand "cmd ~root" [("HOME", "/h")] == none
#guard patExpand "cmd ~+x" [("PWD", "/p")] == none
#guard patExpand "cmd ~-foo" [("OLDPWD", "/o")] == none
#guard patExpand "cmd ~." [("HOME", "/h")] == none
-- A `~` inside quotes is a literal, not a tilde part.
#guard patExpand "cmd \"~\"" [("HOME", "/h")] == some "~".toUTF8.toList
#guard patExpand "cmd '~'" [("HOME", "/h")] == some "~".toUTF8.toList
#guard patExpand "cmd \"~+\"" [("PWD", "/p")] == some "~+".toUTF8.toList
-- A `~` produced by a parameter value is not re-scanned, and a `~`
-- not at a word boundary (`~$X`) is literal, not a tilde part.
#guard patExpand "cmd ~$X" [("HOME", "/h"), ("X", "abc")] == some "~abc".toUTF8.toList
#guard patExpand "cmd $HOME/~" [("HOME", "/h")] == some "/h/~".toUTF8.toList
-- Hand-built tilde parts agree with the parsed forms.
#guard staticWord? [("HOME", "/h")] ⟨⟨0, 0⟩, [.tilde ByteArray.empty]⟩ ==
  some "/h".toUTF8.toList
#guard staticWord? [("HOME", "/h")] ⟨⟨0, 0⟩, [.tilde ByteArray.empty, .literal "/x".toUTF8]⟩ ==
  some "/h/x".toUTF8.toList
#guard staticWord? [] ⟨⟨0, 0⟩, [.tilde ByteArray.empty]⟩ == none
#guard staticWord? [] ⟨⟨0, 0⟩, [.tilde "+".toUTF8]⟩ == some "~+".toUTF8.toList
#guard staticWord? [] ⟨⟨0, 0⟩, [.tilde "-".toUTF8]⟩ == some "~-".toUTF8.toList
#guard staticWord? [("HOME", "/h")] ⟨⟨0, 0⟩, [.tilde "root".toUTF8]⟩ == none

/-- A `${!prefix*}` / `${!prefix@}` word. -/
def namesWord (stem : String) (mode : AllElements) : Word :=
  ⟨⟨0, 0⟩, [.parameter (.names stem.toUTF8 mode)]⟩

-- Prefix name lists: environment order, each name once, `@` space-joined.
#guard staticWord? [("FOO", "1"), ("FOO_BAR", "2"), ("BAR", "3"), ("foo", "4")]
    (namesWord "F" .at) == some "FOO FOO_BAR".toUTF8.toList
#guard staticWord? [("FOO", "1"), ("FOO_BAR", "2"), ("BAR", "3"), ("foo", "4")]
    (namesWord "F" .star) == some "FOO FOO_BAR".toUTF8.toList
#guard staticWord? [("FOO", "1"), ("FOO_BAR", "2")] (namesWord "FOO" .at)
    == some "FOO FOO_BAR".toUTF8.toList
#guard staticWord? [("FOO", "1"), ("FOO_BAR", "2"), ("FOO", "3")] (namesWord "F" .at)
    == some "FOO FOO_BAR".toUTF8.toList
#guard staticWord? [("BAR", "3"), ("FOO", "1")] (namesWord "F" .at) == some "FOO".toUTF8.toList
#guard staticWord? [("foo", "4")] (namesWord "f" .at) == some "foo".toUTF8.toList
#guard staticWord? [("_P", "1"), ("_PX", "2")] (namesWord "_P" .at) == some "_P _PX".toUTF8.toList
#guard staticWord? [("EMPTY_F", "")] (namesWord "E" .at) == some "EMPTY_F".toUTF8.toList
#guard staticWord? [("FOO", "1")] (namesWord "ZZZ" .at) == some []
#guard staticWord? [("FOO", "1")] (namesWord "ZZZ" .star) == some []
#guard staticWord? [] (namesWord "F" .at) == some []
-- `*` joins with the first character of `IFS`; `@` always with a space.
#guard staticWord? [("IFS", ":"), ("FOO", "1"), ("FOO_BAR", "2")] (namesWord "F" .star)
    == some "FOO:FOO_BAR".toUTF8.toList
#guard staticWord? [("IFS", ":"), ("FOO", "1"), ("FOO_BAR", "2")] (namesWord "F" .at)
    == some "FOO FOO_BAR".toUTF8.toList
#guard staticWord? [("IFS", "ab"), ("FOO", "1"), ("FOO_BAR", "2")] (namesWord "F" .star)
    == some "FOOaFOO_BAR".toUTF8.toList
#guard staticWord? [("IFS", ""), ("FOO", "1"), ("FOO_BAR", "2")] (namesWord "F" .star)
    == some "FOOFOO_BAR".toUTF8.toList
#guard staticWord? [("IFS", " x"), ("FOO", "1"), ("FOO_BAR", "2")] (namesWord "F" .star)
    == some "FOO FOO_BAR".toUTF8.toList
-- A multibyte first character of `IFS` joins with its full UTF-8
-- bytes (U+0100 is `196, 128`), not its low byte.
#guard staticWord? [("IFS", "Ā"), ("ZZ_A", "1"), ("ZZ_B", "2")] (namesWord "ZZ" .star)
    == some ("ZZ_A".toUTF8.toList ++ [196, 128] ++ "ZZ_B".toUTF8.toList)
#guard staticWord? [("IFS", "€"), ("ZZ_A", "1"), ("ZZ_B", "2")] (namesWord "ZZ" .star)
    == some ("ZZ_A".toUTF8.toList ++ [226, 130, 172] ++ "ZZ_B".toUTF8.toList)
-- `@` ignores `IFS` and still joins with a space.
#guard staticWord? [("IFS", "Ā"), ("ZZ_A", "1"), ("ZZ_B", "2")] (namesWord "ZZ" .at)
    == some "ZZ_A ZZ_B".toUTF8.toList
#guard patExpand "cmd ${!ZZ_*}" [("IFS", "Ā"), ("ZZ_A", "1"), ("ZZ_B", "2")] ==
    some ("ZZ_A".toUTF8.toList ++ [196, 128] ++ "ZZ_B".toUTF8.toList)
-- Empty or non-name stems are bad substitutions.
#guard staticWord? [("FOO", "1")] (namesWord "" .at) == none
#guard staticWord? [("FOO", "1")] (namesWord "" .star) == none
#guard staticWord? [("FOO", "1")] (namesWord "1F" .at) == none
/-- A `${!name[@]}` / `${!name[*]}` word. -/
def indicesWord (name : String) (mode : AllElements) : Word :=
  ⟨⟨0, 0⟩, [.parameter (.indices name.toUTF8 mode)]⟩
-- Scalar indices: a set variable has the single index `0`, set-but-empty
-- included; an unset variable has none; a digit-leading name is bad.
#guard staticWord? [("FOO", "1")] (indicesWord "FOO" .at) == some "0".toUTF8.toList
#guard staticWord? [("FOO", "1")] (indicesWord "FOO" .star) == some "0".toUTF8.toList
#guard staticWord? [("FOO", "")] (indicesWord "FOO" .at) == some "0".toUTF8.toList
#guard staticWord? [] (indicesWord "FOO" .at) == some []
#guard staticWord? [] (indicesWord "FOO" .star) == some []
#guard staticWord? [("FOO", "1")] (indicesWord "1F" .at) == none
#guard patExpand "cmd ${!FOO[@]}" [("FOO", "hello")] == some "0".toUTF8.toList
#guard patExpand "cmd ${!FOO[*]}" [("FOO", "hello")] == some "0".toUTF8.toList
#guard patExpand "cmd ${!FOO[@]}" [] == some []
#guard patExpand "cmd ${!1FOO[@]}" [("FOO", "hello")] == none
-- Parsed prefix name lists agree with the hand-built words.
#guard patExpand "cmd ${!F@}" [("FOO", "1"), ("FOO_BAR", "2"), ("BAR", "3")] ==
    some "FOO FOO_BAR".toUTF8.toList
#guard patExpand "cmd ${!F*}" [("IFS", ":"), ("FOO", "1"), ("FOO_BAR", "2")] ==
    some "FOO:FOO_BAR".toUTF8.toList
#guard patExpand "cmd ${!F*}" [("FOO", "1"), ("FOO_BAR", "2")] ==
    some "FOO FOO_BAR".toUTF8.toList
#guard patExpand "cmd ${!ZZZ@}" [("FOO", "1")] == some []
#guard patExpand "cmd ${!@}" [("FOO", "1")] == none
#guard patExpand "cmd ${!*}" [("FOO", "1")] == none
#guard patExpand "cmd ${!1F@}" [("FOO", "1")] == none


-- Pattern removal: shortest and longest literal prefix / suffix.
#guard staticWord? [("X", "hello")] (removeWord .start false [.literal "h".toUTF8]) == some "ello".toUTF8.toList
#guard staticWord? [("X", "hello")] (removeWord .start false [.literal "he".toUTF8]) == some "llo".toUTF8.toList
#guard staticWord? [("X", "hello")] (removeWord .start true [.literal "h".toUTF8]) == some "ello".toUTF8.toList
#guard staticWord? [("X", "hello")] (removeWord .start false [.literal "z".toUTF8]) == some "hello".toUTF8.toList
#guard staticWord? [("X", "hello")] (removeWord .finish false [.literal "o".toUTF8]) == some "hell".toUTF8.toList
#guard staticWord? [("X", "hello")] (removeWord .finish false [.literal "lo".toUTF8]) == some "hel".toUTF8.toList
#guard staticWord? [("X", "hello")] (removeWord .finish true [.literal "lo".toUTF8]) == some "hel".toUTF8.toList
#guard staticWord? [("X", "hello")] (removeWord .finish false [.literal "l".toUTF8]) == some "hello".toUTF8.toList
#guard staticWord? [("X", "hello")] (removeWord .finish true [.literal "l".toUTF8]) == some "hello".toUTF8.toList
#guard staticWord? [("X", "h")] (removeWord .start false [.literal "h".toUTF8]) == some []
#guard staticWord? [("X", "o")] (removeWord .finish false [.literal "o".toUTF8]) == some []
#guard staticWord? [("X", "hello")] (removeWord .start false [.literal "hello".toUTF8]) == some []
#guard staticWord? [("X", "hello")] (removeWord .start false [.literal "helloo".toUTF8]) == some "hello".toUTF8.toList
#guard staticWord? [] (removeWord .start false [.literal "h".toUTF8]) == some []
#guard staticWord? [("X", "")] (removeWord .finish true [.literal "o".toUTF8]) == some []
-- Pattern removal: glob, quoted and escaped patterns stay rejected.
#guard staticWord? [("X", "hello")] (removeWord .start false [.star]) == none
#guard staticWord? [("X", "hello")] (removeWord .start false [.question]) == none
#guard staticWord? [("X", "hello")] (removeWord .start false [.literal "*".toUTF8]) == none
#guard staticWord? [("X", "hello")] (removeWord .start false [.doubleQuoted [.literal "h".toUTF8]]) == none
#guard staticWord? [("X", "hello")] (removeWord .start false [.escaped 104]) == none
#guard staticWord? [("X", "hello")] (removeWord .start false []) == some "hello".toUTF8.toList
#guard staticWord? [("X", "hello")] (removeWord .finish true []) == some "hello".toUTF8.toList
#guard staticWord? [("X", "hello"), ("E", "")] (removeWord .start false
    [.parameter (.bare (.variable "E".toUTF8 none))]) == some "hello".toUTF8.toList
#guard staticWord? [("X", "hello")] (removeWord .start false [.doubleQuoted []]) == none
#guard staticWord? [("X", "hello")] (removeWord .finish false
    [.parameter (.bare (.variable "Y".toUTF8 none))]) == some "hello".toUTF8.toList
-- Pattern removal, parsed.
#guard patExpand "cmd ${X#he}" == some "llo".toUTF8.toList
#guard patExpand "cmd ${X%lo}" == some "hel".toUTF8.toList
#guard patExpand "cmd ${X#h}" [("X", "hello")] == some "ello".toUTF8.toList
#guard patExpand "cmd ${X##h}" == some "ello".toUTF8.toList
#guard patExpand "cmd ${X%%o}" == some "hell".toUTF8.toList
#guard patExpand "cmd ${X#*}" == none
#guard patExpand "cmd ${X#\"h\"}" == none
#guard patExpand "cmd ${X#he}" [] == some []
#guard patExpand "cmd ${X%na}" [("X", "banana")] == some "bana".toUTF8.toList
#guard patExpand "cmd ${X#ba}" [("X", "banana")] == some "nana".toUTF8.toList
#guard patExpand "cmd ${X##ba}" [("X", "banana")] == some "nana".toUTF8.toList
#guard patExpand "cmd ${X#h}" [("X", "")] == some []
#guard patExpand "cmd ${X#hello}" [("X", "hellohello")] == some "hello".toUTF8.toList
#guard patExpand "cmd ${X##hello}" [("X", "hellohello")] == some "hello".toUTF8.toList
#guard patExpand "cmd ${X%hello}" [("X", "hellohello")] == some "hello".toUTF8.toList
#guard patExpand "cmd ${X%%hello}" [("X", "hellohello")] == some "hello".toUTF8.toList
#guard patExpand "cmd ${X##h}" [("X", "hh")] == some "h".toUTF8.toList
#guard patExpand "cmd ${X%%o}" [("X", "oo")] == some "o".toUTF8.toList
-- Only the first `/`, `#` or `%` after `${X/` belongs to the operator.
#guard patExpand "cmd ${X//#a/x}" [("X", "a#a%a")] == some "ax%a".toUTF8.toList
#guard patExpand "cmd ${X//%a/x}" [("X", "a#a%a")] == some "a#ax".toUTF8.toList
#guard patExpand "cmd ${X/#%a/x}" [("X", "a#a%a")] == some "a#a%a".toUTF8.toList
#guard patExpand "cmd ${X/#a/x}" [("X", "a#a%a")] == some "x#a%a".toUTF8.toList
#guard patExpand "cmd ${X/%a/x}" [("X", "a#a%a")] == some "a#a%x".toUTF8.toList
-- An unquoted `&` in the replacement stands for the matched text.
#guard patExpand "cmd ${X/h/&&}" == none
#guard patExpand "cmd ${X/&/x}" [("X", "a&b")] == some "axb".toUTF8.toList

-- Replacement: first, all, anchored, and deletion.
#guard staticWord? [("X", "hello")] (replaceWord .first [.literal "l".toUTF8]
    (some [.literal "L".toUTF8])) == some "heLlo".toUTF8.toList
#guard staticWord? [("X", "hello")] (replaceWord .all [.literal "l".toUTF8]
    (some [.literal "L".toUTF8])) == some "heLLo".toUTF8.toList
#guard staticWord? [("X", "hello")] (replaceWord .first [.literal "z".toUTF8]
    (some [.literal "Z".toUTF8])) == some "hello".toUTF8.toList
#guard staticWord? [("X", "hello")] (replaceWord .first [.literal "ell".toUTF8]
    (some [.literal "ELL".toUTF8])) == some "hELLo".toUTF8.toList
#guard staticWord? [("X", "hello")] (replaceWord .all [.literal "ell".toUTF8] none) ==
  some "ho".toUTF8.toList
#guard staticWord? [("X", "hello")] (replaceWord .first [.literal "l".toUTF8] none) ==
  some "helo".toUTF8.toList
#guard staticWord? [("X", "hello")] (replaceWord .all [.literal "l".toUTF8] none) ==
  some "heo".toUTF8.toList
#guard staticWord? [("X", "hello")] (replaceWord (.anchored .start) [.literal "h".toUTF8]
    (some [.literal "H".toUTF8])) == some "Hello".toUTF8.toList
#guard staticWord? [("X", "hello")] (replaceWord (.anchored .start) [.literal "z".toUTF8]
    (some [.literal "Z".toUTF8])) == some "hello".toUTF8.toList
#guard staticWord? [("X", "hello")] (replaceWord (.anchored .finish) [.literal "o".toUTF8]
    (some [.literal "O".toUTF8])) == some "hellO".toUTF8.toList
#guard staticWord? [("X", "hello")] (replaceWord (.anchored .finish) [.literal "l".toUTF8]
    (some [.literal "L".toUTF8])) == some "hello".toUTF8.toList
#guard staticWord? [("X", "aaaa")] (replaceWord .all [.literal "aa".toUTF8]
    (some [.literal "X".toUTF8])) == some "XX".toUTF8.toList
#guard staticWord? [("X", "aaa")] (replaceWord .all [.literal "aa".toUTF8]
    (some [.literal "X".toUTF8])) == some "Xa".toUTF8.toList
#guard staticWord? [("X", "banana")] (replaceWord .first [.literal "a".toUTF8]
    (some [.literal "A".toUTF8])) == some "bAnana".toUTF8.toList
#guard staticWord? [("X", "banana")] (replaceWord .all [.literal "a".toUTF8]
    (some [.literal "A".toUTF8])) == some "bAnAnA".toUTF8.toList
#guard staticWord? [("X", "banana")] (replaceWord .all [.literal "an".toUTF8]
    (some [.literal "X".toUTF8])) == some "bXXa".toUTF8.toList
#guard staticWord? [] (replaceWord .first [.literal "l".toUTF8] (some [.literal "L".toUTF8])) ==
  some []
-- Case conversion: hand-built words, then parsed words through `patExpand`.
/-- A `${X^pat}` / `${X^^pat}` / `${X,pat}` / `${X,,pat}` word. -/
def caseWord (upper all : Bool) (pat : Option (List WordPart)) : Word :=
  ⟨⟨0, 0⟩, [.parameter (.braced false (.variable "X".toUTF8 none)
    (.changeCase upper all pat))]⟩

/-- A `${X~pat}` / `${X~~pat}` word. -/
def toggleWord (all : Bool) (pat : Option (List WordPart)) : Word :=
  ⟨⟨0, 0⟩, [.parameter (.braced false (.variable "X".toUTF8 none)
    (.toggleCase all pat))]⟩

-- No pattern: every character converts when doubled, only the first when not.
#guard staticWord? [("X", "hello")] (caseWord true true none) == some "HELLO".toUTF8.toList
#guard staticWord? [("X", "Hello")] (caseWord false true none) == some "hello".toUTF8.toList
#guard staticWord? [("X", "hello")] (caseWord true false none) == some "Hello".toUTF8.toList
#guard staticWord? [("X", "Hello")] (caseWord false false none) == some "hello".toUTF8.toList
#guard staticWord? [("X", "HeLLo")] (toggleWord true none) == some "hEllO".toUTF8.toList
#guard staticWord? [("X", "HeLLo")] (toggleWord false none) == some "heLLo".toUTF8.toList
#guard staticWord? [] (caseWord true true none) == some []
#guard staticWord? [] (toggleWord true none) == some []
#guard staticWord? [("X", "")] (caseWord true true none) == some []
#guard staticWord? [("X", "aAbB1!x")] (caseWord true true none) == some "AABB1!X".toUTF8.toList
#guard staticWord? [("X", "aAbB1!x")] (caseWord false true none) == some "aabb1!x".toUTF8.toList
#guard staticWord? [("X", "aAbB1!x")] (toggleWord true none) == some "AaBb1!X".toUTF8.toList
-- Literal patterns match one character; doubled forms convert every match.
#guard staticWord? [("X", "hello")] (caseWord true true (some [.literal "l".toUTF8]))
    == some "heLLo".toUTF8.toList
#guard staticWord? [("X", "hello")] (caseWord true false (some [.literal "l".toUTF8]))
    == some "hello".toUTF8.toList
#guard staticWord? [("X", "hello")] (caseWord true false (some [.literal "h".toUTF8]))
    == some "Hello".toUTF8.toList
#guard staticWord? [("X", "hello")] (caseWord true true (some [.literal "z".toUTF8]))
    == some "hello".toUTF8.toList
#guard staticWord? [("X", "hello")] (caseWord false true (some [.literal "H".toUTF8]))
    == some "hello".toUTF8.toList
#guard staticWord? [("X", "hello")] (toggleWord true (some [.literal "l".toUTF8]))
    == some "heLLo".toUTF8.toList
-- `*` and `?` match every character; a quoted `*` is a literal.
#guard staticWord? [("X", "hello")] (caseWord true true (some [.star]))
    == some "HELLO".toUTF8.toList
#guard staticWord? [("X", "hello")] (caseWord true true (some [.question]))
    == some "HELLO".toUTF8.toList
#guard staticWord? [("X", "a*b")] (caseWord true true (some [.singleQuoted "*".toUTF8]))
    == some "a*b".toUTF8.toList
#guard staticWord? [("X", "hello")] (caseWord true true (some [.singleQuoted "l".toUTF8]))
    == some "heLLo".toUTF8.toList
#guard staticWord? [("X", "hello")] (caseWord true false (some [.star]))
    == some "Hello".toUTF8.toList
-- Bracket classes: members, ranges, negation, leading `]` and trailing `-`.
#guard staticWord? [("X", "hello")] (caseWord true true (some [.bracket [.literal "aeiou".toUTF8]]))
    == some "hEllO".toUTF8.toList
#guard staticWord? [("X", "hello")] (caseWord true true (some [.bracket [.literal "a-c".toUTF8]]))
    == some "hello".toUTF8.toList
#guard staticWord? [("X", "hello")] (caseWord true true (some [.bracket [.literal "a-z".toUTF8]]))
    == some "HELLO".toUTF8.toList
#guard staticWord? [("X", "hello")] (caseWord true true (some [.bracket [.literal "^a".toUTF8]]))
    == some "HELLO".toUTF8.toList
#guard staticWord? [("X", "hello")] (caseWord true true (some [.bracket [.literal "!a".toUTF8]]))
    == some "HELLO".toUTF8.toList
#guard staticWord? [("X", "hello")] (caseWord true true (some [.bracket [.literal "l-o".toUTF8]]))
    == some "heLLO".toUTF8.toList
#guard staticWord? [("X", "hello")] (caseWord true true (some [.bracket [.literal "^l".toUTF8]]))
    == some "HEllO".toUTF8.toList
#guard staticWord? [("X", "a]b-c")] (caseWord true true (some [.bracket [.literal "]a".toUTF8]]))
    == some "A]b-c".toUTF8.toList
#guard staticWord? [("X", "a]b-c")] (caseWord true true (some [.bracket [.literal "a-".toUTF8]]))
    == some "A]b-c".toUTF8.toList
#guard staticWord? [("X", "a]b-c")] (caseWord true true (some [.bracket [.literal "-a".toUTF8]]))
    == some "A]b-c".toUTF8.toList
#guard staticWord? [("X", "hello")] (caseWord true true (some [.bracket [.literal "^a-c".toUTF8]]))
    == some "HELLO".toUTF8.toList
-- An empty pattern is the same as no pattern; a dynamic operand rejects.
#guard staticWord? [("X", "hello")] (caseWord true true (some [])) == some "HELLO".toUTF8.toList
#guard staticWord? [("X", "HeLLo")] (caseWord false false (some [])) == some "heLLo".toUTF8.toList
#guard staticWord? [("X", "é")] (caseWord true true (some [])) ==
  staticWord? [("X", "é")] (caseWord true true none)
#guard staticWord? [("X", "é")] (toggleWord true (some [])) ==
  staticWord? [("X", "é")] (toggleWord true none)
#guard staticWord? [("X", "hello")] (caseWord true true (some [.doubleQuoted []])) == none
#guard staticWord? [("X", "hello")] (caseWord true true (some [.star,
    .command .dollarParen { terminated := [], final := none }])) == none
#guard staticWord? [("X", "hello")] (caseWord true true (some [.star,
    .arithmetic .doubleParen []])) == none
-- Parsed words: the same table through `patExpand`.
#guard patExpand "cmd ${X#}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X##}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X%}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X%%}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X/}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X//}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X/#}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X/%}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X/#X}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X/%X}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X/#$E}" [("X", "hello"), ("E", "")] == some "hello".toUTF8.toList
#guard patExpand "cmd ${X/#$E/X}" [("X", "hello"), ("E", "")] == some "Xhello".toUTF8.toList
#guard patExpand "cmd ${X/$E/X}" [("X", "hello"), ("E", "")] == some "hello".toUTF8.toList
#guard patExpand "cmd ${X^^}" == some "HELLO".toUTF8.toList
#guard patExpand "cmd ${X,,}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X^}" == some "Hello".toUTF8.toList
#guard patExpand "cmd ${X,}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X~}" == some "Hello".toUTF8.toList
#guard patExpand "cmd ${X~~}" == some "HELLO".toUTF8.toList
#guard patExpand "cmd ${X^^[aeiou]}" == some "hEllO".toUTF8.toList
#guard patExpand "cmd ${X,,[aeiou]}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X^^*}" == some "HELLO".toUTF8.toList
#guard patExpand "cmd ${X^^?}" == some "HELLO".toUTF8.toList
#guard patExpand "cmd ${X^^[a-z]}" == some "HELLO".toUTF8.toList
#guard patExpand "cmd ${X^^[^a]}" == some "HELLO".toUTF8.toList
#guard patExpand "cmd ${X^^[!a]}" == some "HELLO".toUTF8.toList
#guard patExpand "cmd ${X^^[a-c]}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X^^[^a-c]}" == some "HELLO".toUTF8.toList
#guard patExpand "cmd ${X^^[l]}" == some "heLLo".toUTF8.toList
#guard patExpand "cmd ${X^^[^l]}" == some "HEllO".toUTF8.toList
#guard patExpand "cmd ${X^^[!l]}" == some "HEllO".toUTF8.toList
#guard patExpand "cmd ${X^^[l-o]}" == some "heLLO".toUTF8.toList
#guard patExpand "cmd ${X^^}" [("X", "aAbB1!x")] == some "AABB1!X".toUTF8.toList
#guard patExpand "cmd ${X,,}" [("X", "aAbB1!x")] == some "aabb1!x".toUTF8.toList
#guard patExpand "cmd ${X~~}" [("X", "aAbB1!x")] == some "AaBb1!X".toUTF8.toList
#guard patExpand "cmd ${X~~[a-z]}" [("X", "aAbB1!x")] == some "AABB1!X".toUTF8.toList
#guard patExpand "cmd ${X~~[A-Z]}" [("X", "aAbB1!x")] == some "aabb1!x".toUTF8.toList
#guard patExpand "cmd ${X,,}" [("X", "Hello World")] == some "hello world".toUTF8.toList
#guard patExpand "cmd ${X~~}" [("X", "Hello World")] == some "hELLO wORLD".toUTF8.toList
#guard patExpand "cmd ${X,,H}" [("X", "Hello")] == some "hello".toUTF8.toList
#guard patExpand "cmd ${X^h}" == some "Hello".toUTF8.toList
#guard patExpand "cmd ${X^l}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X~l}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X^^h}" == some "Hello".toUTF8.toList
#guard patExpand "cmd ${X^^\"l\"}" == some "heLLo".toUTF8.toList
#guard patExpand "cmd ${X^^l}" == some "heLLo".toUTF8.toList
#guard patExpand "cmd ${X^^\"h\"}" == some "Hello".toUTF8.toList
#guard patExpand "cmd ${X^^\\l}" == some "heLLo".toUTF8.toList
#guard patExpand "cmd ${X^^$P}" [("X", "hello"), ("P", "l")] == some "heLLo".toUTF8.toList
#guard patExpand "cmd ${X^^$P}" [("X", "hello"), ("P", "*")] == some "HELLO".toUTF8.toList
#guard patExpand "cmd ${X^^\"$P\"}" [("X", "hello"), ("P", "*")] == some "hello".toUTF8.toList
#guard patExpand "cmd ${X^^$P}" [("X", "ab"), ("P", "a*")] == some "Ab".toUTF8.toList
#guard patExpand "cmd ${X^^$UNSET}" == some "HELLO".toUTF8.toList
#guard patExpand "cmd ${X^$UNSET}" == some "Hello".toUTF8.toList
#guard patExpand "cmd ${X~~$UNSET}" == some "HELLO".toUTF8.toList
-- A default can give a quoted empty pattern, which matches nothing in Bash.
#guard patExpand "cmd ${X^^${E:-\"\"}}" [("X", "hello")] == none
#guard patExpand "cmd ${X~~${E:-\"\"}}" [("X", "hello")] == none
#guard patExpand "cmd ${X^^${E}}" [("X", "hello"), ("E", "")] == some "HELLO".toUTF8.toList
-- A continuation can come between the bytes of an operator.
#guard patExpand "cmd ${X//\\\n//-}" [("X", "a/b/c")] == some "a-b-c".toUTF8.toList
#guard patExpand "cmd ${X/\\\n/b/-}" [("X", "abb")] == some "a--".toUTF8.toList
#guard patExpand "cmd ${X^\\\n^}" [("X", "hello")] == some "HELLO".toUTF8.toList
#guard patExpand "cmd ${X%\\\n%o}" [("X", "hello")] == some "hell".toUTF8.toList
-- The third slash belongs to the pattern.
#guard patExpand "cmd ${X///}" [("X", "a/b/c")] == some "abc".toUTF8.toList
#guard patExpand "cmd ${X////-}" [("X", "a/b/c")] == some "a-b-c".toUTF8.toList
#guard patExpand "cmd ${X///b/-}" [("X", "a/b/c")] == some "a-/c".toUTF8.toList
#guard patExpand "cmd ${X/#//-}" [("X", "a/b")] == some "/-a/b".toUTF8.toList
#guard patExpand "cmd ${X^^\"\"}" == none
#guard patExpand "cmd ${X^^}" [] == some []
#guard patExpand "cmd ${X^}" [] == some []
#guard patExpand "cmd ${X^^}" [("X", "")] == some []
#guard patExpand "cmd ${X^^}" [("X", "1")] == some "1".toUTF8.toList
-- Case mapping outside ASCII depends on the locale.
#guard patExpand "cmd ${X^^}" [("X", "éèê")] == none
#guard patExpand "cmd ${X~}" [("X", "aé")] == none
#guard patExpand "cmd ${X^^é}" == none
-- Two or more non-star tokens match nothing; stars around one token still match.
#guard ["ab", "?h", "a??", "h?", "??"].all fun p =>
  patExpand ("cmd ${X^^" ++ p ++ "}") [("X", "hello"), ("P", "h")] == some "hello".toUTF8.toList
-- Extended patterns in a case-conversion operand are recognised as
-- pattern syntax even with `extglob` off (the parser's default
-- context), so the unsupported node rejects instead of the
-- operator bytes matching as literals. The differential test pins
-- Bash's actual conversion for the same inputs.
#guard patExpand "cmd ${X^^@(a|b)}" [("X", "abc")] == none
#guard patExpand "cmd ${X^^!(a)}" [("X", "abc")] == none
#guard patExpand "cmd ${X^@(a|b)}" [("X", "abc")] == none
#guard patExpand "cmd ${X~~@(a)}" [("X", "abc")] == none
#guard patExpand "cmd ${X^^+(h)}" == none
#guard patExpand "cmd ${X^^?(h)}" == none
#guard patExpand "cmd ${X^^*(h)}" == none
#guard patExpand "cmd ${X^^a@(b)}" == none
#guard patExpand "cmd ${X^^@(a|b)}" [] == some []
-- Quoted or escaped operator bytes stay literal: a quoted `@`
-- never starts an extended pattern, and an escaped one does not
-- either, so these keep their single-character pattern meaning.
#guard patExpand "cmd ${X^^\"@(a)\"}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X^^\\@(a)}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X^^'@(a)'}" == some "hello".toUTF8.toList
-- An extended pattern still parses with `extglob` on.
#guard (Id.run do
  let .parsed script _ := parseScript { extglob := true } "cmd ${X^^@(a|b)}".toUTF8 | return false
  let [⟨_, Command.simple parts⟩] := script.body.commands | return false
  let some w :=
    (parts.toList.reverse.find? fun p => match p with | .word _ => true | _ => false).bind
      (fun p => match p with | .word w => some w | _ => none) | return false
  return w.parts.any fun q => match q with
    | .parameter (.braced false _ (.changeCase true true (some pat))) =>
        pat.any fun r => match r with | .extglob _ _ => true | _ => false
    | _ => false)
-- With `extglob` off, the same parse yields the extended node, not
-- literal bytes, so a default operand's extglob handling is untouched.
#guard (Id.run do
  let .parsed script _ := parseScript {} "cmd ${X^^@(a|b)}".toUTF8 | return false
  let [⟨_, Command.simple parts⟩] := script.body.commands | return false
  let some w :=
    (parts.toList.reverse.find? fun p => match p with | .word _ => true | _ => false).bind
      (fun p => match p with | .word w => some w | _ => none) | return false
  return w.parts.any fun q => match q with
    | .parameter (.braced false _ (.changeCase true true (some pat))) =>
        pat.any fun r => match r with | .extglob _ _ => true | _ => false
    | _ => false)
-- Escaped or dynamic members inside a bracket stay rejected.
#guard patExpand "cmd ${X^^[a\\-l]}" == none
#guard patExpand "cmd ${X^^[$P]}" [("X", "hello"), ("P", "h")] == none
#guard patExpand "cmd ${X^^a*}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X^^*p}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X^^a*b}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X^^**}" == some "HELLO".toUTF8.toList
#guard patExpand "cmd ${X^^*?}" == some "HELLO".toUTF8.toList
#guard patExpand "cmd ${X^^?*}" == some "HELLO".toUTF8.toList
#guard patExpand "cmd ${X^^*h}" == some "Hello".toUTF8.toList
#guard patExpand "cmd ${X^^h*}" == some "Hello".toUTF8.toList
-- POSIX classes inside brackets, alone and mixed with members and ranges.

-- Two or more POSIX classes directly inside one bracket: the parser
-- yields consecutive `.bracket` parts sharing one closing `]`.
#guard patExpand "cmd ${X^^[[:alpha:][:digit:]]}" == some "HELLO".toUTF8.toList
#guard patExpand "cmd ${X^^[[:alpha:][:digit:]]}" [("X", "abc123")] == some "ABC123".toUTF8.toList
#guard patExpand "cmd ${X^^[[:digit:][:alpha:]]}" [("X", "abc123")] == some "ABC123".toUTF8.toList
#guard patExpand "cmd ${X^^[[:alpha:][:alpha:]]}" [("X", "abc123")] == some "ABC123".toUTF8.toList
#guard patExpand "cmd ${X^^[[:alpha:][:digit:][:upper:]]}" [("X", "abc123")] == some "ABC123".toUTF8.toList
#guard patExpand "cmd ${X^^[[.a.][:digit:]]}" [("X", "abc123")] == some "Abc123".toUTF8.toList
#guard patExpand "cmd ${X,,[[:alpha:][:digit:]]}" [("X", "ABC123")] == some "abc123".toUTF8.toList
#guard patExpand "cmd ${X~~[[:alpha:][:digit:]]}" [("X", "aB3")] == some "Ab3".toUTF8.toList
-- An unterminated bracket is a literal in Bash and matches nothing.
#guard patExpand "cmd ${X^^[[:alpha:]}" == none
#guard patExpand "cmd ${X^^[a[]a]}" == none
-- Two separately closed brackets need two characters, so a
-- single-character case-conversion pattern never matches; merging
-- them into one class would convert. A `]` between the brackets
-- closes the first even when it ends in a POSIX-class opener.
#guard patExpand "cmd ${X^^[a-c][[:alpha:]]}" [("X", "abc")] == some "abc".toUTF8.toList
#guard patExpand "cmd ${X^^[[:alpha:]][[:digit:]]}" [("X", "abc123")] == some "abc123".toUTF8.toList
#guard patExpand "cmd ${X^^[a-c][b]}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X^^[a][b]}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X^^[a][*]}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X^^[*][a]}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X^^[a][?]}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X^^[?][a]}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X,,[a-c][[:alpha:]]}" [("X", "ABC")] == some "ABC".toUTF8.toList
#guard patExpand "cmd ${X~~[a-c][[:alpha:]]}" [("X", "abc")] == some "abc".toUTF8.toList
#guard patExpand "cmd ${X^[]}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X^^[[:alpha:]]}" == some "HELLO".toUTF8.toList
#guard patExpand "cmd ${X^^[[:digit:]]}" [("X", "h3llo")] == some "h3llo".toUTF8.toList
#guard patExpand "cmd ${X^^[^[:digit:]]}" == some "HELLO".toUTF8.toList
#guard patExpand "cmd ${X^^[![:digit:]]}" == some "HELLO".toUTF8.toList
#guard patExpand "cmd ${X^^[[:alpha:]x]}" == some "HELLO".toUTF8.toList
#guard patExpand "cmd ${X^^[[:alpha:]-]}" == some "HELLO".toUTF8.toList
#guard patExpand "cmd ${X^^[[:alpha:]z]}" == some "HELLO".toUTF8.toList
#guard patExpand "cmd ${X^^[[:alpha:]-a]}" == some "HELLO".toUTF8.toList
#guard patExpand "cmd ${X^^[[:alpha:]a-]}" == some "HELLO".toUTF8.toList
#guard patExpand "cmd ${X^^[[:alpha:]z-a]}" == some "HELLO".toUTF8.toList
#guard patExpand "cmd ${X^^[[:alpha:]0-9]}" == some "HELLO".toUTF8.toList
#guard patExpand "cmd ${X^^[[:alpha:]-[:digit:]]}" [("X", "h3-")] == some "H3-".toUTF8.toList
#guard patExpand "cmd ${X^^[[:alpha:]a-[:digit:]]}" == some "HELLO".toUTF8.toList
#guard patExpand "cmd ${X^^[[:alnum:]]}" == some "HELLO".toUTF8.toList
#guard patExpand "cmd ${X^^[[:xdigit:]]}" == some "hEllo".toUTF8.toList
#guard patExpand "cmd ${X^^[[:space:]]}" [("X", "a b")] == some "a b".toUTF8.toList
#guard patExpand "cmd ${X^^[[:punct:]]}" [("X", "h!llo")] == some "h!llo".toUTF8.toList
#guard patExpand "cmd ${X^^[[:upper:]]}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X^^[[:lower:]]}" == some "HELLO".toUTF8.toList
#guard patExpand "cmd ${X^^[[.h.]]}" == some "Hello".toUTF8.toList
#guard patExpand "cmd ${X^^[[:foo:]]}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X^^[[:foo:]a]}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X^^[a-[:alpha:]]}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X^^[^a-[:alpha:]]}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X^^[[:alpha:]]x}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X^^$E}" [("X", "hello"), ("E", "")] == some "HELLO".toUTF8.toList
#guard patExpand "cmd ${X~}" [("X", "HeLLo")] == some "heLLo".toUTF8.toList
#guard patExpand "cmd ${X^^[[:alpha:]-]z}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X^^[[:alpha:]]*p}" == some "hello".toUTF8.toList
#guard patExpand "cmd ${X^^[]a]}" [("X", "a]b-c")] == some "A]b-c".toUTF8.toList
#guard patExpand "cmd ${X^^[a-]}" [("X", "a]b-c")] == some "A]b-c".toUTF8.toList
#guard patExpand "cmd ${X^^[-a]}" [("X", "a]b-c")] == some "A]b-c".toUTF8.toList

-- Replacement: glob, quoted, escaped and dynamic operands stay rejected.
#guard staticWord? [("X", "hello")] (replaceWord .first [.star] (some [.literal "L".toUTF8])) == none
#guard staticWord? [("X", "hello")] (replaceWord .first [.literal "*".toUTF8]
    (some [.literal "L".toUTF8])) == none
#guard staticWord? [("X", "hello")] (replaceWord .first [.literal "l".toUTF8]
    (some [.literal "*".toUTF8])) == none
#guard staticWord? [("X", "hello")] (replaceWord .first [.doubleQuoted [.literal "l".toUTF8]]
    (some [.literal "L".toUTF8])) == none
#guard staticWord? [("X", "hello")] (replaceWord .first [.escaped 108]
    (some [.literal "L".toUTF8])) == none
#guard staticWord? [("X", "hello")] (replaceWord .first [] (some [.literal "L".toUTF8])) == some "hello".toUTF8.toList
#guard staticWord? [("X", "hello")] (replaceWord .all [] (some [.literal "L".toUTF8])) == some "hello".toUTF8.toList
#guard staticWord? [("X", "hello")] (replaceWord (.anchored .start) [] (some [.literal "L".toUTF8])) == some "Lhello".toUTF8.toList
#guard staticWord? [("X", "hello")] (replaceWord (.anchored .finish) [] (some [.literal "L".toUTF8])) == some "helloL".toUTF8.toList
#guard staticWord? [("X", "hello")] (replaceWord (.anchored .start) [] none) == some "hello".toUTF8.toList
#guard staticWord? [("X", "hello"), ("E", "")] (replaceWord (.anchored .start)
    [.parameter (.bare (.variable "E".toUTF8 none))] (some [.literal "L".toUTF8])) == some "Lhello".toUTF8.toList
#guard staticWord? [("X", "hello")] (replaceWord .first [.doubleQuoted []] (some [.literal "L".toUTF8])) == none
-- An explicitly empty replacement deletes the match, like an absent one.
#guard staticWord? [("X", "hello")] (replaceWord .first [.literal "l".toUTF8] (some [])) ==
  some "helo".toUTF8.toList
#guard staticWord? [("X", "hello")] (replaceWord .all [.literal "l".toUTF8] (some [])) ==
  some "heo".toUTF8.toList
#guard staticWord? [("X", "hello")] (replaceWord .first [.literal "l".toUTF8]
    (some [.parameter (.bare (.variable "Y".toUTF8 none))])) == none
#guard staticWord? [("X", "hello")] (replaceWord .first [.literal "l".toUTF8]
    (some [.star])) == none
-- Replacement, parsed.
#guard patExpand "cmd ${X//l/L}" == some "heLLo".toUTF8.toList
#guard patExpand "cmd ${X/l}" == some "helo".toUTF8.toList
#guard patExpand "cmd ${X//l}" == some "heo".toUTF8.toList
#guard patExpand "cmd ${X/#h/H}" == some "Hello".toUTF8.toList
#guard patExpand "cmd ${X/%o/O}" == some "hellO".toUTF8.toList
#guard patExpand "cmd ${X/#h}" == some "ello".toUTF8.toList
#guard patExpand "cmd ${X/%o}" == some "hell".toUTF8.toList
#guard patExpand "cmd ${X//aa/X}" [("X", "aaaa")] == some "XX".toUTF8.toList
#guard patExpand "cmd ${X//aa/X}" [("X", "aaa")] == some "Xa".toUTF8.toList
#guard patExpand "cmd ${X//aa/X}" [("X", "aa")] == some "X".toUTF8.toList
#guard patExpand "cmd ${X/a/A}" [("X", "banana")] == some "bAnana".toUTF8.toList
#guard patExpand "cmd ${X//a/A}" [("X", "banana")] == some "bAnAnA".toUTF8.toList
#guard patExpand "cmd ${X//an/X}" [("X", "banana")] == some "bXXa".toUTF8.toList
#guard patExpand "cmd ${X#\"h\"}" == none
#guard patExpand "cmd ${X/\\l/L}" == none
#guard patExpand "cmd ${X//\"\"/X}" == none
#guard patExpand "cmd ${X//l/L}" [] == some []
#guard patExpand "cmd ${X//aa/X}" [("X", "aaaaa")] == some "XXa".toUTF8.toList
#guard patExpand "cmd ${X/aa/X}" [("X", "aaaaa")] == some "Xaaa".toUTF8.toList
#guard patExpand "cmd ${X//l/L}" [("X", "llll")] == some "LLLL".toUTF8.toList
#guard patExpand "cmd ${X/l/L}" [("X", "llll")] == some "Llll".toUTF8.toList
#guard patExpand "cmd ${X//aa/}" [("X", "aaaa")] == some "".toUTF8.toList
#guard patExpand "cmd ${X/#hh/H}" [("X", "hhh")] == some "Hh".toUTF8.toList
#guard patExpand "cmd ${X/%hh/H}" [("X", "hhh")] == some "hH".toUTF8.toList
#guard patExpand "cmd ${X//h/H}" [("X", "")] == some "".toUTF8.toList
#guard patExpand "cmd ${X//a/}" [("X", "banana")] == some "bnn".toUTF8.toList
#guard patExpand "cmd ${X//n/}" [("X", "banana")] == some "baaa".toUTF8.toList
#guard patExpand "cmd ${X#h}" [("X", "ah")] == some "ah".toUTF8.toList
#guard patExpand "cmd ${X%h}" [("X", "ha")] == some "ha".toUTF8.toList

-- Planning: file redirections, duplication order and fail-closed cases.
#guard planFile [] .output .implicitFd .write (lit "/tmp/out") ==
  some [.open "/tmp/out" { access := .wronly, creat := true, trunc := true } [1]]
#guard planFile [] .output (FdSource.number 2) (FileOp.append) (lit "log") ==
  some [.open "log" { access := .wronly, creat := true, append := true } [2]]
#guard planFile [] .input .implicitFd .read (lit "in") ==
  some [.open "in" { access := .rdonly } [0]]
#guard planDup [] .output (FdSource.number 2) (.copy 1) == some [.dup2 1 2]
#guard planDup [] .output (FdSource.number 2) (.close) == some [.close 2]
#guard planDup [] .output .implicitFd (.move 1) == some []
#guard planDup [] .output (FdSource.number 2) (.move 1) == some [.dup2 1 2, .close 1]
-- Word operands: a quoted number duplicates, `n-` moves, `-` closes, and any
-- other string is a file on both 1 and 2 for an implicit output source.
#guard planDup [] .output .implicitFd (.word (lit "x")) ==
  some [.open "x" { access := .wronly, creat := true, trunc := true } [1, 2]]
#guard planDup [] .output .implicitFd (.word (lit "2")) == some [.dup2 2 1]
#guard planDup [] .output .implicitFd (.word (lit "02")) == some [.dup2 2 1]
#guard planDup [] .output .implicitFd (.word (lit "1")) == some []
#guard planDup [] .output .implicitFd (.word (lit "2-")) == some [.dup2 2 1, .close 2]
#guard planDup [] .output .implicitFd (.word (lit "1-")) == some []
#guard planDup [] .output .implicitFd (.word (lit "-")) == some [.close 1]
#guard planDup [] .output .implicitFd (.word (lit "x-")) == none
#guard planDup [] .output .implicitFd (.word (lit "")) ==
  some [.open "" { access := .wronly, creat := true, trunc := true } [1, 2]]
#guard planDup [] .output .implicitFd (.word ⟨⟨0, 0⟩, [.doubleQuoted [.literal "2".toUTF8]]⟩) ==
  some [.dup2 2 1]
#guard planDup [] .output .implicitFd (.word ⟨⟨0, 0⟩, [.doubleQuoted [.parameter (.bare (.variable "N".toUTF8 none))]]⟩) ==
  some [.open "" { access := .wronly, creat := true, trunc := true } [1, 2]]
#guard planDup [("N", "2")] .output .implicitFd (.word ⟨⟨0, 0⟩, [.doubleQuoted [.parameter (.bare (.variable "N".toUTF8 none))]]⟩) ==
  some [.dup2 2 1]
#guard planDup [("N", "f")] .output .implicitFd (.word ⟨⟨0, 0⟩, [.doubleQuoted [.parameter (.bare (.variable "N".toUTF8 none))]]⟩) ==
  some [.open "f" { access := .wronly, creat := true, trunc := true } [1, 2]]
#guard planDup [] .output (FdSource.number 3) (.word (lit "2")) == some [.dup2 2 3]
#guard planDup [] .output (FdSource.number 3) (.word (lit "2-")) == some [.dup2 2 3, .close 2]
#guard planDup [] .output (FdSource.number 3) (.word (lit "-")) == some [.close 3]
#guard planDup [] .output (FdSource.number 3) (.word (lit "f")) == none
#guard planDup [] .input .implicitFd (.word (lit "0")) == some []
#guard planDup [] .input .implicitFd (.word (lit "1")) == some [.dup2 1 0]
#guard planDup [] .input .implicitFd (.word (lit "f")) == none
#guard planDup [] .input .implicitFd (.word (lit "-")) == some [.close 0]
#guard planDup [] .input (FdSource.number 3) (.word (lit "0")) == some [.dup2 0 3]
#guard digitsValue? "0" == some 0
#guard digitsValue? "10" == some 10
#guard digitsValue? "" == none
#guard digitsValue? "1x" == none
#guard digitsValue? "+1" == none
#guard planBoth [] false (lit "out") ==
  some [.open "out" { access := .wronly, creat := true, trunc := true } [1, 2]]
#guard planRedir [] ⟨⟨0, 0⟩, .variable "fd".toUTF8, .file .write (lit "x")⟩ == none
#guard planRedir [] ⟨⟨0, 0⟩, .implicitFd, .hereString (lit "x")⟩ == none

-- Parsed word operands plan by their expansion, quoted numbers included.
#guard (firstRedirs "cmd >&\"2\"").map (planRedirs [] ·) == some (some [.dup2 2 1])
#guard (firstRedirs "cmd >&\"2\"-").map (planRedirs [] ·) == some (some [.dup2 2 1, .close 2])
#guard (firstRedirs "cmd >&\"-\"").map (planRedirs [] ·) == some (some [.close 1])
#guard (firstRedirs "cmd >&file").map (planRedirs [] ·) ==
  some (some [.open "file" { access := .wronly, creat := true, trunc := true } [1, 2]])
#guard (firstRedirs "cmd >&\"file\"").map (planRedirs [] ·) ==
  some (some [.open "file" { access := .wronly, creat := true, trunc := true } [1, 2]])
#guard (firstRedirs "cmd 3>&\"2\"").map (planRedirs [] ·) == some (some [.dup2 2 3])
#guard (firstRedirs "cmd 3>&\"f\"").map (planRedirs [] ·) == some none
#guard (firstRedirs "cmd <&\"0\"").map (planRedirs [] ·) == some (some [])
#guard (firstRedirs "cmd <&\"1\"").map (planRedirs [] ·) == some (some [.dup2 1 0])
#guard (firstRedirs "cmd <&\"f\"").map (planRedirs [] ·) == some none
#guard (firstRedirs "cmd >&\"$N\"").map (planRedirs [("N", "2")] ·) == some (some [.dup2 2 1])
#guard (firstRedirs "cmd >&$N").map (planRedirs [("N", "2")] ·) == some none
#guard (firstRedirs "cmd >&\"$N\"").map (planRedirs [("N", "f")] ·) ==
  some (some [.open "f" { access := .wronly, creat := true, trunc := true } [1, 2]])

-- Parsed redirections plan identically to the hand-built ones, in order.
#guard (firstRedirs "cmd >out 2>&1").isSome
#guard (firstRedirs "cmd >out 2>&1").map List.length == some 2
#guard (planRedirs [] ((firstRedirs "cmd >out 2>&1").getD [])).map List.length == some 2
#guard (planRedirs [] ((firstRedirs "cmd 2>&1>out").getD [])).map List.length == some 2
#guard (planRedirs [] ((firstRedirs "cmd >out").getD [])).map List.length == some 1
#guard (planRedirs [] ((firstRedirs "cmd {fd}>out").getD [])) == none
#guard (planRedirs [] ((firstRedirs "cmd <<EOF\nbody\nEOF\n").getD [])) == none

-- Execution: `>out` installs the opened file on descriptor 1, and
-- writing through 1 writes the file; `2>&1` afterwards shares that
-- description, so both write the same offset.
#guard passes do
  let (res, w) := runRedirs {} [] ((firstRedirs "cmd >out 2>&1").getD [])
  match res with | .ok _ => pure () | _ => failure
  modify fun _ => w
  call (.write 1 [65, 66]) (.okNat 2)
  call (.write 2 [67]) (.okNat 1)
  call (.open "out" { access := .rdonly }) (.okFd 0)
  call (.read 0 8) (.okBytes [65, 66, 67])

-- Execution: `2>&1` before `>out` leaves descriptor 2 on the original
-- descriptor 1, so both writes go to the original file, not `out`.
#guard passes do
  call (.open "/orig" rw) (.okFd 0)
  call (.dup 0) (.okFd 1)
  let (res, w) := runRedirs (← get) [] ((firstRedirs "cmd 2>&1>out").getD [])
  match res with | .ok _ => pure () | _ => failure
  modify fun _ => w
  call (.write 1 [65]) (.okNat 1)
  call (.write 2 [66]) (.okNat 1)
  call (.open "out" { access := .rdonly }) (.okFd 3)
  call (.read 3 8) (.okBytes [65])
  call (.close 3)
  call (.open "/orig" { access := .rdonly }) (.okFd 3)
  call (.read 3 8) (.okBytes [66])

/-- Names of the files open on descriptors 0 to 3 after redirecting a
process that starts with `tty` on 0 to 2 except for the `closed` ones. -/
def files (src : String) (closed : List Fd := []) (env : Env := []) : Option (List String) := do
  let open' (path : String) : Test := call (.open path rw) (.okFd 0)
  let setup : Test := do
    open' "in"; call (.close 0)
    open' "tty"; call (.dup 0) (.okFd 1); call (.dup 0) (.okFd 2)
    closed.forM fun fd => call (.close fd)
  let (_, start) ← setup.run {}
  let (.ok (), w) := runRedirs start env (← firstRedirs src) | none
  pure <| [0, 1, 2, 3].map fun fd => match w.fdEntry fd with
    | none => "-"
    | some entry => (["tty", "in", "out", "file", "2-"].find? fun path =>
        match w.syscall (.stat path), w.syscall (.fstat fd) with
        | (.ok a, _), (.ok b, _) => a == b
        | _, _ => false).getD s!"ofd {entry.ofd}"

-- Descriptor tables observed with GNU Bash 5.2.37, where `-` is closed.
#guard files "cmd <in" == some ["in", "tty", "tty", "-"]
#guard files "cmd >out <in" == some ["in", "out", "tty", "-"]
#guard files "cmd <>in" == some ["in", "tty", "tty", "-"]
#guard files "cmd >out 2>&0" == some ["tty", "out", "tty", "-"]
#guard files "cmd >out 0>&1" == some ["out", "out", "tty", "-"]
#guard files "cmd >out <&-" == some ["-", "out", "tty", "-"]
#guard files "cmd >&- >out" == some ["tty", "out", "tty", "-"]
#guard files "cmd >out" [0] == some ["-", "out", "tty", "-"]
#guard files "cmd &>out" [1] == some ["tty", "out", "out", "-"]
#guard files "cmd &>out" [2] == some ["tty", "out", "out", "-"]
#guard files "cmd &>out" [0, 1, 2] == some ["-", "out", "out", "-"]
#guard files "cmd 1>&1-" == some ["tty", "tty", "tty", "-"]
#guard files "cmd 2>&1-" == some ["tty", "-", "tty", "-"]
#guard files "cmd 5>&-" == some ["tty", "tty", "tty", "-"]
#guard files "cmd 5>&5" == some ["tty", "tty", "tty", "-"]
#guard files "cmd 5>&6" == none

-- An unquoted parameter may split into several words or none.
#guard files "cmd >$X" [] [("X", "a b")] == none
#guard files "cmd >$X" == none
#guard files "cmd >${#X}" == none
#guard files "cmd >\"$X\"" [] [("X", "out")] == some ["tty", "out", "tty", "-"]

-- Execution: word operands follow the same descriptor rules as numeric
-- ones. `>&"2"` puts descriptor 1 on descriptor 2's description, `>&file`
-- puts both 1 and 2 on one shared description, and `>&"2"-` moves 2 onto
-- 1 and closes 2. A quoted dash belongs to the file name. Setup leaves
-- `tty` on 0 to 2.
#guard files "cmd >&\"2\"" == some ["tty", "tty", "tty", "-"]
#guard files "cmd >&\"1\"" == some ["tty", "tty", "tty", "-"]
#guard files "cmd >&\"2\"-" == some ["tty", "tty", "-", "-"]
#guard files "cmd >&\"$N\"-" [] [("N", "2")] == some ["tty", "tty", "-", "-"]
#guard files "cmd >&\"2-\"" == some ["tty", "2-", "2-", "-"]
#guard files "cmd >&\"$N\"" [] [("N", "2-")] == some ["tty", "2-", "2-", "-"]
#guard files "cmd >&2\\-" == none
#guard files "cmd <&\"0-\"" == none
#guard files "cmd 1>&file" == some ["tty", "file", "file", "-"]
#guard files "cmd 2>&file" == none
#guard files "cmd >&\"-\"" == some ["tty", "-", "tty", "-"]
#guard files "cmd >&file" == some ["tty", "file", "file", "-"]
#guard files "cmd 3>&\"2\"" == some ["tty", "tty", "tty", "tty"]
#guard files "cmd 3>&\"2\"-" == some ["tty", "tty", "-", "tty"]
#guard files "cmd 3>&\"2-\"" == none
#guard files "cmd 3>&\"f\"" == none
#guard files "cmd <&\"1\"" == some ["tty", "tty", "tty", "-"]
#guard files "cmd <&\"f\"" == none

-- Execution: `>&file` shares one open file description between 1 and 2,
-- so writes through either descriptor continue at the other's offset.
#guard passes do
  let (res, w) := runRedirs {} [] ((firstRedirs "cmd >&out").getD [])
  match res with | .ok _ => pure () | _ => failure
  modify fun _ => w
  call (.write 1 [65, 66]) (.okNat 2)
  call (.write 2 [67]) (.okNat 1)
  call (.open "out" { access := .rdonly }) (.okFd 0)
  call (.read 0 8) (.okBytes [65, 66, 67])

-- Execution: a dynamic word operand fails without touching the world.
#guard passes do
  let before ← get
  let (res, w) := runRedirs before [] ((firstRedirs "cmd >&$N").getD [])
  match res with | .ok _ => failure | _ => guard (w == before)

-- Execution: `>>` appends, and a dynamic operand fails without touching
-- the world.
#guard passes do
  call (.open "/f" rw) (.okFd 0)
  call (.write 0 [65]) (.okNat 1)
  call (.close 0)
  let (res, w) := runRedirs (← get) [] ((firstRedirs "cmd >>/f").getD [])
  match res with | .ok _ => pure () | _ => failure
  modify fun _ => w
  call (.write 1 [66]) (.okNat 1)
  call (.open "/f" { access := .rdonly }) (.okFd 0)
  call (.read 0 8) (.okBytes [65, 66])
  let before ← get
  let (res2, w2) := runRedirs before [] ((firstRedirs "cmd >$(pwd)/out").getD [])
  match res2 with | .ok _ => failure | _ => guard (w2 == before)

-- Heredoc bodies are delivered on descriptor 0, expanded, and read back
-- byte for byte, including a trailing newline. The world afterwards
-- holds no pipe ends other than the installed read end.
#guard passes do
  let (res, w) := runRedirs {} [("HOME", "/work")] ((firstRedirs "cmd <<EOF\nhello $HOME\nEOF\n").getD [])
  match res with | .ok _ => pure () | _ => failure
  modify fun _ => w
  call (.read 0 32) (.okBytes "hello /work\n".toUTF8.toList)
#guard passes do
  let (res, w) := runRedirs {} [] ((firstRedirs "cmd <<'EOF'\nliteral $HOME\nEOF\n").getD [])
  match res with | .ok _ => pure () | _ => failure
  modify fun _ => w
  call (.read 0 32) (.okBytes "literal $HOME\n".toUTF8.toList)
#guard passes do
  let (res, w) := runRedirs {} [] ((firstRedirs "cmd <<-EOF\n\t\ttabbed\nEOF\n").getD [])
  match res with | .ok _ => pure () | _ => failure
  modify fun _ => w
  call (.read 0 32) (.okBytes "tabbed\n".toUTF8.toList)
#guard passes do
  let (res, w) := runRedirs {} [] ((firstRedirs "cmd <<EOF\none\ntwo\nEOF\n").getD [])
  match res with | .ok _ => pure () | _ => failure
  modify fun _ => w
  call (.read 0 32) (.okBytes "one\ntwo\n".toUTF8.toList)

-- A heredoc on an explicit descriptor installs the body there and
-- leaves descriptor 0 alone.
#guard passes do
  call (.open "/f" rw) (.okFd 0)
  let (res, w) := runRedirs (← get) [] ((firstRedirs "cmd 3<<EOF\nthree\nEOF\n").getD [])
  match res with | .ok _ => pure () | _ => failure
  modify fun _ => w
  call (.read 3 32) (.okBytes "three\n".toUTF8.toList)
  call (.write 0 [65]) (.okNat 1)

-- A body that fills the pipe is delivered whole. One more byte does not
-- fit, and the result says so.
def filled (n : Nat) : Result Unit × World :=
  deliverBody {} (List.replicate n 120) 0

#guard match filled pipeCapacity with
  | (.ok (), w) => (w.syscall (.read 0 (pipeCapacity + 1))).1 ==
      .ok (.okBytes (List.replicate pipeCapacity 120))
  | _ => false
#guard match filled (pipeCapacity + 1) with
  | (.unsupported _, _) => true
  | _ => false

-- A successful delivery installs the pipe read end on the target and
-- closes both original ends; the bytes are readable through the target.
#guard passes do
  let (res, w) := runRedirs {} [] ((firstRedirs "cmd <<EOF\nbody\nEOF\n").getD [])
  match res with | .ok _ => pure () | _ => failure
  guard (w.fdEntry 0 != none)
  modify fun _ => w
  call (.read 0 32) (.okBytes "body\n".toUTF8.toList)

-- An empty heredoc reads as EOF.
#guard passes do
  let (res, w) := runRedirs {} [] ((firstRedirs "cmd <<EOF\nEOF\n").getD [])
  match res with | .ok _ => pure () | _ => failure
  modify fun _ => w
  call (.read 0 32) (.okBytes [])

-- A dynamic heredoc body fails without touching the world, and a
-- dynamic here-string operand fails the same way.
#guard passes do
  let before ← get
  let (res, w) := runRedirs before [] ((firstRedirs "cmd <<EOF\n$(pwd)\nEOF\n").getD [])
  match res with | .ok _ => failure | _ => guard (w == before)
  let (res2, w2) := runRedirs before [] ((firstRedirs "cmd <<<$(pwd)").getD [])
  match res2 with | .ok _ => failure | _ => guard (w2 == before)

-- Here-strings expand one scalar without field splitting or filename
-- expansion. Read the descriptor to check delivery and the final EOF.
def checkHere (src : String) (env : Env) (fd : Fd) (expected : String) : Test := do
  let .parsed script _ := parseScript { extglob := true } src.toUTF8 | failure
  let [⟨_, cmd⟩] := script.body.commands | failure
  let [r] := cmd.immediateRedirections | failure
  let .hereString _ := r.op | failure
  let (.ok (), w) := runRedirs (← get) env [r] | failure
  set w
  call (.read fd 128) (.okBytes expected.toUTF8.toList)
  call (.read fd 1) (.okBytes [])

#guard passes do
  let value := "a::b  c\t*\nz\n"
  let env := [("X", value), ("IFS", ":")]
  checkHere "cmd 7<<<$X" env 7 (value ++ "\n")
  checkHere "cmd <<<pre${X}post" env 0 ("pre" ++ value ++ "post\n")
  checkHere "cmd <<<${#X}" env 0 "12\n"
  checkHere "cmd <<<${X:${#N}:1}" [("X", "hello"), ("N", "ab")] 0 "l\n"
  checkHere "cmd <<<${X:1:${#N}}" [("X", "hello"), ("N", "ab")] 0 "el\n"
  checkHere "cmd <<<$X" [("X", "")] 0 "\n"
  checkHere "cmd <<<$X" [("OTHER", "set")] 0 "\n"

#guard passes do
  let env := [("X", "a b")]
  checkHere "cmd <<<*?[!]]" env 0 "*?[!]]\n"
  checkHere "cmd <<<{,$X,,{b,c}}" env 0 "{,a b,,{b,c}}\n"
  checkHere "cmd <<<{01..-03..-02}" env 0 "{01..-03..-02}\n"
  checkHere "cmd <<<@(|\"$X\"|)" env 0 "@(|a b|)\n"

-- Only the unquoted source can introduce a tilde prefix. Neither a
-- parameter value nor the expansion of HOME itself is scanned again.
#guard passes do
  let env := [("HOME", "a:~ b"), ("X", "x:"), ("PWD", "/p"), ("OLDPWD", "/q")]
  checkHere "cmd 7<<<$X:~/dir" env 7 "x::a:~ b/dir\n"
  checkHere "cmd <<<$X~" env 0 "x:~\n"
  checkHere "cmd <<<~:~+:~-" env 0 "a:~ b:/p:/q\n"
  checkHere "cmd <<<x:\\\n~\\\n/dir" env 0 "x:a:~ b/dir\n"
  checkHere "cmd <<<x\\:~" env 0 "x:~\n"
  checkHere "cmd <<<x\":\"~" env 0 "x:~\n"
  checkHere "cmd <<<x:\"~\"" env 0 "x:~\n"
  checkHere "cmd <<<:~$X" env 0 ":~x:\n"
  checkHere "cmd <<<{~,x:~/b}" env 0 "{~,x:a:~ b/b}\n"
  checkHere "cmd <<<~+:~-" [("X", "x")] 0 "~+:~-\n"

-- Keep the operator of an extended pattern separate from the tilde.
#guard passes do
  let env := [("PWD", "/p"), ("X", "a b")]
  checkHere "cmd <<<~+(x)" env 0 "~+(x)\n"
  checkHere "cmd 7<<<:~+($X|y):~+" env 7 ":~+(a b|y):/p\n"
  checkHere "cmd <<<:~+/x" env 0 ":/p/x\n"
  checkHere "cmd <<<:~+\\\n($X)" env 0 ":~+(a b)\n"
  checkHere "cmd <<<a?\\\n\\\n(x)" env 0 "a?(x)\n"
  checkHere "cmd <<<{x,:~+}" env 0 "{x,:~+}\n"
  checkHere "cmd <<<{x,:~+,z}" env 0 "{x,:~+,z}\n"
  checkHere "cmd <<<${X/a/+\\\n(}" [("X", "a")] 0 "+(\n"

-- A colon can introduce a tilde prefix ending at the enclosing
-- parameter delimiter. An arm separator stays inside the word.
#guard passes do
  let env := [("PWD", "/p")]
  checkHere "cmd <<<${U-+(a:~+}" env 0 "+(a:/p\n"
  checkHere "cmd <<<${U-+(a|b:~+}" env 0 "+(a|b:/p\n"
  checkHere "cmd <<<${U-+(a:~+|b}" env 0 "+(a:~+|b\n"

-- With extglob on, a replacement pattern containing an unmatched
-- opener needs a pattern matcher. Treating it as a literal yields b.
#guard [false, true].all fun extglob => Id.run do
  let src := "cmd <<<${X/+\\\n(u/b}"
  let .parsed script _ := parseScript { extglob } src.toUTF8 | return false
  let [cmd] := script.body.commands | return false
  let [r] := cmd.value.immediateRedirections | return false
  let .hereString w := r.op | return false
  let bytes := hereStringBytes [("X", "+(u")] w
  return bytes == (if extglob then none else some "b\n".toUTF8.toList)

-- Inspect the inner redirect without evaluating command substitution.
def innerHereString (src : String) (extglob : Bool) (expected : String) : Bool := Id.run do
  let .parsed s _ := parseScript { extglob } src.toUTF8 | return false
  let [⟨_, .simple ⟨.assignment a, []⟩⟩] := s.body.commands | return false
  let .scalar ⟨_, [.command .backquote sub]⟩ := a.value.value | return false
  let [cmd] := sub.commands | return false
  let [r] := cmd.value.immediateRedirections | return false
  let .hereString w := r.op | return false
  return hereStringBytes [("HOME", "/h"), ("PWD", "/p")] w == some expected.toUTF8.toList

#guard innerHereString "res=`cmd <<<x:~\\\\\n/dir`" false "x:/h/dir\n"
#guard innerHereString "res=`cmd <<<x:~+\\\\\n(x)`" true "x:~+(x)\n"

-- Check the parsed operand independently of default branch selection.
-- The ordinary parameter expander decides which operand to evaluate.
def defaultParts (src : String) (posix : Bool) : Option (List WordPart) := do
  let .parsed script _ := parseScript { posix, extglob := true } src.toUTF8 | none
  let [⟨_, cmd⟩] := script.body.commands | none
  let [r] := cmd.immediateRedirections | none
  let .hereString w := r.op | none
  let ps := match w.parts with | [.doubleQuoted q] => q | ps => ps
  let [.parameter (.braced _ _ (.defaulting _ _ operand))] := ps | none
  return operand

#guard Id.run do
  let src := "cmd <<<${U-a:~}"
  let some [.literal a, .tilde stem] := defaultParts src false | return false
  let some [.literal b] := defaultParts src true | return false
  let some [.literal c] := defaultParts "cmd <<<\"${U-~}\"" false | return false
  let some [.extglob ..] := defaultParts "cmd <<<${U-@(a|b)}" false | return false
  return a == "a:".toUTF8 && stem.isEmpty && b == "a:~".toUTF8 && c == "~".toUTF8

-- A failed pattern scan at the nesting limit is still a parser error.
#guard Id.run do
  let ctx : ParseCtx := { extglob := true, maxDepth := 2 }
  let .failed d := parseScript ctx "cmd <<<${U-@(a|b)}".toUTF8 | return false
  return d.kind == .unsupported && d.message == "nesting limit"

-- The first unquoted closing brace ends the operand, even if a
-- closing bracket follows it. An escaped brace stays in the operand.
#guard passes do
  let env := [("X", "a b"), ("HOME", "/h")]
  checkHere "cmd <<<${X-[}]:~" env 0 "a b]:/h\n"
  checkHere "cmd <<<${X-[\\}]}" env 0 "a b\n"
  checkHere "cmd <<<${X-[${U-q}]}" env 0 "a b\n"
  checkHere "cmd <<<\"${U-~/${X-[}]}}\"" env 0 "~/a b]}\n"
  checkHere "cmd <<<\"${X-@([}])tail}\"" env 0 "a b])tail}\n"
  checkHere "cmd <<<\"${X-@(a|${U-q})}\"" env 0 "a b\n"
  checkHere "cmd <<<\"${U-~/[a]*?@(a|b)}\"" env 0 "~/[a]*?@(a|b)\n"
  checkHere "cmd <<<${U-a:~}" env 0 "a:/h\n"
  checkHere "cmd <<<${X-~unknown}" env 0 "a b\n"
  checkHere "cmd <<<${U-'q'}" env 0 "q\n"

-- A rejected quoted operand cannot be made safe by resolving a tilde.
-- A command substitution outside a skipped operand is still dynamic.
#guard passes do
  let env := [("X", "a b"), ("HOME", "/h")]
  for src in ["cmd <<<\"${U-'q'}\"", "cmd <<<\"${U-~/'$X'}\"", "cmd <<<${X-[}]$(printf q)}",
      "cmd <<<\"${U-~/${X-@(})$(printf q)}}\"", "cmd <<<\"${U-~/${X-['}']}}\""] do
    let .parsed script _ := parseScript { extglob := true } src.toUTF8 | failure
    let [⟨_, cmd⟩] := script.body.commands | failure
    let [r] := cmd.immediateRedirections | failure
    let before ← get
    let (.unsupported _, after) := runRedir before env r | failure
    guard (before == after)

-- The shell can consult a user database if HOME is unset.
#guard passes do
  let some [r] := firstRedirs "cmd <<<$X:~" | failure
  let before ← get
  let (.unsupported _, after) := runRedir before [("X", "x:")] r | failure
  guard (before == after)

-- Unsupported inner expansions must not turn into literal spelling.
#guard passes do
  let some [r] := firstRedirs "cmd <<<{left,$(pwd)}" | failure
  let before ← get
  let (.unsupported _, after) := runRedir before [] r | failure
  guard (before == after)

-- Here-strings deliver the expanded operand plus one newline, quoted
-- parameters included, and a heredoc can follow a file redirection in
-- source order without disturbing the file descriptor.
#guard passes do
  let (res, w) := runRedirs {} [("X", "a b")] ((firstRedirs "cmd <<<\"$X\"").getD [])
  match res with | .ok _ => pure () | _ => failure
  modify fun _ => w
  call (.read 0 32) (.okBytes "a b\n".toUTF8.toList)
#guard passes do
  let (res, w) := runRedirs {} [] ((firstRedirs "cmd >out <<EOF\nbody\nEOF\n").getD [])
  match res with | .ok _ => pure () | _ => failure
  modify fun _ => w
  call (.read 0 32) (.okBytes "body\n".toUTF8.toList)
  call (.write 1 [65]) (.okNat 1)
  call (.open "out" { access := .rdonly }) (.okFd 2)
  call (.read 2 8) (.okBytes [65])
#guard passes do
  let (res, w) := runRedirs {} [] ((firstRedirs "cmd <<<hello").getD [])
  match res with | .ok _ => pure () | _ => failure
  modify fun _ => w
  call (.read 0 32) (.okBytes "hello\n".toUTF8.toList)

-- Pipeline wiring. Descriptors `0` and `1` hold a file wherever the plan must
-- install a pipe end, so data reaches the pipe only if the plan replaces them.
def wires (readFd writeFd : Fd) (closed : List Fd) : Test := do
  let (res, w) := runSteps (← get) (planStageWire readFd writeFd)
  guard (res == .ok ())
  set w
  guard (closed.all fun fd => w.fdEntry fd == none)
  call (.write 1 [72, 105]) (.okNat 2)
  call (.read 0 2) (.okBytes [72, 105])

-- Both ends above `1`.
#guard passes do
  call (.open "/f" rw) (.okFd 0)
  call (.dup 0) (.okFd 1)
  expect (.pipe false false) (.ok (2, 3))
  wires 2 3 [2, 3]

-- The read end on `1` is moved away before the write end is installed there.
#guard passes do
  call (.open "/f" rw) (.okFd 0)
  expect (.pipe false false) (.ok (1, 2))
  wires 1 2 [2]

-- The read end already is `0`.
#guard passes do
  expect (.pipe false false) (.ok (0, 1))
  call (.dup 1) (.okFd 2)
  call (.open "/f" rw) (.okFd 3)
  call (.dup2 3 1) (.okFd 1)
  wires 0 2 [2]

-- The write end already is `1`.
#guard passes do
  expect (.pipe false false) (.ok (0, 1))
  call (.dup 0) (.okFd 2)
  call (.open "/f" rw) (.okFd 3)
  call (.dup2 3 0) (.okFd 0)
  wires 2 1 [2]

-- The second allocation must preserve both the queued input and
-- the unrelated file, even when the first read end occupies stdout.
#guard passes do
  call (.open "/f" rw) (.okFd 0)
  call (.write 0 [75]) (.okNat 1)
  call (.dup2 0 2) (.okFd 2)
  call (.dup2 0 5) (.okFd 5)
  expect (.pipe true true) (.ok (1, 3))
  call (.write 3 [65, 0, 255]) (.okNat 3)
  expect (.pipe true false) (.ok (4, 6))
  let (.ok (), w) := runSteps (← get) (planStageWire 1 6) | failure
  set w
  guard (w.fdEntry 6 == none)
  call (.fgetfd 0) (.okBool false)
  call (.fgetfd 1) (.okBool false)
  call (.fgetfl 0) (.okStatusFlags .rdonly false true false)
  call (.fgetfl 1) (.okStatusFlags .wronly false false false)
  call (.pread 5 1 0) (.okBytes [75])
  call (.close 3)
  call (.read 0 4) (.okBytes [65, 0, 255])
  call (.read 0 1) (.okBytes [])
  call (.write 1 [66]) (.okNat 1)
  call (.close 1)
  call (.read 4 1) (.okBytes [66])
  call (.read 4 1) (.okBytes [])

-- A self install keeps CLOEXEC. Replacing the first writer on 1
-- leaves the first pipe with no writer and no buffered data.
#guard passes do
  expect (.pipe true false) (.ok (0, 1))
  expect (.pipe true false) (.ok (2, 3))
  let (.ok (), w) := runSteps (← get) (planStageWire 0 3) | failure
  set w
  call (.fgetfd 0) (.okBool true)
  call (.fgetfd 1) (.okBool false)
  call (.read 0 1) (.okBytes [])
  call (.write 1 [42]) (.okNat 1)
  call (.read 2 1) (.okBytes [42])

-- Distinct sources alone do not suffice. Move the writer to 0 first.
-- The plan succeeds but overwrites it, then moves the reader onto 1.
#guard passes do
  call (.open "/f" rw) (.okFd 0)
  call (.dup 0) (.okFd 1)
  expect (.pipe false false) (.ok (2, 3))
  call (.dup2 3 0) (.okFd 0)
  call (.close 3)
  let (.ok (), w) := runSteps (← get) (planStageWire 2 0) | failure
  set w
  guard (w.fdEntry 0 == none)
  expect (.syscall (.write 1 [42])) (.error .EBADF)
  call (.read 1 1) (.okBytes [])

-- Both ends in place, including the write end with CLOEXEC set.
#guard passes do
  expect (.pipe true false) (.ok (0, 1))
  let before ← get
  guard (runSteps before (planStageWire 0 1) == (.ok (), before))

-- A client need not prove freshness, ordering or flag clearing.
example {w a b : World} {r u v f : Fd} {c₁ n₁ c₂ n₂ : Bool} {e₁ e₂ : List Event}
    (h₁ : OS.step w (.pipe c₁ n₁) (.ok (r, u)) e₁ a)
    (h₂ : OS.step a (.pipe c₂ n₂) (.ok (v, f)) e₂ b) :
    ∃ after, runSteps b (planStageWire r f) = (.ok (), after) ∧
      after.fdEntry 1 = some ⟨w.fs.nextOfd + 3, false⟩ ∧ after.fdEntry f = none := by
  obtain ⟨ru, uv, vf, after, wired, _⟩ := wire_two_pipes h₁ h₂
  have high : 1 < f := Nat.lt_of_le_of_lt (Nat.zero_lt_of_lt (Nat.lt_trans ru uv)) vf
  refine ⟨after, wired.run, ?_, ?_⟩
  · rw [wired.stdout, ite_eq_right (Nat.ne_of_gt high)]
  · simp [wired.higher f high]

-- Only the child moves the first read end away from 1. Exiting must
-- leave both the parent and an older suspended sibling intact.
#guard passes do
  modify fun w => { w with
    environ := [("PATH", "/bin:/stage"), ("MODE", "parent")]
    argv := ["shell", "arg"]
    image := some ⟨17, [1, 0, 2]⟩
    defaultPath := "/fallback" }
  call (.open "/saved" rw) (.okFd 0)
  call (.dup2 0 9) (.okFd 9)
  let w ← get
  let some p := w.fs.procs.get w.pid | failure
  let other : ProcessImage := { environ := [("MODE", "sibling")], argv := ["other"] }
  set { w with fs := w.fs.setProc 8 p, inactive := w.inactive.set 8 other }
  expect (.pipe true false) (.ok (1, 2))
  expect (.pipe false true) (.ok (3, 4))
  call (.write 2 [65, 0, 255]) (.okNat 3)
  let parent ← get
  let (.ok 9, forked) := forkStage parent | failure
  expect .fork (.ok 9)
  guard ((← get) == forked)
  expect (.switchTo 9) (.ok ())
  let child ← get
  guard (child.toProcessImage == parent.toProcessImage && child.pid == 9)
  guard (child.inactive.get 1 == some parent.toProcessImage && child.inactive.get 9 == none)
  let (.ok (), wired) := runSteps child (planStageWire 1 4) | failure
  guard (wired.pid == 9 && wired.toProcessImage == parent.toProcessImage)
  guard (wired.fs.procs.erase 9 == parent.fs.procs && wired.inactive == child.inactive)
  guard (wired.fdEntry 0 == (parent.fdEntry 1).map fun e => { e with cloexec := false })
  guard (wired.fdEntry 1 == parent.fdEntry 4 && wired.fdEntry 4 == none)
  guard (wired.fdEntry 9 == parent.fdEntry 9 && wired.pipes == parent.pipes)
  set wired
  expect (.exitTo 1 37) (.ok ())
  let back ← get
  guard (back.pid == 1 && back.toProcessImage == parent.toProcessImage)
  guard (back.defaultPath == parent.defaultPath && back.inactive == parent.inactive)
  guard (back.fs.procs == parent.fs.procs && back.fs.openFiles == parent.fs.openFiles)
  guard (back.fs.inodes == parent.fs.inodes && back.pipes == parent.pipes)
  expect (.switchTo 9) (.error .EINVAL)
  call (.fgetfd 1) (.okBool true)
  call (.read 1 4) (.okBytes [65, 0, 255])
  call (.write 4 [66]) (.okNat 1)
  call (.read 3 2) (.okBytes [66])
  expect (.switchTo 8) (.ok ())
  guard ((← get).toProcessImage == other)
  guard ((← get).fdEntry 1 == none)

-- The allocator inspects process keys only. Exiting does not restore
-- a stale image at the new PID or the active parent's PID.
#guard passes do
  let stale : ProcessImage := { argv := ["stale"] }
  modify fun w => { w with inactive := [(1, stale), (2, stale), (7, stale)] }
  expect (.pipe true true) (.ok (0, 1))
  let original ← get
  expect .fork (.ok 2)
  expect (.switchTo 2) (.ok ())
  let child ← get
  guard (child.toProcessImage == original.toProcessImage)
  guard (runSteps child (planStageWire 0 1) == (.ok (), child))
  expect (.exitTo 1 255) (.ok ())
  guard ((← get).inactive == [(7, stale)])
  guard ((← get).toProcessImage == original.toProcessImage)

-- A failed copy stops the plan after the earlier close. The child's
-- closed descriptor must still be present when the parent resumes.
#guard passes do
  expect (.pipe false false) (.ok (0, 1))
  let original ← get
  expect .fork (.ok 2)
  expect (.switchTo 2) (.ok ())
  let (.error .EBADF, stopped) := runSteps (← get) [.close 0, .dup2 0 1, .close 1] | failure
  guard (stopped.fdEntry 0 == none && stopped.fdEntry 1 == original.fdEntry 1)
  set stopped
  expect (.exitTo 1 1) (.ok ())
  guard ((← get).fs.procs == original.fs.procs)
  call (.write 1 [99]) (.okNat 1)
  call (.read 0 1) (.okBytes [99])

-- Four gaps with holes in the parent's descriptor table. Stage 2
-- reads from gap 1 and writes to gap 2.
#guard passes do
  call (.open "/kept" rw) (.okFd 0)
  call (.dup2 0 3) (.okFd 3)
  call (.dup2 0 8) (.okFd 8)
  let (.ok gaps, parent) := wirePipes 4 (← get) | failure
  guard (gaps == [⟨1, 2⟩, ⟨4, 5⟩, ⟨6, 7⟩, ⟨9, 10⟩])
  set parent
  expect .fork (.ok 2)
  expect (.switchTo 2) (.ok ())
  let (.ok (), wired) := wireStage gaps 2 (← get) | failure
  guard (wired.fdEntry 0 == parent.fdEntry 4 && wired.fdEntry 1 == parent.fdEntry 7)
  guard (wired.fdEntry 4 == none && wired.fdEntry 7 == none)
  guard (wired.fdEntry 3 == parent.fdEntry 3 && wired.fdEntry 8 == parent.fdEntry 8)
  set wired
  expect (.exitTo 1 19) (.ok ())
  guard ((← get).fs.procs == parent.fs.procs && (← get).pipes == parent.pipes)

-- Allocating a nonempty chain requires a live caller.
#guard
  let w : World := { pid := 17 }
  wirePipes 0 w == (.ok [], w) && wirePipes 3 w == (.error .EBADF, w)

-- A final stage can take its input from 1. Moving that end to 0
-- closes 1 in the child. The same parent can also start a first stage.
#guard passes do
  call (.open "/input" rw) (.okFd 0)
  let (.ok gaps, parent) := wirePipes 1 (← get) | failure
  guard (gaps == [⟨1, 2⟩])
  set parent
  expect .fork (.ok 2)
  expect (.switchTo 2) (.ok ())
  let child ← get
  guard (wireStage [] 0 child == (.ok (), child))
  let (.ok (), first) := wireStage gaps 0 child | failure
  guard (first.fdEntry 1 == parent.fdEntry 2 && first.fdEntry 2 == none)
  let (.ok (), last) := wireStage gaps 1 child | failure
  guard (last.fdEntry 0 == parent.fdEntry 1 && last.fdEntry 1 == none)
  set last
  expect (.exitTo 1 0) (.ok ())
  guard ((← get).fs.procs == parent.fs.procs)

-- Two alternative wirings of a fresh child. Each gap connects the
-- left stage's stdout and the right stage's stdin to the same pipe.
example {w : World} {p : ProcState} (hp : w.fs.procs.get w.pid = some p) (count : Nat) :
    ∃ gaps parent c, wirePipes count w = (.ok gaps, parent) ∧ StageFork parent c ∧
      ∀ i, i < count → ∃ left right pipe,
        wireStage gaps i c = (.ok (), left) ∧ wireStage gaps (i + 1) c = (.ok (), right) ∧
        left.pipes.get (w.fs.nextIno + i) = some pipe ∧
        right.pipes.get (w.fs.nextIno + i) = some pipe ∧
        left.fdEntry 1 = some ⟨pipe.writer, false⟩ ∧
        right.fdEntry 0 = some ⟨pipe.reader, false⟩ := by
  obtain ⟨gaps, parent, c, pipes, start, stage⟩ := wirePipes_fork_stage hp count
  refine ⟨gaps, parent, c, pipes, start, ?_⟩
  intro i hi
  obtain ⟨left, l, _, outL, _⟩ := stage i (Nat.le_of_lt hi)
  obtain ⟨right, r, inR, _, _⟩ := stage (i + 1) hi
  have queue := (wirePipes_queues pipes).2 i hi
  have same {v : World} {j : Nat} (run : wireStage gaps j c = (.ok (), v)) :
      v.pipes = parent.pipes := by
    have frame := wireStage_frame gaps j c
    rw [run] at frame
    exact frame.pipes.trans start.pipes
  rw [← same l] at queue
  exact ⟨left, right, _, l, r, queue, by rw [same r, ← same l]; exact queue,
    outL hi, by simpa using inR (by omega)⟩

-- Closing an already-closed descriptor succeeds and leaves the world
-- unchanged, and closing an open descriptor leaves every other
-- descriptor and the file contents untouched.
#guard passes do
  call (.open "/f" rw) (.okFd 0)
  call (.close 0)
  let before ← get
  let (res, w) := runSteps before [.close 0]
  match res with | .ok _ => pure () | _ => failure
  guard (w == before)
  call (.open "/g" rw) (.okFd 0)
  call (.dup 0) (.okFd 1)
  let (res2, w2) := runSteps (← get) [.close 0]
  match res2 with | .ok _ => pure () | _ => failure
  modify fun _ => w2
  guard ((← get).fdEntry 0 == none)
  guard ((← get).fdEntry 1 != none)

-- An `open` step on a target that is already the returned descriptor
-- leaves it open; on a different target it installs the file there
-- and closes the temporary descriptor.
#guard passes do
  let (res, w) := runSteps {} [.open "self" rw [0]]
  match res with | .ok _ => pure () | _ => failure
  guard (w.fdEntry 0 != none)
#guard passes do
  let (res, w) := runSteps {} [.open "other" rw [3]]
  match res with | .ok _ => pure () | _ => failure
  modify fun _ => w
  guard ((← get).fdEntry 0 == none)
  guard (w.fdEntry 3 != none)
  call (.write 3 [65]) (.okNat 1)
  call (.open "other" { access := .rdonly }) (.okFd 0)
  call (.read 0 8) (.okBytes [65])

-- Execution: `&>out` installs the opened file on both 1 and 2, closes
-- the temporary descriptor, and the two descriptors share one offset.
#guard passes do
  let (res, w) := runSteps {} [.open "both" rw [1, 2]]
  match res with | .ok _ => pure () | _ => failure
  guard (w.fdEntry 3 == none)
  guard ((← get).fdEntry 3 == none)
  modify fun _ => w
  call (.write 1 [65, 66]) (.okNat 2)
  call (.write 2 [67]) (.okNat 1)
  call (.open "both" { access := .rdonly }) (.okFd 0)
  call (.read 0 8) (.okBytes [65, 66, 67])
#guard passes do
  let (res, w) := runSteps {} [.open "self1" rw [1, 2]]
  match res with | .ok _ => pure () | _ => failure
  guard (w.fdEntry 1 != none)
  guard (w.fdEntry 2 != none)
  modify fun _ => w
  call (.write 2 [68]) (.okNat 1)
  call (.open "self1" { access := .rdonly }) (.okFd 0)
  call (.read 0 8) (.okBytes [68])

-- Duplication plans, run from the parsed redirection. Descriptor 0 is a file and
-- 5 is closed.
def dups (src : String) (expected : Result Unit) : Test := do
  call (.open "/f" rw) (.okFd 0)
  let before ← get
  let (res, w) := runRedirs before [] ((firstRedirs src).getD [])
  guard (res == expected)
  set w

-- A copy leaves the source open. Both descriptors share one offset.
#guard passes do
  dups "cmd 2>&0" (.ok ())
  call (.write 2 [65]) (.okNat 1)
  call (.write 0 [66]) (.okNat 1)
  call (.open "/f" { access := .rdonly }) (.okFd 1)
  call (.read 1 8) (.okBytes [65, 66])
-- A move closes it, so 0 is free again.
#guard passes do
  dups "cmd 2>&0-" (.ok ())
  call (.write 2 [65]) (.okNat 1)
  call (.open "/f" { access := .rdonly }) (.okFd 0)
  call (.read 0 8) (.okBytes [65])
-- Onto itself, nothing changes, even for a closed descriptor.
#guard ["cmd 0>&0", "cmd 0>&0-", "cmd 5>&5", "cmd 5>&5-"].all fun src => passes do
  dups src (.ok ())
  call (.write 0 [65]) (.okNat 1)
  guard ((← get).fdEntry 5 == none)
-- From a closed descriptor to another one.
#guard ["cmd 1>&5", "cmd 1>&5-"].all fun src => passes do
  dups src (.error .EBADF)
  guard ((← get).fdEntry 1 == none)

-- Forking a pipeline stage shares the parent's descriptor table and
-- open-file table.
#guard passes do
  call (.open "/f" rw) (.okFd 0)
  expect .fork (.ok 2)
  expect (.switchTo 2) (.ok ())
  call (.write 0 [90]) (.okNat 1)
  expect (.exitTo 1 0) (.ok ())
  call (.pread 0 1 0) (.okBytes [90])

-- Multi-stage pipeline wiring: one pipe per gap, allocated in order.
#guard wirePipes 0 {} = (.ok [], {})
#guard match wirePipes 2 {} with
  | (.ok [g0, g1], _) => g0.readFd < g0.writeFd && g0.writeFd < g1.readFd && g1.readFd < g1.writeFd
  | _ => false
#guard closeEnds [] {} = (.ok (), {})
#guard PipelineEnds.readFrom [{ readFd := 3, writeFd := 4 }] 0 = none
#guard PipelineEnds.readFrom [{ readFd := 3, writeFd := 4 }] 1 = some 3
#guard PipelineEnds.writeTo [{ readFd := 3, writeFd := 4 }] 0 = some 4
#guard PipelineEnds.writeTo [{ readFd := 3, writeFd := 4 }] 1 = none

-- Brace expansion: `{a,b,...}` and `{x..y[..step]}` through the
-- word-list layer. Multi-word results reject in `staticWord?`;
-- `staticWords?` keeps the full list. Values probed against GNU
-- Bash 5.3.0 and match Bash 5.2.
def litW (s : String) : WordPart := .literal s.toUTF8
def altW (arms : List (List WordPart)) : WordPart :=
  match arms with
  | a :: b :: rest => .alternatives a b rest
  | _ => .literal "{invalid}".toUTF8
def seqW (start stop : String) (step : Option String) : WordPart :=
  .sequence start.toUTF8 stop.toUTF8 (step.map String.toUTF8)
def wordsOf (ps : List WordPart) : Option (List String) :=
  (staticWords? [] ⟨⟨0, 0⟩, ps⟩).map fun ws => ws.map fun w =>
    (String.fromUTF8? w.toByteArray).getD "<invalid>"

#guard wordsOf [altW [[litW "a"], [litW "b"], [litW "c"]]] == some ["a", "b", "c"]
#guard wordsOf [altW [[], [litW "b"]]] == some ["", "b"]
#guard wordsOf [altW [[litW "a"], []]] == some ["a", ""]
#guard wordsOf [altW [[], []]] == some ["", ""]
#guard wordsOf [altW [[litW "a"], [litW "a"]]] == some ["a", "a"]
#guard wordsOf [litW "pre", altW [[litW "a"], [litW "b"]], litW "post"] ==
  some ["preapost", "prebpost"]
#guard wordsOf [altW [[litW "a"], [litW "b"]], altW [[litW "1"], [litW "2"]]] ==
  some ["a1", "a2", "b1", "b2"]
#guard wordsOf [litW "x", altW [[], [litW "b"]], litW "y"] == some ["xy", "xby"]
#guard wordsOf [altW [[litW "a"], [altW [[litW "b"], [litW "c"]]]], litW "d"] ==
  some ["ad", "bd", "cd"]
#guard wordsOf [altW [[litW "a"], [seqW "1" "2" none]]] == some ["a", "1", "2"]
#guard wordsOf [seqW "1" "3" none] == some ["1", "2", "3"]
#guard wordsOf [seqW "3" "1" none] == some ["3", "2", "1"]
#guard wordsOf [seqW "1" "5" (some "2")] == some ["1", "3", "5"]
#guard wordsOf [seqW "5" "1" (some "2")] == some ["5", "3", "1"]
#guard wordsOf [seqW "1" "3" (some "-1")] == some ["1", "2", "3"]
#guard wordsOf [seqW "3" "1" (some "-1")] == some ["3", "2", "1"]
#guard wordsOf [seqW "1" "3" (some "0")] == some ["1", "2", "3"]
#guard wordsOf [seqW "01" "5" none] == some ["01", "02", "03", "04", "05"]
#guard wordsOf [seqW "1" "03" none] == some ["01", "02", "03"]
#guard wordsOf [seqW "-01" "1" none] == some ["-01", "000", "001"]
#guard wordsOf [seqW "-09" "-07" none] == some ["-09", "-08", "-07"]
#guard wordsOf [seqW "007" "009" none] == some ["007", "008", "009"]
#guard wordsOf [seqW "-2" "2" none] == some ["-2", "-1", "0", "1", "2"]
#guard wordsOf [seqW "+1" "+3" none] == some ["1", "2", "3"]
#guard wordsOf [seqW "1" "3" (some "+2")] == some ["1", "3"]
#guard wordsOf [seqW "1" "3" (some "00")] == some ["1", "2", "3"]
#guard wordsOf [seqW "1" "3" (some "01")] == some ["1", "2", "3"]
#guard wordsOf [seqW "10" "8" (some "2")] == some ["10", "8"]
#guard wordsOf [seqW "8" "10" (some "-2")] == some ["8", "10"]
#guard wordsOf [seqW "a" "e" (some "2")] == some ["a", "c", "e"]
#guard wordsOf [seqW "e" "a" (some "2")] == some ["e", "c", "a"]
#guard wordsOf [seqW "z" "v" none] == some ["z", "y", "x", "w", "v"]
#guard wordsOf [seqW "x" "z" (some "0")] == some ["x", "y", "z"]
#guard wordsOf [seqW "a" "a" none] == some ["a"]
#guard wordsOf [seqW "1" "1" (some "5")] == some ["1"]
#guard wordsOf [seqW "1" "3" (some "5")] == some ["1"]
#guard wordsOf [seqW "3" "1" (some "5")] == some ["3"]
#guard wordsOf [seqW "a" "z" (some "100")] == some ["a"]
#guard wordsOf [litW "pre", seqW "1" "2" none, litW "post"] == some ["pre1post", "pre2post"]
#guard wordsOf [seqW "1" "3" none, altW [[litW "x"], [litW "y"]]] ==
  some ["1x", "1y", "2x", "2y", "3x", "3y"]
#guard wordsOf [seqW "9223372036854775808" "9223372036854775808" none] == none
#guard wordsOf [seqW "1" "3" (some "9223372036854775808")] == none
#guard wordsOf [seqW "1" "9223372036854775807" none] == none
#guard wordsOf [seqW "0x1" "0x3" none] == none
#guard wordsOf [seqW "1" "x" none] == none
#guard wordsOf [seqW "aa" "ab" none] == none
#guard wordsOf [seqW "1" "3" (some "x")] == none
#guard wordsOf [altW [[.star], [litW "b"]]] == none
#guard staticWord? [] ⟨⟨0, 0⟩, [altW [[litW "a"], [litW "b"]]]⟩ == none
#guard staticWord? [] ⟨⟨0, 0⟩, [seqW "1" "3" none]⟩ == none
#guard staticWord? [] ⟨⟨0, 0⟩, [seqW "1" "1" none]⟩ == some "1".toUTF8.toList
#guard staticWord? [] ⟨⟨0, 0⟩, [altW [[litW "a"], [litW "a"]]]⟩ == none
#guard staticWord? [] ⟨⟨0, 0⟩, [litW "x", altW [[litW "a"], [litW "a"]]]⟩ == none
#guard staticWord? [] ⟨⟨0, 0⟩, [seqW "a" "a" none]⟩ == some "a".toUTF8.toList
#guard staticWord? [] ⟨⟨0, 0⟩, [altW [[litW "a"], []]]⟩ == none
#guard staticWord? [] ⟨⟨0, 0⟩, [altW [[], []]]⟩ == none
#guard staticWord? [] ⟨⟨0, 0⟩, [altW [[], [litW "b"]]]⟩ == none
#guard staticWord? [("x", "5")] ⟨⟨0, 0⟩,
    [altW [[.parameter (.bare (.variable "x".toUTF8 none))], [litW "b"]]]⟩ == none
#guard staticWords? [] ⟨⟨0, 0⟩, [altW [[], []]]⟩ == some [[], []]
#guard staticWords? [] ⟨⟨0, 0⟩, [seqW "1" "2" none]⟩ ==
  some ["1".toUTF8.toList, "2".toUTF8.toList]
#guard staticWords? [] ⟨⟨0, 0⟩, [.literal "plain".toUTF8]⟩ ==
  some ["plain".toUTF8.toList]

end RedirectionTests
