import BashLean

/-! Executable examples of the syntax interface, independent of the parser. -/

open BashLean.Syntax

namespace SyntaxTests

def literal (pos : Nat) (text : String) : Word :=
  ⟨⟨pos, text.toUTF8.size⟩, [.literal text.toUTF8]⟩

def simple (pos len : Nat) (rest : List SimplePart := []) : Located Command :=
  ⟨⟨pos, len⟩, .simple ⟨.word (literal pos ":"), rest⟩⟩

def single (node : Located Command) : CommandList :=
  ⟨[], some ⟨.commands [] node [], []⟩⟩

def writeFile : Redirection :=
  ⟨⟨4, 2⟩, .implicitFd, .file .write (literal 5 "f")⟩

def dupStderr : Redirection :=
  ⟨⟨7, 4⟩, .number 2, .dup .output (.copy 1)⟩

def redirected := simple 2 9 [.redirection writeFile, .redirection dupStderr]

example : redirected.value.immediateRedirections = [writeFile, dupStderr] := rfl

-- : 2>&1 x >f
def reversed := simple 0 11 [
  .redirection { dupStderr with span := ⟨2, 4⟩ },
  .word (literal 7 "x"),
  .redirection ⟨⟨9, 2⟩, .implicitFd, .file .write (literal 10 "f")⟩]

#guard redirected.value.immediateRedirections.map (·.source) == [.implicitFd, .number 2]
#guard reversed.value.immediateRedirections.map (·.source) == [.number 2, .implicitFd]

def pipelineScript : Script :=
  let pipe : Pipeline := .commands [] redirected [(.stdoutAndStderr, simple 15 1)]
  let chain : AndOr := ⟨pipe, [(.andThen, .commands [] (simple 20 1) [])]⟩
  ⟨"  : >f 2>&1 |& : && : # keep\n".toUTF8, ⟨[(chain, .newline)], none⟩⟩

#guard (pipelineScript.body.commands.map (·.span.start)) == [2, 15, 20]
#guard (pipelineScript.fragments?.map fun fs => fs.map Fragment.bytes) ==
  some (["  ", ": >f 2>&1", " |& ", ":", " && ", ":", " # keep\n"].map String.toUTF8)

def docA : HereDoc :=
  ⟨false, ⟨⟨4, 3⟩, [.singleQuoted "A".toUTF8]⟩, "A".toUTF8, ⟨13, 3⟩,
    .literal "$x\n".toUTF8, some ⟨16, 2⟩⟩

def docB : HereDoc :=
  ⟨true, literal 11 "B", "B".toUTF8, ⟨18, 4⟩,
    .expandable [.parameter (.bare (.variable "x".toUTF8 none)), .literal "\n".toUTF8],
    some ⟨22, 3⟩⟩

def withDocs := simple 0 12 [
  .redirection ⟨⟨2, 5⟩, .implicitFd, .hereDoc docA⟩,
  .redirection ⟨⟨8, 4⟩, .implicitFd, .hereDoc docB⟩]

def docScript : Script :=
  ⟨": <<'A' <<-B\n$x\nA\n\t$x\n\tB\n".toUTF8,
    ⟨[(⟨.commands [] withDocs [], []⟩, .newline)], none⟩⟩

example : hereDocs withDocs.value.immediateRedirections = [docA, docB] := rfl
#guard (hereDocs withDocs.value.immediateRedirections).map (·.expands) == [false, true]
#guard docB.bodySpan.read? docScript.source == some "\t$x\n".toUTF8
#guard (docScript.fragments?.map fun fs => render fs) == some docScript.source

-- The nested command remains inside the lazy operand of the quoted expansion.
def nested : Word := ⟨⟨2, 14⟩, [.doubleQuoted [
  .parameter (.braced false (.variable "x".toUTF8 none)
    (.defaulting .useDefault true [.command .dollarParen (single (simple 11 1))]))]]⟩

def quotes : Script :=
  ⟨": \"${x:-$( : )}\" ''".toUTF8, single (simple 0 19 [
    .word nested, .word ⟨⟨17, 2⟩, [.singleQuoted ByteArray.empty]⟩])⟩

#guard quotes.body.commands.length == 1
#guard nested.span.read? quotes.source == some "\"${x:-$( : )}\"".toUTF8

-- f() { [[ x =~ y ]]; } >f
def condition : Located Command :=
  ⟨⟨6, 12⟩, .compound (.conditional (.binary .regex (literal 9 "x") (literal 14 "y"))) []⟩

def group : Compound :=
  .braceGroup ⟨[(⟨.commands [] condition [], []⟩, .semicolon)], none⟩

def output : Redirection := ⟨⟨22, 2⟩, .implicitFd, .file .write (literal 23 "f")⟩

example : (Command.function .nameParens "f".toUTF8 ⟨⟨4, 17⟩, group⟩ [output]).immediateRedirections
    = [] := rfl
example : (Command.compound group [output]).immediateRedirections = [output] := rfl

-- a=([3]+=x '')
def arrayBinding : Located (Assignment Word) := ⟨⟨0, 13⟩, "a".toUTF8, none, .set,
  .array [.keyed (literal 4 "3") .append (literal 8 "x"),
    .plain ⟨⟨10, 2⟩, [.singleQuoted ByteArray.empty]⟩]⟩

example : (Command.simple ⟨.assignment arrayBinding, []⟩).immediateRedirections = [] := rfl

-- No decoding of non-UTF-8 bytes, and no truncation on malformed spans.
def raw : ByteArray := ⟨#[0x3a, 0x20, 0x23, 0xff, 0x0a]⟩
#guard ((fragmentsFrom raw 0 [simple 0 1]).map fun fs => render fs) == some raw
#guard (fragmentsFrom raw 0 [simple 0 2, simple 1 1]).isNone
#guard (fragmentsFrom raw 0 [simple 4 2]).isNone
#guard (fragmentsFrom raw 0 [simple 3 1, simple 0 1]).isNone

end SyntaxTests
