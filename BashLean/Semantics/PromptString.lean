import BashLean.Parser.Parser

/-!
# Prompt-string expansion (`${NAME@P}`)

The state-free fragment of prompt-string expansion. The value is
re-parsed as a prompt, so a backslash escape whose meaning is fixed by
the bytes alone is expanded, and anything else stays literal. The
shell, user, host, time, history, job and working-directory state that
other prompt escapes read is not determined by `Env`, so those escapes
reject with `none`.
-/

namespace BashLean.Semantics

/-- One prompt escape after the backslash: the decoded bytes and how
many bytes of `cs` the escape consumes. See `promptDecode` for the
fragment. -/
def promptEscape (c : UInt8) (cs : List UInt8) : Option (List UInt8 × Nat) :=
  match c with
  | 97 => some ([7], 0)
  | 101 => some ([27], 0)
  | 110 => some ([10], 0)
  | 114 => some ([13], 0)
  | 10 => some ([], 0)
  | 96 | 34 | 92 => some ([c], 0)
  | 36 => some ([35], 0)
  | 91 | 93 => some ([], 0)
  | 127 => some ([92], 0)
  | _ =>
    if c == 33 || c == 35 then none
    else if c == 64 || c == 65 || c == 72 then none
    else if c == 84 || c == 86 || c == 87 then none
    else if c == 100 || c == 104 then none
    else if c == 106 || c == 108 || c == 115 || c == 116 || c == 117 || c == 118 || c == 119 then none
    else if 48 ≤ c.toNat && c.toNat ≤ 57 then
      match cs with
      | d1 :: d2 :: _ =>
        if 48 ≤ d1.toNat && d1.toNat ≤ 55 && 48 ≤ d2.toNat && d2.toNat ≤ 55 then
          let val := (c.toNat - 48) * 64 + (d1.toNat - 48) * 8 + (d2.toNat - 48)
          if val == 0 || 255 < val then some ([], 2)
          else some ([val.toUInt8], 2)
        else some ([92, c], 0)
      | _ => some ([92, c], 0)
    else some ([92, c], 0)


/-- The state-free fragment of prompt-string expansion for
`${NAME@P}`: the value is re-parsed as a prompt, so a backslash escape
whose meaning is fixed by the bytes alone is expanded, and anything
else stays literal. `\a`, `\e`, `\n` and `\r` decode to their control
bytes, a backslash-newline is dropped, a backslash before `` ` ``, `"`,
`$`, `\`, `[` or `]` is dropped, a backslash before a DEL byte is kept
while the DEL byte is dropped, and a three-digit octal escape decodes
to its byte, dropping the escape when the value is `0` or above `255`.
Every other backslash escape stays literal. An escape that reads shell,
user, host, time, history, job or working-directory state (`\!`,
`\#`, `\@`, `\A`, `\H`, `\T`, `\V`, `\W`, `\d`, `\h`, `\j`, `\l`,
`\s`, `\t`, `\u`, `\v`, `\w`), a raw `$` or backtick that would run a
substitution, and a trailing backslash reject with `none`. A
backslash before `$` emits `#` instead of `$`. -/
def promptDecode : List UInt8 → Option (List UInt8)
  | [] => some []
  | b :: bs =>
    if b != 92 then
      if b == 36 || b == 96 then none
      else match promptDecode bs with
        | none => none
        | some rest => some (b :: rest)
    else match bs with
      | [] => none
      | c :: cs =>
        match promptEscape c cs with
        | none => none
        | some (out, k) =>
          match promptDecode (cs.drop k) with
          | none => none
          | some tail => some (out ++ tail)
termination_by bs => bs.length
decreasing_by
  all_goals
    simp only [List.length_cons, List.length_drop]
    first
      | (split <;> cases xs <;> simp_all <;> omega)
      | (split <;> omega)
      | omega

end BashLean.Semantics
