import BashLean.Semantics.Unset

namespace BashLean.Semantics

open BashLean.OS

private theorem isVarName_X : isVarName "X" = true := rfl
private theorem isVarName_Y : isVarName "Y" = true := rfl
private theorem isVarName_1bad : isVarName "1bad" = false := rfl
private theorem isVarName_dash : isVarName "-" = false := rfl
private theorem isVarName_empty : isVarName "" = false := rfl

private theorem lookup_delete_self (env : Env) (name : String) :
    Env.lookup (Env.delete env name) name = none := by
  induction env with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    by_cases h : k = name
    · simp only [Env.delete, h, ↓reduceIte, ih]
    · simp only [Env.delete, Env.lookup, h, ↓reduceIte]
      rw [ih]

private theorem delete_idem (env : Env) (name : String) :
    Env.delete (Env.delete env name) name = Env.delete env name := by
  induction env with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    by_cases h : k = name
    · simp [Env.delete, h, ih]
    · simp [Env.delete, h, ih]

/-- `unset` with no arguments succeeds and keeps the environment. -/
theorem evalUnsetArgs_nil (env : Env) :
    evalUnsetArgs env [] = (0, env) := rfl

/-- `unset` with no names and a valid option succeeds. -/
theorem evalUnsetArgs_v_nil (env : Env) :
    evalUnsetArgs env ["-v"] = (0, env) := rfl

/-- An invalid option character is a usage error: status `2` and
the environment is untouched, including names after the cluster. -/
theorem evalUnsetArgs_invalid_cluster (env : Env) :
    evalUnsetArgs env ["-x", "X"] = (2, env) := rfl

/-- An invalid option character in a later cluster also reports `2`
and processes no name. -/
theorem evalUnsetArgs_invalid_cluster_second (env : Env) :
    evalUnsetArgs env ["-v", "-x"] = (2, env) := rfl

/-- `-v` and `-f` together report status `1` and process no name. -/
theorem evalUnsetArgs_vf_conflict (env : Env) :
    evalUnsetArgs env ["-v", "-f", "X"] = (1, env) := rfl

/-- `-v` and `-f` in one cluster also conflict, in either order. -/
theorem evalUnsetArgs_vf_cluster (env : Env) :
    evalUnsetArgs env ["-vf", "X"] = (1, env) := rfl

/-- `-n` suppresses deletion even with `-v`. -/
theorem evalUnsetArgs_n_suppresses (env : Env) :
    evalUnsetArgs env ["-n", "X"] = (0, env) := rfl

/-- `-f` alone leaves variables untouched. -/
theorem evalUnsetArgs_f_keeps (env : Env) :
    evalUnsetArgs env ["-f", "X"] = (0, env) := rfl

/-- A leading `--` ends option parsing: the next word is a name. -/
theorem evalUnsetArgs_dashdash (env : Env) :
    evalUnsetArgs env ["--", "X"] = (0, Env.delete env "X") := rfl

/-- In default mode a valid name is deleted. -/
theorem evalUnsetArgs_delete (env : Env) :
    evalUnsetArgs env ["X"] = (0, Env.delete env "X") := rfl

/-- In default mode an invalid name is ignored with status `0`. -/
theorem evalUnsetArgs_default_invalid (env : Env) :
    evalUnsetArgs env ["1bad"] = (0, env) := rfl

/-- In `-v` mode an invalid name sets status `1` and keeps the
environment. -/
theorem evalUnsetArgs_v_invalid (env : Env) :
    evalUnsetArgs env ["-v", "1bad"] = (1, env) := rfl

/-- A bare `-` is a name, not an option: in default mode it is
ignored as an invalid identifier. -/
theorem evalUnsetArgs_dash_name (env : Env) :
    evalUnsetArgs env ["-"] = (0, env) := rfl

/-- In `-v` mode a bare `-` is an invalid identifier. -/
theorem evalUnsetArgs_v_dash_name (env : Env) :
    evalUnsetArgs env ["-v", "-"] = (1, env) := rfl

/-- In `-v` mode a valid name is deleted with status `0`. -/
theorem evalUnsetArgs_v_delete (env : Env) :
    evalUnsetArgs env ["-v", "X"] = (0, Env.delete env "X") := rfl

/-- A `--` after a name is a name, not an option terminator. -/
theorem evalUnsetArgs_dashdash_after_name (env : Env) :
    evalUnsetArgs env ["-v", "X", "--"] = (1, Env.delete env "X") := rfl

/-- An option-looking word after the first name is a name: `-f`
after `X` is an invalid identifier in `-v` mode. -/
theorem evalUnsetArgs_option_after_name (env : Env) :
    evalUnsetArgs env ["-v", "X", "-f"] = (1, Env.delete env "X") := rfl

/-- `-v` mode processes every name: a valid name after an invalid
one is still deleted, and the status stays `1`. -/
theorem evalUnsetArgs_v_continues_after_invalid (env : Env) :
    evalUnsetArgs env ["-v", "1bad", "X"] = (1, Env.delete env "X") := rfl

/-- A valid name before an invalid one is deleted, and the status
is `1`. -/
theorem evalUnsetArgs_v_valid_then_invalid (env : Env) :
    evalUnsetArgs env ["-v", "X", "1bad"] = (1, Env.delete env "X") := rfl

/-- Default mode deletes every valid name, ignoring invalid ones. -/
theorem evalUnsetArgs_default_multiple (env : Env) :
    evalUnsetArgs env ["X", "1bad", "Y"] =
      (0, Env.delete (Env.delete env "X") "Y") := rfl

/-- A deleted name is no longer looked up. -/
theorem evalUnsetArgs_delete_lookup (env : Env) :
    Env.lookup (evalUnsetArgs env ["X"]).2 "X" = none := by
  rw [evalUnsetArgs_delete]; exact lookup_delete_self env "X"

/-- Deleting a name twice is the same as deleting it once. -/
theorem evalUnsetArgs_delete_twice (env : Env) :
    evalUnsetArgs (evalUnsetArgs env ["X"]).2 ["X"] =
      evalUnsetArgs env ["X"] := by
  rw [evalUnsetArgs_delete, evalUnsetArgs_delete, delete_idem]

/-- `-n` with an invalid name still succeeds: `-n` suppresses the
whole operation. -/
theorem evalUnsetArgs_n_invalid (env : Env) :
    evalUnsetArgs env ["-n", "1bad"] = (0, env) := rfl

/-- A `-vn` cluster suppresses deletion and reports `0` for a valid
name. -/
theorem evalUnsetArgs_vn_cluster (env : Env) :
    evalUnsetArgs env ["-vn", "X"] = (0, env) := rfl

end BashLean.Semantics
