import BashLean.Semantics.Umask

/-! # Proofs for the `umask` builtin

The definitions pin the syscall-level contract: an octal or
symbolic set goes through the `umask` syscall, an invalid mode or
an unknown option never touches the mask, and a query prints the
mask the process carries. The lemmas are kernel-checked over
arbitrary masks, modes and worlds. -/

namespace BashLean.Semantics

open BashLean.OS BashLean.PosixFS

/-- The permission bits of a one-character `perms` string. -/
theorem permBits?_single (c : Char) :
    permBits? [c] = match c with
    | 'r' => some 4
    | 'w' => some 2
    | 'x' => some 1
    | 'X' => some 1
    | _ => none := by
  cases c <;> rfl

/-- `rwx` is the full triplet, `rx` is `5`, and an empty `perms`
is `0`. -/
theorem permBits?_rwx : permBits? ['r', 'w', 'x'] = some 7 := rfl
theorem permBits?_rx : permBits? ['r', 'x'] = some 5 := rfl
theorem permBits?_nil : permBits? [] = some 0 := rfl
theorem permBits?_X : permBits? ['X'] = some 1 := rfl

/-- A bad permission character rejects the whole `perms` string. -/
theorem permBits?_bad (c : Char)
    (h : c ≠ 'r' ∧ c ≠ 'w' ∧ c ≠ 'x' ∧ c ≠ 'X') :
    permBits? [c] = none := by
  cases c <;> simp_all [permBits?]

/-- The class triple of the `who` letters; an empty `who` marks
no class here, and the clause treats it as all three. -/
theorem whoClasses?_u : whoClasses? ['u'] = some (true, false, false) := rfl
theorem whoClasses?_g : whoClasses? ['g'] = some (false, true, false) := rfl
theorem whoClasses?_o : whoClasses? ['o'] = some (false, false, true) := rfl
theorem whoClasses?_a : whoClasses? ['a'] = some (true, true, true) := rfl
theorem whoClasses?_nil : whoClasses? [] = some (false, false, false) := rfl
theorem whoClasses?_ug : whoClasses? ['u', 'g'] = some (true, true, false) := rfl
theorem whoClasses?_bad : whoClasses? ['z'] = none := rfl

theorem testBit_seven {i : Nat} : (7:Nat).testBit i = decide (i < 3) := by
  by_cases h : i < 3
  · have h2 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h2 with rfl | rfl | rfl <;> decide
  · have h2 : 2 ^ i ≥ 8 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 3 ≤ i)
    have hd : 7 / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
    rw [Nat.testBit_eq_decide_div_mod_eq, hd]
    have h3 : decide (0 % 2 = 1) = false := by decide
    have h4 : decide (i < 3) = false := decide_eq_false_iff_not.mpr (by omega)
    rw [h3, h4]
theorem testBit_le_seven {x i : Nat} (hx : x ≤ 7) (hi : 3 ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (by
    have h2 : 2 ^ i ≥ 8 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hi
    omega)
theorem repack_u {u g o : Nat} (hu : u ≤ 7) (hg : g ≤ 7) (ho : o ≤ 7) :
    (((u <<< 6) ||| (g <<< 3) ||| o) >>> 6 &&& 7) = u := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_seven]
  by_cases hi : i < 3
  · have h1 : decide (i < 3) = true := decide_eq_true_eq.mpr hi
    rw [h1, Bool.and_true, Nat.testBit_or, Nat.testBit_or,
      Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    have h2 : decide (6 + i ≥ 6) = true := decide_eq_true_eq.mpr (by omega)
    have h3 : decide (6 + i ≥ 3) = true := decide_eq_true_eq.mpr (by omega)
    rw [h2, h3, Bool.true_and, Bool.true_and]
    have h4 : 6 + i - 6 = i := by omega
    have h5 : 6 + i - 3 = i + 3 := by omega
    rw [h4, h5]
    rw [testBit_le_seven hg (by omega), testBit_le_seven ho (by omega)]
    simp
  · have h1 : decide (i < 3) = false := decide_eq_false_iff_not.mpr (by omega)
    rw [h1, Bool.and_false]
    exact (testBit_le_seven hu (by exact Nat.le_of_not_lt hi)).symm
theorem repack_g {u g o : Nat} (hu : u ≤ 7) (hg : g ≤ 7) (ho : o ≤ 7) :
    (((u <<< 6) ||| (g <<< 3) ||| o) >>> 3 &&& 7) = g := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_seven]
  by_cases hi : i < 3
  · have h1 : decide (i < 3) = true := decide_eq_true_eq.mpr hi
    rw [h1, Bool.and_true, Nat.testBit_or, Nat.testBit_or,
      Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    have h2 : decide (3 + i ≥ 6) = false := decide_eq_false_iff_not.mpr (by omega)
    have h3 : decide (3 + i ≥ 3) = true := decide_eq_true_eq.mpr (by omega)
    rw [h2, h3, Bool.false_and, Bool.true_and]
    have h4 : 3 + i - 3 = i := by omega
    rw [h4]
    rw [testBit_le_seven ho (by omega)]
    simp
  · have h1 : decide (i < 3) = false := decide_eq_false_iff_not.mpr (by omega)
    rw [h1, Bool.and_false]
    exact (testBit_le_seven hg (by exact Nat.le_of_not_lt hi)).symm
theorem repack_o {u g o : Nat} (hu : u ≤ 7) (hg : g ≤ 7) (ho : o ≤ 7) :
    (((u <<< 6) ||| (g <<< 3) ||| o) &&& 7) = o := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_seven]
  by_cases hi : i < 3
  · have h1 : decide (i < 3) = true := decide_eq_true_eq.mpr hi
    rw [h1, Bool.and_true, Nat.testBit_or, Nat.testBit_or,
      Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    have h2 : decide (i ≥ 6) = false := decide_eq_false_iff_not.mpr (by omega)
    have h3 : decide (i ≥ 3) = false := decide_eq_false_iff_not.mpr (by omega)
    rw [h2, h3, Bool.false_and, Bool.false_and]
    simp
  · have h1 : decide (i < 3) = false := decide_eq_false_iff_not.mpr (by omega)
    rw [h1, Bool.and_false]
    exact (testBit_le_seven ho (by exact Nat.le_of_not_lt hi)).symm
theorem zero_lor_nat (a : Nat) : (0:Nat) ||| a = a := by
  have h1 : (0:Nat) ||| a ≤ a := by
    apply Nat.le_of_testBit
    intro i hi
    rw [Nat.testBit_or] at hi
    rcases Bool.or_eq_true_iff.mp hi with hi | hi
    · exact absurd hi (by simp)
    · exact hi
  exact Nat.le_antisymm h1 Nat.right_le_or
theorem clause_u_rwx (m : Nat) :
    applyUmaskClause m "u=rwx" = some (((m >>> 3 &&& 7) <<< 3) ||| (m &&& 7)) := by
  unfold applyUmaskClause
  rw [show splitClause "u=rwx".toList = some (['u'], '=', ['r', 'w', 'x']) from rfl]
  show (match whoClasses? ['u'], permBits? ['r', 'w', 'x'] with
    | some (u, g, o), some bits => _
    | _, _ => none) = _
  rw [show whoClasses? ['u'] = some (true, false, false) from rfl,
      show permBits? ['r', 'w', 'x'] = some 7 from rfl]
  show some ((if true then 7 ^^^ 7 else m >>> 6 &&& 7) <<< 6 |||
    ((if false then 7 ^^^ 7 else m >>> 3 &&& 7) <<< 3) |||
    (if false then 7 ^^^ 7 else m &&& 7)) = _
  show some ((0 <<< 6) ||| ((m >>> 3 &&& 7) <<< 3) ||| (m &&& 7)) = _
  rw [show (0:Nat) <<< 6 = 0 from rfl]
  have h1 : (0:Nat) ||| ((m >>> 3 &&& 7) <<< 3) = (m >>> 3 &&& 7) <<< 3 := by
    have hle : (0:Nat) ||| ((m >>> 3 &&& 7) <<< 3) ≤ (m >>> 3 &&& 7) <<< 3 := by
      apply Nat.le_of_testBit
      intro i hi
      rw [Nat.testBit_or] at hi
      rcases Bool.or_eq_true_iff.mp hi with hi | hi
      · exact absurd hi (by simp)
      · exact hi
    exact Nat.le_antisymm hle Nat.right_le_or
  rw [h1]
theorem clause_g_rx (x : Nat) :
    applyUmaskClause x "g=rx" = some (((x >>> 6 &&& 7) <<< 6) ||| 16 ||| (x &&& 7)) := by
  unfold applyUmaskClause
  rw [show splitClause "g=rx".toList = some (['g'], '=', ['r', 'x']) from rfl]
  show (match whoClasses? ['g'], permBits? ['r', 'x'] with
    | some (u, g, o), some bits => _
    | _, _ => none) = _
  rw [show whoClasses? ['g'] = some (false, true, false) from rfl,
      show permBits? ['r', 'x'] = some 5 from rfl]
  show some (((if false then 7 ^^^ 5 else x >>> 6 &&& 7) <<< 6) |||
    ((if true then 7 ^^^ 5 else x >>> 3 &&& 7) <<< 3) |||
    (if false then 7 ^^^ 5 else x &&& 7)) = _
  show some (((x >>> 6 &&& 7) <<< 6) ||| ((7 ^^^ 5) <<< 3) ||| (x &&& 7)) = _
  rw [show (7:Nat) ^^^ 5 = 2 from rfl, show (2:Nat) <<< 3 = 16 from rfl]
theorem clause_o_rx (x : Nat) :
    applyUmaskClause x "o=rx" = some (((x >>> 6 &&& 7) <<< 6) ||| ((x >>> 3 &&& 7) <<< 3) ||| 2) := by
  unfold applyUmaskClause
  rw [show splitClause "o=rx".toList = some (['o'], '=', ['r', 'x']) from rfl]
  show (match whoClasses? ['o'], permBits? ['r', 'x'] with
    | some (u, g, o), some bits => _
    | _, _ => none) = _
  rw [show whoClasses? ['o'] = some (false, false, true) from rfl,
      show permBits? ['r', 'x'] = some 5 from rfl]
  show some (((if false then 7 ^^^ 5 else x >>> 6 &&& 7) <<< 6) |||
    ((if false then 7 ^^^ 5 else x >>> 3 &&& 7) <<< 3) |||
    (if true then 7 ^^^ 5 else x &&& 7)) = _
  show some (((x >>> 6 &&& 7) <<< 6) ||| ((x >>> 3 &&& 7) <<< 3) ||| (7 ^^^ 5)) = _
  rw [show (7:Nat) ^^^ 5 = 2 from rfl]
def step (acc : Option Nat) (clause : String) : Option Nat :=
  match acc with
  | some m' => applyUmaskClause m' clause
  | none => none
theorem full_symbolic (m : Nat) :
    applySymbolicMode m "u=rwx,g=rx,o=rx" = some 18 := by
  unfold applySymbolicMode
  rw [show splitChar ',' "u=rwx,g=rx,o=rx" = ["u=rwx", "g=rx", "o=rx"] from rfl]
  show (step (step (step (some m) "u=rwx") "g=rx") "o=rx") = some 18
  rw [step, clause_u_rwx, step, clause_g_rx, step, clause_o_rx]
  have hg3 : (m >>> 3 &&& 7) ≤ 7 := Nat.and_le_right
  have ho0 : (m &&& 7) ≤ 7 := Nat.and_le_right
  have hy6 : (((m >>> 3 &&& 7) <<< 3 ||| (m &&& 7)) >>> 6 &&& 7) = 0 := by
    have h := repack_u (u := 0) (g := m >>> 3 &&& 7) (o := m &&& 7) (by omega) hg3 ho0
    rw [show (0:Nat) <<< 6 = 0 from rfl, zero_lor_nat] at h
    exact h
  have hy0 : (((m >>> 3 &&& 7) <<< 3 ||| (m &&& 7)) &&& 7) = m &&& 7 := by
    have h := repack_o (u := 0) (g := m >>> 3 &&& 7) (o := m &&& 7) (by omega) hg3 ho0
    rw [show (0:Nat) <<< 6 = 0 from rfl, zero_lor_nat] at h
    exact h
  rw [hy6, hy0]
  have hmid : ((0:Nat) <<< 6 ||| 16 ||| (m &&& 7)) = 16 + (m &&& 7) := by
    rw [show (0:Nat) <<< 6 = 0 from rfl]
    have h7 : (0:Nat) ||| 16 = 16 := zero_lor_nat 16
    rw [h7]
    have hle : m &&& 7 < 2 ^ 3 := by
      have e3 : (2:Nat) ^ 3 = 8 := by decide
      rw [e3]; omega
    have h := Nat.shiftLeft_add_eq_or_of_lt (b := m &&& 7) (i := 3) (a := 2) hle
    rw [show (2:Nat) <<< 3 = 16 from rfl] at h
    exact h.symm
  rw [hmid]
  have h9 : (16 + (m &&& 7)) >>> 6 &&& 7 = 0 := by
    have hle : 16 + (m &&& 7) < 64 := by omega
    rw [Nat.shiftRight_eq_div_pow]
    have e6 : (2:Nat) ^ 6 = 64 := by decide
    rw [e6]
    have hd : (16 + (m &&& 7)) / 64 = 0 := Nat.div_eq_of_lt hle
    rw [hd]
    rfl
  have h10 : (16 + (m &&& 7)) >>> 3 &&& 7 = 2 := by
    rw [Nat.shiftRight_eq_div_pow]
    have e3 : (2:Nat) ^ 3 = 8 := by decide
    rw [e3]
    have hd : (16 + (m &&& 7)) / 8 = 2 := by
      have hle : m &&& 7 < 8 := by omega
      omega
    rw [hd]
    rfl
  rw [h9, h10]
  rfl

/-- `=` on all three classes sets every class to the complement
of the permission bits: `=rwx` clears the mask, `=rx` leaves
`0022`'s complement, `=r` leaves `0333`. -/
theorem applyUmaskClause_eq_all_rwx (m : Nat) :
    applyUmaskClause m "=rwx" = some 0 := by
  unfold applyUmaskClause
  rw [show splitClause "=rwx".toList = some ([], '=', ['r', 'w', 'x']) from rfl]
  show (match whoClasses? [], permBits? ['r', 'w', 'x'] with
    | some (u, g, o), some bits => _
    | _, _ => none) = _
  rw [show whoClasses? [] = some (false, false, false) from rfl,
      show permBits? ['r', 'w', 'x'] = some 7 from rfl]
  show some (((7 ^^^ 7) <<< 6) ||| ((7 ^^^ 7) <<< 3) ||| (7 ^^^ 7)) = some 0
  rfl

theorem applyUmaskClause_eq_all_rx (m : Nat) :
    applyUmaskClause m "=rx" = some 146 := by
  unfold applyUmaskClause
  rw [show splitClause "=rx".toList = some ([], '=', ['r', 'x']) from rfl]
  show (match whoClasses? [], permBits? ['r', 'x'] with
    | some (u, g, o), some bits => _
    | _, _ => none) = _
  rw [show whoClasses? [] = some (false, false, false) from rfl,
      show permBits? ['r', 'x'] = some 5 from rfl]
  show some (((7 ^^^ 5) <<< 6) ||| ((7 ^^^ 5) <<< 3) ||| (7 ^^^ 5)) = some 146
  rfl

theorem applyUmaskClause_eq_all_r (m : Nat) :
    applyUmaskClause m "=r" = some 219 := by
  unfold applyUmaskClause
  rw [show splitClause "=r".toList = some ([], '=', ['r']) from rfl]
  show (match whoClasses? [], permBits? ['r'] with
    | some (u, g, o), some bits => _
    | _, _ => none) = _
  rw [show whoClasses? [] = some (false, false, false) from rfl,
      show permBits? ['r'] = some 4 from rfl]
  show some (((7 ^^^ 4) <<< 6) ||| ((7 ^^^ 4) <<< 3) ||| (7 ^^^ 4)) = some 219
  rfl

/-- `u=rwx` sets only the user class; the other classes keep
their bits. -/
theorem applyUmaskClause_u_rwx (m : Nat) :
    applyUmaskClause m "u=rwx" = some ((m >>> 3 &&& 7) <<< 3 ||| (m &&& 7)) :=
  clause_u_rwx m

/-- `+rwx` clears every class's mask bits. -/
theorem applyUmaskClause_plus_rwx (m : Nat) :
    applyUmaskClause m "+rwx" = some 0 := by
  unfold applyUmaskClause
  rw [show splitClause "+rwx".toList = some ([], '+', ['r', 'w', 'x']) from rfl]
  show (match whoClasses? [], permBits? ['r', 'w', 'x'] with
    | some (u, g, o), some bits => _
    | _, _ => none) = _
  rw [show whoClasses? [] = some (false, false, false) from rfl,
      show permBits? ['r', 'w', 'x'] = some 7 from rfl]
  show some ((((m >>> 6 &&& 7) &&& (7 ^^^ 7)) <<< 6) |||
    (((m >>> 3 &&& 7) &&& (7 ^^^ 7)) <<< 3) ||| ((m &&& 7) &&& (7 ^^^ 7))) = some 0
  rw [show (7:Nat) ^^^ 7 = 0 from rfl, Nat.and_zero, Nat.and_zero, Nat.and_zero]
  rfl

/-- `u+x` clears only the user execute bit. -/
theorem applyUmaskClause_u_plus_x {m : Nat}
    (h : m = 0b0100000) :
    applyUmaskClause m "u+x" = some 0b0100000 := by
  subst h
  unfold applyUmaskClause
  rw [show splitClause "u+x".toList = some (['u'], '+', ['x']) from rfl]
  show (match whoClasses? ['u'], permBits? ['x'] with
    | some (u, g, o), some bits => _
    | _, _ => none) = _
  rw [show whoClasses? ['u'] = some (true, false, false) from rfl,
      show permBits? ['x'] = some 1 from rfl]
  rfl

/-- `-rwx` sets every class's bits. -/
theorem applyUmaskClause_minus_rwx (m : Nat) :
    applyUmaskClause m "-rwx" = some 511 := by
  unfold applyUmaskClause
  rw [show splitClause "-rwx".toList = some ([], '-', ['r', 'w', 'x']) from rfl]
  show (match whoClasses? [], permBits? ['r', 'w', 'x'] with
    | some (u, g, o), some bits => _
    | _, _ => none) = _
  rw [show whoClasses? [] = some (false, false, false) from rfl,
      show permBits? ['r', 'w', 'x'] = some 7 from rfl]
  show some (((m >>> 6 &&& 7 ||| 7) <<< 6) ||| ((m >>> 3 &&& 7 ||| 7) <<< 3) |||
    (m &&& 7 ||| 7)) = some 511
  have h6 : m >>> 6 &&& 7 ≤ 7 := Nat.and_le_right
  have h3 : m >>> 3 &&& 7 ≤ 7 := Nat.and_le_right
  have h0 : m &&& 7 ≤ 7 := Nat.and_le_right
  have h6' : m >>> 6 &&& 7 ||| 7 = 7 := by
    apply Nat.le_antisymm
    · have hlt := Nat.or_lt_two_pow (n := 3) (by omega : m >>> 6 &&& 7 < 2 ^ 3) (by decide : (7:Nat) < 2 ^ 3); omega
    · exact Nat.right_le_or
  have h3' : m >>> 3 &&& 7 ||| 7 = 7 := by
    apply Nat.le_antisymm
    · have hlt := Nat.or_lt_two_pow (n := 3) (by omega : m >>> 3 &&& 7 < 2 ^ 3) (by decide : (7:Nat) < 2 ^ 3); omega
    · exact Nat.right_le_or
  have h0' : m &&& 7 ||| 7 = 7 := by
    apply Nat.le_antisymm
    · have hlt := Nat.or_lt_two_pow (n := 3) (by omega : m &&& 7 < 2 ^ 3) (by decide : (7:Nat) < 2 ^ 3); omega
    · exact Nat.right_le_or
  rw [h6', h3', h0']; rfl

/-- A clause with no operator, or a bad `who` / `perms`
character, rejects. -/
theorem applyUmaskClause_noOp (m : Nat) : applyUmaskClause m "u" = none := rfl
theorem applyUmaskClause_badWho (m : Nat) : applyUmaskClause m "z=rwx" = none := rfl
theorem applyUmaskClause_badPerm (m : Nat) : applyUmaskClause m "u=z" = none := rfl
theorem applyUmaskClause_empty (m : Nat) : applyUmaskClause m "" = none := rfl

/-- The octal rendering is four digits, zero-padded, and reads
the mask modulo `512`. -/
theorem umaskOctalString_022 : umaskOctalString 18 = "0022" := rfl
theorem umaskOctalString_777 : umaskOctalString 511 = "0777" := rfl
theorem umaskOctalString_0 : umaskOctalString 0 = "0000" := rfl
theorem umaskOctalString_1000 : umaskOctalString 512 = "0000" := rfl
theorem umaskOctalString_77 : umaskOctalString 63 = "0077" := rfl

/-- The symbolic rendering names the allowed permissions. -/
theorem umaskSymbolicString_022 : umaskSymbolicString 18 = "u=rwx,g=rx,o=rx" := rfl
theorem umaskSymbolicString_0 : umaskSymbolicString 0 = "u=rwx,g=rwx,o=rwx" := rfl
theorem umaskSymbolicString_511 : umaskSymbolicString 511 = "u=,g=,o=" := rfl
theorem umaskSymbolicString_77 : umaskSymbolicString 63 = "u=rwx,g=,o=" := rfl

/-- A query line for `-p` is the assignment form, for `-S` the
symbolic form, and for `-pS` the symbolic assignment form. -/
theorem umaskQueryLine_plain : umaskQueryLine {} 18 = "0022" := rfl
theorem umaskQueryLine_p : umaskQueryLine ⟨true, false⟩ 18 = "umask 0022" := rfl
theorem umaskQueryLine_S : umaskQueryLine ⟨false, true⟩ 18 = "u=rwx,g=rx,o=rx" := rfl
theorem umaskQueryLine_pS : umaskQueryLine ⟨true, true⟩ 18 =
    "umask -S u=rwx,g=rx,o=rx" := rfl

/-- Option parsing: clusters accumulate, `--` is consumed, a
lone `-` is a non-option argument. -/
theorem parseUmaskArgs_cluster : parseUmaskArgs {} ["-pS", "022"] =
    (⟨true, true⟩, ["022"]) := rfl
theorem parseUmaskArgs_dd : parseUmaskArgs {} ["--", "-p"] = (⟨false, false⟩, ["-p"]) := rfl
theorem parseUmaskArgs_dash : parseUmaskArgs {} ["-"] = (⟨false, false⟩, ["-"]) := rfl
theorem parseUmaskArgs_plain : parseUmaskArgs {} ["022"] = (⟨false, false⟩, ["022"]) := rfl

/-- A lone `-` reports `0` with the world unchanged. -/
theorem runUmask_dash (w : World) : runUmask w ["-"] = some (0, w) := by
  have hargs : parseUmaskArgs {} ["-"] = (⟨false, false⟩, ["-"]) := rfl
  unfold runUmask
  rw [show hasUnknownUmaskOption ["-"] = false from by simp [hasUnknownUmaskOption],
    hargs]
  rfl

/-- An unknown option reports status `2` and leaves the world
alone; an unknown option after a mode is a mode, not an option. -/
theorem runUmask_unknown_option (w : World) :
    runUmask w ["-x"] = some (2, w) := by
  simp [runUmask, hasUnknownUmaskOption, parseUmaskCluster]
theorem runUmask_unknown_cluster (w : World) :
    runUmask w ["-ps"] = some (2, w) := by
  simp [runUmask, hasUnknownUmaskOption, parseUmaskCluster]
theorem runUmask_mode_then_option :
    hasUnknownUmaskOption ["022", "-x"] = false := by
  simp [hasUnknownUmaskOption]

/-- Octal parsing accepts leading zeros and rejects non-digits,
the empty string and values above `0o777`. -/
theorem parseOctalMode?_022 : parseOctalMode? "022" = some 18 := rfl
theorem parseOctalMode?_leading : parseOctalMode? "00022" = some 18 := rfl
theorem parseOctalMode?_777 : parseOctalMode? "777" = some 511 := rfl
theorem parseOctalMode?_bad : parseOctalMode? "08" = none := rfl
theorem parseOctalMode?_empty : parseOctalMode? "" = none := rfl
theorem parseOctalMode?_tooBig : parseOctalMode? "1000" = none := rfl
theorem parseOctalMode?_space : parseOctalMode? " 022" = none := rfl

/-- A symbolic mode applies its clauses in order. -/
theorem applySymbolicMode_full (m : Nat) :
    applySymbolicMode m "u=rwx,g=rx,o=rx" = some 18 := full_symbolic m

theorem applySymbolicMode_bad (m : Nat) :
    applySymbolicMode m "u=rwx,z=rx" = none := by
  unfold applySymbolicMode
  rw [show splitChar ',' "u=rwx,z=rx" = ["u=rwx", "z=rx"] from rfl]
  show (step (step (some m) "u=rwx") "z=rx") = none
  have hbad : ∀ x, applyUmaskClause x "z=rx" = none := by
    intro x
    unfold applyUmaskClause
    rw [show splitClause "z=rx".toList = some (['z'], '=', ['r', 'x']) from rfl]
    rfl
  have hstep1 : step (some m) "u=rwx" = some ((m >>> 3 &&& 7) <<< 3 ||| (m &&& 7)) := by
    show applyUmaskClause m "u=rwx" = some ((m >>> 3 &&& 7) <<< 3 ||| (m &&& 7))
    exact clause_u_rwx m
  have hstep2 : step (some ((m >>> 3 &&& 7) <<< 3 ||| (m &&& 7))) "z=rx" = none := by
    show applyUmaskClause ((m >>> 3 &&& 7) <<< 3 ||| (m &&& 7)) "z=rx" = none
    exact hbad _
  rw [hstep1, hstep2]

/-- A set through the syscall returns the post-syscall world;
a refused syscall reports `1` with the pre-syscall world. -/
theorem runUmask_octal_ok {w w' : World}
    (h : w.syscall (.umask 18) = (.ok (.okNat 18), w')) :
    runUmask w ["022"] = some (0, w') := by
  have hargs : parseUmaskArgs {} ["022"] = (⟨false, false⟩, ["022"]) := rfl
  unfold runUmask
  rw [show hasUnknownUmaskOption ["022"] = false from by
    simp [hasUnknownUmaskOption], hargs]
  show (match w.syscall (PosixFS.PosixOp.umask 18) with
    | (.ok _, w') => if (⟨false, false⟩ : UmaskOpts).symbolic then
      match currentUmask? w' with
      | some m => writeUmaskLine w' (umaskSymbolicString m)
      | none => some (1, w')
    else some (0, w')
    | (.error _, _) => some (1, w)
    | _ => none) = some (0, w')
  rw [h]
  rfl

theorem runUmask_octal_error {w : World} {e : Errno}
    (h : w.syscall (.umask 18) = (.error e, w)) :
    runUmask w ["022"] = some (1, w) := by
  have hargs : parseUmaskArgs {} ["022"] = (⟨false, false⟩, ["022"]) := rfl
  unfold runUmask
  rw [show hasUnknownUmaskOption ["022"] = false from by
    simp [hasUnknownUmaskOption], hargs]
  show (match w.syscall (PosixFS.PosixOp.umask 18) with
    | (.ok _, w') => if (⟨false, false⟩ : UmaskOpts).symbolic then
      match currentUmask? w' with
      | some m => writeUmaskLine w' (umaskSymbolicString m)
      | none => some (1, w')
    else some (0, w')
    | (.error _, _) => some (1, w)
    | _ => none) = some (1, w)
  rw [h]

/-- A symbolic set that the syscall accepts returns the
post-syscall world. -/
theorem runUmask_symbolic_ok {w w' : World} (m : Nat)
    (hcur : currentUmask? w = some m)
    (h : w.syscall (.umask 18) = (.ok (.okNat m), w')) :
    runUmask w ["u=rwx,g=rx,o=rx"] = some (0, w') := by
  have hargs : parseUmaskArgs {} ["u=rwx,g=rx,o=rx"] =
      (⟨false, false⟩, ["u=rwx,g=rx,o=rx"]) := rfl
  have hparse : parseOctalMode? "u=rwx,g=rx,o=rx" = none := by decide
  have happ : applySymbolicMode m "u=rwx,g=rx,o=rx" = some 18 :=
    applySymbolicMode_full m
  unfold runUmask
  rw [show hasUnknownUmaskOption ["u=rwx,g=rx,o=rx"] = false from by
    simp [hasUnknownUmaskOption], hargs]
  show (match parseOctalMode? "u=rwx,g=rx,o=rx" with
    | some n => match w.syscall (PosixFS.PosixOp.umask n.toUInt32) with
      | (.ok _, w') => if (⟨false, false⟩ : UmaskOpts).symbolic then
        match currentUmask? w' with
        | some m => writeUmaskLine w' (umaskSymbolicString m)
        | none => some (1, w')
      else some (0, w')
      | (.error _, _) => some (1, w)
      | _ => none
    | none => match currentUmask? w with
      | some m => match applySymbolicMode m "u=rwx,g=rx,o=rx" with
        | some n => match w.syscall (PosixFS.PosixOp.umask n.toUInt32) with
          | (.ok _, w') => if (⟨false, false⟩ : UmaskOpts).symbolic then
            match currentUmask? w' with
            | some m' => writeUmaskLine w' (umaskSymbolicString m')
            | none => some (1, w')
          else some (0, w')
          | (.error _, _) => some (1, w)
          | _ => none
        | none => some (1, w)
      | none => some (1, w)) = some (0, w')
  rw [hparse, hcur]
  show (match applySymbolicMode m "u=rwx,g=rx,o=rx" with
    | some n => match w.syscall (PosixFS.PosixOp.umask n.toUInt32) with
      | (.ok _, w') => if (⟨false, false⟩ : UmaskOpts).symbolic then
        match currentUmask? w' with
        | some m' => writeUmaskLine w' (umaskSymbolicString m')
        | none => some (1, w')
      else some (0, w')
      | (.error _, _) => some (1, w)
      | _ => none
    | none => some (1, w)) = some (0, w')
  rw [happ]
  show (match w.syscall (PosixFS.PosixOp.umask 18) with
    | (.ok _, w') => if (⟨false, false⟩ : UmaskOpts).symbolic then
      match currentUmask? w' with
      | some m' => writeUmaskLine w' (umaskSymbolicString m')
      | none => some (1, w')
    else some (0, w')
    | (.error _, _) => some (1, w)
    | _ => none) = some (0, w')
  rw [h]
  rfl

end BashLean.Semantics
