import BashLean.Semantics.StaticWord
import BashLean.Semantics.StaticWordProofs

open BashLean.Syntax BashLean.Parser BashLean.OS

namespace BashLean.Semantics

theorem getElem_toList {a : Array UInt8} {i : Nat} (h : i < a.size) :
    a.toList[i]'(by simp; omega) = a[i]'(by simpa using h) := by
  cases a with
  | mk v =>
    have hsize : ∀ (w : List UInt8), ({ toList := w } : Array UInt8).size = w.length := fun _ => rfl
    induction v generalizing i with
    | nil => simp at h
    | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ k =>
        have hk : k < xs.length := by
          have := hsize (x :: xs)
          simp only [List.length_cons] at this
          omega
        have h1 : (x :: xs)[k + 1]'(by simp only [List.length_cons]; omega) = xs[k]'hk := rfl
        have h2 : ({ toList := x :: xs } : Array UInt8)[k + 1]'(by rw [hsize]; simp only [List.length_cons]; omega) = ({ toList := xs } : Array UInt8)[k]'hk := rfl
        rw [h1, h2]
        exact ih hk

theorem drop_succ {xs : List UInt8} {i : Nat} (h : i < xs.length) :
    xs.drop i = xs[i]'(by omega) :: xs.drop (i + 1) := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k =>
      have h1 : (x :: xs).drop (k + 1) = xs.drop k := rfl
      rw [h1]
      have ih' := ih (by simp at h; omega)
      have h2 : (x :: xs).drop (k + 1 + 1) = xs.drop (k + 1) := rfl
      rw [h2]
      exact ih'

theorem toList_loop (b : ByteArray) (i : Nat) (r : List UInt8) (h : i ≤ b.size) :
    ByteArray.toList.loop b i r = ((b.data.toList.drop i).reverse ++ r).reverse := by
  fun_induction ByteArray.toList.loop b i r with
  | case1 =>
    rename_i h' ih1 hlt ih
    have hle : h' + 1 ≤ b.size := by omega
    rw [ih hle]
    have hlen : b.data.toList.length = b.size := by simp
    have hget : b.get! h' = b.data.toList[h']'(by omega) := by
      show b.data[h']! = b.data.toList[h']'(by omega)
      have hg := getElem_toList (a := b.data) (i := h') (by simpa using hlt)
      have h1 : b.data[h']! = b.data[h']'(by simpa using hlt) := by simp [hlt]
      rw [h1, ← hg]
    have hds := drop_succ (xs := b.data.toList) (i := h') (by omega : h' < b.data.toList.length)
    rw [hds, hget]
    rw [List.reverse_cons, List.reverse_append, List.reverse_reverse, List.reverse_cons]
    rw [List.reverse_append, List.reverse_append, List.reverse_reverse]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc]
  | case2 =>
    rename_i h' ih hnot
    have hdrop : b.data.toList.drop h' = [] := by
      apply List.drop_eq_nil_of_le
      have hlen : b.data.toList.length = b.size := by simp
      omega
    rw [hdrop]
    simp

theorem toList_data (b : ByteArray) : b.toList = b.data.toList := by
  show ByteArray.toList.loop b 0 [] = b.data.toList
  rw [toList_loop b 0 [] (by omega), List.drop_zero, List.append_nil]
  exact List.reverse_reverse _

theorem toByteArray_toList (b : ByteArray) : List.toByteArray b.toList = b := by
  apply ByteArray.ext
  rw [List.data_toByteArray, toList_data]

theorem fromUTF8?_of_literal (src : String) :
    String.fromUTF8? (List.toByteArray (src.toUTF8.toList ++ [])) = some src := by
  rw [List.append_nil, String.toUTF8_eq_toByteArray, toByteArray_toList]
  exact fromUTF8?_toByteArray src

theorem expandArith_literal {env : Env} {src : String} {e : Arith} {v : Int}
    (hparse : parseArith src = some e) (hpure : arithPure e = true)
    (heval : evalArithDefault env e = some (v, env)) :
    expandPart env (.arithmetic .doubleParen [.literal src.toUTF8]) =
      some (toString v).toUTF8.toList := by
  simp only [expandPart, expandParts, fromUTF8?_of_literal, hparse, hpure, heval, beq_self_eq_true]
  simp

theorem expandArith_mutating_none {env : Env} {src : String} {e : Arith}
    (hparse : parseArith src = some e) (hpure : arithPure e = false) :
    expandPart env (.arithmetic .doubleParen [.literal src.toUTF8]) = none := by
  simp only [expandPart, expandParts, fromUTF8?_of_literal, hparse, hpure, Bool.false_eq_true]
  simp

theorem expandArith_unparseable_none {env : Env} {src : String}
    (hparse : parseArith src = none) :
    expandPart env (.arithmetic .doubleParen [.literal src.toUTF8]) = none := by
  simp only [expandPart, expandParts, fromUTF8?_of_literal, hparse]

theorem expandArith_error_none {env : Env} {src : String} {e : Arith}
    (hparse : parseArith src = some e) (hpure : arithPure e = true)
    (heval : evalArithDefault env e = none) :
    expandPart env (.arithmetic .doubleParen [.literal src.toUTF8]) = none := by
  simp only [expandPart, expandParts, fromUTF8?_of_literal, hparse, hpure, heval]
  simp

theorem expandArith_env_change_none {env : Env} {src : String} {e : Arith}
    {v : Int} {env2 : Env} (hparse : parseArith src = some e)
    (hpure : arithPure e = true) (heval : evalArithDefault env e = some (v, env2))
    (hchange : env2 != env) :
    expandPart env (.arithmetic .doubleParen [.literal src.toUTF8]) = none := by
  have hne : (env2 == env) = false := by
    cases hbeq : env2 == env with
    | false => rfl
    | true =>
      exfalso
      have : env2 = env := by simpa using hbeq
      simp [this] at hchange
  simp only [expandPart, expandParts, fromUTF8?_of_literal, hparse, hpure, heval, hne]
  simp

theorem arithPure_assign_false (e : Arith) (n : String) :
    arithPure (.assign n e) = false := rfl

theorem arithPure_preInc_false (n : String) : arithPure (.preInc n) = false := rfl

theorem arithPure_postDec_false (n : String) : arithPure (.postDec n) = false := rfl

theorem arithPure_nested_false (e : Arith) :
    arithPure (.add (.lit 1) (.assign "x" e)) = false := rfl

theorem arithPure_ternary_false (c t e : Arith) (h : arithPure e = false) :
    arithPure (.ternary c t e) = false := by
  simp [arithPure, h]

theorem arithPure_comma_false (l r : Arith) (h : arithPure l = false) :
    arithPure (.comma l r) = false := by
  simp [arithPure, h]

theorem arithPure_lit (n : Int) : arithPure (.lit n) = true := rfl

theorem arithPure_var (n : String) : arithPure (.var n) = true := rfl

theorem arithPure_add_of {l r : Arith} (hl : arithPure l = true)
    (hr : arithPure r = true) : arithPure (.add l r) = true := by
  simp [arithPure, hl, hr]

end BashLean.Semantics
