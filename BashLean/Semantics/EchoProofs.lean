import BashLean.Semantics.Echo

namespace BashLean.Semantics

open BashLean.OS BashLean.PosixFS

/-! ## `echo` option parsing -/

/-- No arguments: default options, no operands. -/
theorem echoSplit_nil : echoSplit [] = ({}, []) := rfl

/-- `--` ends option parsing and is dropped, for any tail. -/
theorem echoSplit_dashdash (args : List String) :
    echoSplit ("--" :: args) = ({}, args) := rfl

/-- The first non-option argument ends option parsing, for any
tail. -/
theorem echoSplit_firstOperand (s : String) (args : List String)
    (h : isEchoOption s = false) (hd : s ≠ "--") :
    echoSplit (s :: args) = ({}, s :: args) := by
  simp only [echoSplit, hd, h, ↓reduceIte, reduceCtorEq, ite_false]

/-- A leading cluster applies to the tail's options, so the
operands are exactly the tail's operands. -/
theorem echoSplit_cluster_operands (s : String) (args : List String)
    (h : isEchoOption s = true) (hd : s ≠ "--") :
    (echoSplit (s :: args)).2 = (echoSplit args).2 := by
  simp only [echoSplit, hd, h, ↓reduceIte, reduceCtorEq, ite_true]

/-- A leading cluster does not change the tail's operands, and
its letters apply to the tail's options. -/
theorem echoSplit_cluster (s : String) (args : List String)
    (h : isEchoOption s = true) (hd : s ≠ "--") :
    echoSplit (s :: args) = (applyEchoCluster (echoSplit args).1 s, (echoSplit args).2) := by
  simp only [echoSplit, hd, h, ↓reduceIte, reduceCtorEq, ite_true]

/-- `n` is an option letter. -/
theorem isEchoOptChar_n : isEchoOptChar 'n' = true := rfl

/-- `e` is an option letter. -/
theorem isEchoOptChar_e : isEchoOptChar 'e' = true := rfl

/-- `E` is an option letter. -/
theorem isEchoOptChar_E : isEchoOptChar 'E' = true := rfl

/-- Any other letter is not an option letter. -/
theorem isEchoOptChar_other (c : Char) (h : c ≠ 'n' ∧ c ≠ 'e' ∧ c ≠ 'E') :
    isEchoOptChar c = false := by
  obtain ⟨h1, h2, h3⟩ := h
  simp [isEchoOptChar, h1, h2, h3]

/-- `-` alone is not an option cluster. -/
theorem isEchoOption_dash : isEchoOption "-" = false := rfl

/-- A cluster of option letters is an option. -/
theorem isEchoOption_ne : isEchoOption "-ne" = true := rfl

/-- A cluster containing another letter is not an option. -/
theorem isEchoOption_bad : isEchoOption "-nx" = false := rfl

/-- A plain word is not an option. -/
theorem isEchoOption_word : isEchoOption "hello" = false := rfl

/-- `applyEchoCluster "-n"` clears the newline flag. -/
theorem applyEchoCluster_n (o : EchoOpts) :
    (applyEchoCluster o "-n").newline = false := by
  simp [applyEchoCluster]

/-- `applyEchoCluster "-e"` sets escape interpretation. -/
theorem applyEchoCluster_e (o : EchoOpts) :
    (applyEchoCluster o "-e").escapes = true := by
  simp [applyEchoCluster]

/-- `applyEchoCluster "-E"` clears escape interpretation. -/
theorem applyEchoCluster_E (o : EchoOpts) :
    (applyEchoCluster o "-E").escapes = false := by
  simp [applyEchoCluster]

/-- The last of `e`/`E` in a cluster wins: `-eE` reads escapes
off and `-Ee` reads them on. -/
theorem applyEchoCluster_lastWins :
    (applyEchoCluster {} "-eE").escapes = false ∧
      (applyEchoCluster {} "-Ee").escapes = true := by
  constructor <;> rfl

/-- A non-cluster argument leaves the options unchanged. -/
theorem applyEchoCluster_nonOption (o : EchoOpts) (s : String)
    (h : s.toList.head? ≠ some '-') :
    applyEchoCluster o s = o := by
  unfold applyEchoCluster
  cases hc : s.toList with
  | nil => rfl
  | cons c cs =>
    have hne : c ≠ '-' := by
      intro hce
      apply h
      rw [hc, List.head?_cons, hce]
    by_cases hce : c = '-'
    · exact absurd hce hne
    · split
      · next heq => exact absurd (List.cons.inj heq).1 hne
      · rfl

/-! ## Code-point construction -/

/-- `Char.ofNat` inverts `Char.toNat` below the Unicode range. -/
theorem Char_ofNat_toNat (n : Nat) (hv : n.isValidChar) :
    (Char.ofNat n).toNat = n := by
  unfold Char.ofNat
  rw [dite_eq_left hv]
  show (Char.ofNatAux n _).toNat = n
  unfold Char.ofNatAux
  simp [Char.toNat_mk]

/-- The code points used below are all valid scalar values. -/
theorem Char_ofNat_toNat_small (n : Nat) (h : n < 55296) :
    (Char.ofNat n).toNat = n :=
  Char_ofNat_toNat n (Or.inl h)

/-- Order on characters built by `Char.ofNat` is order on the
code points. -/
theorem Char_ofNat_le (a b : Nat) (ha : a < 55296) (hb : b < 55296) :
    (Char.ofNat a ≤ Char.ofNat b) ↔ a ≤ b := by
  constructor
  · intro h
    have h1 : (Char.ofNat a).toNat ≤ (Char.ofNat b).toNat := h
    rw [Char_ofNat_toNat_small _ ha, Char_ofNat_toNat_small _ hb] at h1
    exact h1
  · intro h
    show (Char.ofNat a).toNat ≤ (Char.ofNat b).toNat
    rw [Char_ofNat_toNat_small _ ha, Char_ofNat_toNat_small _ hb]; exact h

theorem Char_ofNat_lt (a b : Nat) (ha : a < 55296) (hb : b < 55296) :
    (Char.ofNat a < Char.ofNat b) ↔ a < b := by
  constructor
  · intro h
    have h1 : (Char.ofNat a).toNat < (Char.ofNat b).toNat := h
    rw [Char_ofNat_toNat_small _ ha, Char_ofNat_toNat_small _ hb] at h1
    exact h1
  · intro h
    show (Char.ofNat a).toNat < (Char.ofNat b).toNat
    rw [Char_ofNat_toNat_small _ ha, Char_ofNat_toNat_small _ hb]; exact h

/-! ## Hex and octal digits -/

/-- Decimal hex digits. -/
theorem hexVal?_digit (n : Nat) (h : n < 10) :
    hexVal? (Char.ofNat (48 + n)) = some n := by
  have hto : (Char.ofNat (48 + n)).toNat = 48 + n := Char_ofNat_toNat_small _ (by omega)
  have hle1 : '0' ≤ Char.ofNat (48 + n) := by
    have hle : Char.ofNat 48 ≤ Char.ofNat (48 + n) := by
      rw [Char_ofNat_le _ _ (by omega) (by omega)]; omega
    have h48 : (Char.ofNat 48 : Char) = '0' := by
      apply Char.ext; simp [Char_ofNat_toNat_small 48 (by omega)]
    rwa [h48] at hle
  have hle2 : Char.ofNat (48 + n) ≤ '9' := by
    have hle : Char.ofNat (48 + n) ≤ Char.ofNat 57 := by
      rw [Char_ofNat_le _ _ (by omega) (by omega)]; omega
    have h57 : (Char.ofNat 57 : Char) = '9' := by
      apply Char.ext; simp [Char_ofNat_toNat_small 57 (by omega)]
    rwa [h57] at hle
  have b1 : decide ('0' ≤ Char.ofNat (48 + n)) = true := decide_eq_true hle1
  have b2 : decide (Char.ofNat (48 + n) ≤ '9') = true := decide_eq_true hle2
  simp only [hexVal?, hto, b1, b2]
  split <;> simp_all <;> omega

/-- Lowercase hex letters. -/
theorem hexVal?_lower (n : Nat) (h : n < 6) :
    hexVal? (Char.ofNat (97 + n)) = some (10 + n) := by
  have hto : (Char.ofNat (97 + n)).toNat = 97 + n := Char_ofNat_toNat_small _ (by omega)
  have hgt : ¬ ('0' ≤ Char.ofNat (97 + n) && Char.ofNat (97 + n) ≤ '9') := by
    intro hcon
    have hgt9 : Char.ofNat 57 < Char.ofNat (97 + n) := by
      rw [Char_ofNat_lt _ _ (by omega) (by omega)]; omega
    have h57 : (Char.ofNat 57 : Char) = '9' := by
      apply Char.ext; simp [Char_ofNat_toNat_small 57 (by omega)]
    rw [h57] at hgt9
    rw [Bool.and_eq_true] at hcon
    have hB : Char.ofNat (97 + n) ≤ '9' := by simpa using hcon.2
    exact absurd hB (fun hle => by have h1 : (Char.ofNat 57).toNat < (Char.ofNat (97 + n)).toNat := hgt9; have h2 : (Char.ofNat (97 + n)).toNat ≤ (Char.ofNat 57).toNat := hle; omega)
  have hle1 : 'a' ≤ Char.ofNat (97 + n) := by
    have hle : Char.ofNat 97 ≤ Char.ofNat (97 + n) := by
      rw [Char_ofNat_le _ _ (by omega) (by omega)]; omega
    have h97 : (Char.ofNat 97 : Char) = 'a' := by
      apply Char.ext; simp [Char_ofNat_toNat_small 97 (by omega)]
    rwa [h97] at hle
  have hle2 : Char.ofNat (97 + n) ≤ 'f' := by
    have hle : Char.ofNat (97 + n) ≤ Char.ofNat 102 := by
      rw [Char_ofNat_le _ _ (by omega) (by omega)]; omega
    have h102 : (Char.ofNat 102 : Char) = 'f' := by
      apply Char.ext; simp [Char_ofNat_toNat_small 102 (by omega)]
    rwa [h102] at hle
  have bf1 : (decide ('0' ≤ Char.ofNat (97 + n)) && decide (Char.ofNat (97 + n) ≤ '9')) = false := by
    cases hb : (decide ('0' ≤ Char.ofNat (97 + n)) && decide (Char.ofNat (97 + n) ≤ '9')) with
    | false => rfl
    | true => exact absurd hb hgt
  have b1 : decide ('a' ≤ Char.ofNat (97 + n)) = true := decide_eq_true hle1
  have b2 : decide (Char.ofNat (97 + n) ≤ 'f') = true := decide_eq_true hle2
  simp only [hexVal?, hto, bf1, b1, b2]
  split <;> simp_all <;> omega

/-- Uppercase hex letters. -/
theorem hexVal?_upper (n : Nat) (h : n < 6) :
    hexVal? (Char.ofNat (65 + n)) = some (10 + n) := by
  have hto : (Char.ofNat (65 + n)).toNat = 65 + n := Char_ofNat_toNat_small _ (by omega)
  have hgt1 : ¬ ('0' ≤ Char.ofNat (65 + n) && Char.ofNat (65 + n) ≤ '9') := by
    intro hcon
    have hgt9 : Char.ofNat 57 < Char.ofNat (65 + n) := by
      rw [Char_ofNat_lt _ _ (by omega) (by omega)]; omega
    have h57 : (Char.ofNat 57 : Char) = '9' := by
      apply Char.ext; simp [Char_ofNat_toNat_small 57 (by omega)]
    rw [h57] at hgt9
    rw [Bool.and_eq_true] at hcon
    have hB : Char.ofNat (65 + n) ≤ '9' := by simpa using hcon.2
    exact absurd hB (fun hle => by have h1 : (Char.ofNat 57).toNat < (Char.ofNat (65 + n)).toNat := hgt9; have h2 : (Char.ofNat (65 + n)).toNat ≤ (Char.ofNat 57).toNat := hle; omega)
  have hgt2 : ¬ ('a' ≤ Char.ofNat (65 + n) && Char.ofNat (65 + n) ≤ 'f') := by
    intro hcon
    have hgt97 : Char.ofNat (65 + n) < Char.ofNat 97 := by
      rw [Char_ofNat_lt _ _ (by omega) (by omega)]; omega
    have h97 : (Char.ofNat 97 : Char) = 'a' := by
      apply Char.ext; simp [Char_ofNat_toNat_small 97 (by omega)]
    rw [h97] at hgt97
    rw [Bool.and_eq_true] at hcon
    have hA : 'a' ≤ Char.ofNat (65 + n) := by simpa using hcon.1
    exact absurd hA (fun hle => by have h1 : (Char.ofNat (65 + n)).toNat < (Char.ofNat 97).toNat := hgt97; have h2 : (Char.ofNat 97).toNat ≤ (Char.ofNat (65 + n)).toNat := hle; omega)
  have hle1 : 'A' ≤ Char.ofNat (65 + n) := by
    have hle : Char.ofNat 65 ≤ Char.ofNat (65 + n) := by
      rw [Char_ofNat_le _ _ (by omega) (by omega)]; omega
    have h65 : (Char.ofNat 65 : Char) = 'A' := by
      apply Char.ext; simp [Char_ofNat_toNat_small 65 (by omega)]
    rwa [h65] at hle
  have hle2 : Char.ofNat (65 + n) ≤ 'F' := by
    have hle : Char.ofNat (65 + n) ≤ Char.ofNat 70 := by
      rw [Char_ofNat_le _ _ (by omega) (by omega)]; omega
    have h70 : (Char.ofNat 70 : Char) = 'F' := by
      apply Char.ext; simp [Char_ofNat_toNat_small 70 (by omega)]
    rwa [h70] at hle
  have bf1 : (decide ('0' ≤ Char.ofNat (65 + n)) && decide (Char.ofNat (65 + n) ≤ '9')) = false := by
    cases hb : (decide ('0' ≤ Char.ofNat (65 + n)) && decide (Char.ofNat (65 + n) ≤ '9')) with
    | false => rfl
    | true => exact absurd hb hgt1
  have bf2 : (decide ('a' ≤ Char.ofNat (65 + n)) && decide (Char.ofNat (65 + n) ≤ 'f')) = false := by
    cases hb : (decide ('a' ≤ Char.ofNat (65 + n)) && decide (Char.ofNat (65 + n) ≤ 'f')) with
    | false => rfl
    | true => exact absurd hb hgt2
  have b1 : decide ('A' ≤ Char.ofNat (65 + n)) = true := decide_eq_true hle1
  have b2 : decide (Char.ofNat (65 + n) ≤ 'F') = true := decide_eq_true hle2
  simp only [hexVal?, hto, bf1, bf2, b1, b2]
  split <;> simp_all <;> omega

/-- `g` is not a hex digit. -/
theorem hexVal?_g : hexVal? 'g' = none := rfl

/-- Octal digits. -/
theorem octVal?_digit (n : Nat) (h : n < 8) :
    octVal? (Char.ofNat (48 + n)) = some n := by
  have hto : (Char.ofNat (48 + n)).toNat = 48 + n := Char_ofNat_toNat_small _ (by omega)
  have hle1 : '0' ≤ Char.ofNat (48 + n) := by
    have hle : Char.ofNat 48 ≤ Char.ofNat (48 + n) := by
      rw [Char_ofNat_le _ _ (by omega) (by omega)]; omega
    have h48 : (Char.ofNat 48 : Char) = '0' := by
      apply Char.ext; simp [Char_ofNat_toNat_small 48 (by omega)]
    rwa [h48] at hle
  have hle2 : Char.ofNat (48 + n) ≤ '7' := by
    have hle : Char.ofNat (48 + n) ≤ Char.ofNat 55 := by
      rw [Char_ofNat_le _ _ (by omega) (by omega)]; omega
    have h55 : (Char.ofNat 55 : Char) = '7' := by
      apply Char.ext; simp [Char_ofNat_toNat_small 55 (by omega)]
    rwa [h55] at hle
  have b1 : decide ('0' ≤ Char.ofNat (48 + n)) = true := decide_eq_true hle1
  have b2 : decide (Char.ofNat (48 + n) ≤ '7') = true := decide_eq_true hle2
  simp only [octVal?, hto, b1, b2]
  split <;> simp_all <;> omega

/-- `8` is not an octal digit. -/
theorem octVal?_8 : octVal? '8' = none := rfl

/-- `takeHex` consumes no digits from a non-hex head. -/
theorem takeHex_nonHex (max : Nat) (c : Char) (cs : List Char)
    (h : hexVal? c = none) :
    takeHex max (c :: cs) = (none, c :: cs) := by
  cases max with
  | zero => rfl
  | succ n => simp [takeHex, takeHexAux, h]

/-- One digit step of `takeHexAux` with no accumulator yet. -/
theorem takeHexAux_first (fuel : Nat) (c : Char) (cs : List Char)
    (v : Nat) (hv : hexVal? c = some v) :
    takeHexAux (fuel + 1) none 1 (c :: cs) = takeHexAux fuel (some v) 0 cs := by
  simp [takeHexAux, hv]

/-- One digit step of `takeHexAux` with an accumulator. -/
theorem takeHexAux_step (fuel : Nat) (a : Nat) (scale : Nat) (c : Char) (cs : List Char)
    (v : Nat) (hv : hexVal? c = some v) :
    takeHexAux (fuel + 1) (some a) scale (c :: cs) =
      takeHexAux fuel (some (a * 16 + v)) 0 cs := by
  simp [takeHexAux, hv]

/-- `takeHex` on a non-hex head returns `none` with the head kept. -/
theorem takeHexAux_nonHex (fuel : Nat) (acc : Option Nat) (scale : Nat)
    (c : Char) (cs : List Char) (h : hexVal? c = none) :
    takeHexAux (fuel + 1) acc scale (c :: cs) = (acc, c :: cs) := by
  simp [takeHexAux, h]

/-- `takeHex` with no fuel returns the accumulator. -/
theorem takeHexAux_zero (acc : Option Nat) (scale : Nat) (cs : List Char) :
    takeHexAux 0 acc scale cs = (acc, cs) := by
  cases cs <;> rfl

/-- `takeHex` with no input returns `none`. -/
theorem takeHex_nil (max : Nat) : takeHex max [] = (none, []) := by
  simp [takeHex, takeHexAux]

/-- `takeOctAux` one digit step with no accumulator yet. -/
theorem takeOctAux_first (fuel : Nat) (c : Char) (cs : List Char)
    (v : Nat) (hv : octVal? c = some v) :
    takeOctAux (fuel + 1) none 1 (c :: cs) = takeOctAux fuel (some v) 0 cs := by
  simp [takeOctAux, hv]

/-- `takeOctAux` one digit step with an accumulator. -/
theorem takeOctAux_step (fuel : Nat) (a : Nat) (scale : Nat) (c : Char) (cs : List Char)
    (v : Nat) (hv : octVal? c = some v) :
    takeOctAux (fuel + 1) (some a) scale (c :: cs) =
      takeOctAux fuel (some (a * 8 + v)) 0 cs := by
  simp [takeOctAux, hv]

/-- `takeHex` with two digits gives the two-digit value. -/
theorem takeHex_two (c d : Char) (v w : Nat)
    (hv : hexVal? c = some v) (hw : hexVal? d = some w) :
    takeHex 2 [c, d] = (some (v * 16 + w), []) := by
  simp [takeHex, takeHexAux, hv, hw]

/-- `takeOct` with three digits gives the three-digit value. -/
theorem takeOct_three (c d e : Char) (v w x : Nat)
    (hv : octVal? c = some v) (hw : octVal? d = some w) (hx : octVal? e = some x) :
    takeOct 3 [c, d, e] = (some (v * 64 + w * 8 + x), []) := by
  simp [takeOct, takeOctAux, hv, hw, hx]
  omega

/-! ## UTF-8 encoding -/

/-- ASCII code points are one byte. -/
theorem utf8Bytes?_ascii (n : Nat) (h : n < 128) :
    utf8Bytes? n = some [n.toUInt8] := by
  unfold utf8Bytes?
  rw [if_pos h]

/-- Two-byte code points. -/
theorem utf8Bytes?_two (n : Nat) (h1 : 128 ≤ n) (h2 : n < 2048) :
    utf8Bytes? n = some [192 + (n >>> 6) |>.toUInt8, 128 + (n &&& 63) |>.toUInt8] := by
  unfold utf8Bytes?
  rw [if_neg (by omega : ¬ n < 128), if_pos h2]

/-- Three-byte code points. -/
theorem utf8Bytes?_three (n : Nat) (h1 : 2048 ≤ n) (h2 : n < 65536) :
    utf8Bytes? n = some [224 + (n >>> 12) |>.toUInt8,
      128 + ((n >>> 6) &&& 63) |>.toUInt8, 128 + (n &&& 63) |>.toUInt8] := by
  unfold utf8Bytes?
  rw [if_neg (by omega : ¬ n < 128), if_neg (by omega : ¬ n < 2048), if_pos h2]

/-- Four-byte code points. -/
theorem utf8Bytes?_four (n : Nat) (h1 : 65536 ≤ n) (h2 : n < 1114112) :
    utf8Bytes? n = some [240 + (n >>> 18) |>.toUInt8,
      128 + ((n >>> 12) &&& 63) |>.toUInt8, 128 + ((n >>> 6) &&& 63) |>.toUInt8,
      128 + (n &&& 63) |>.toUInt8] := by
  unfold utf8Bytes?
  rw [if_neg (by omega : ¬ n < 128), if_neg (by omega : ¬ n < 2048),
    if_neg (by omega : ¬ n < 65536), if_pos h2]

/-- Code points outside the Unicode range have no encoding. -/
theorem utf8Bytes?_out (n : Nat) (h : 1114112 ≤ n) :
    utf8Bytes? n = none := by
  unfold utf8Bytes?
  rw [if_neg (by omega : ¬ n < 128), if_neg (by omega : ¬ n < 2048),
    if_neg (by omega : ¬ n < 65536), if_neg (by omega : ¬ n < 1114112)]

/-! ## Escape decoding -/

/-- `\n` decodes to a newline byte. -/
theorem echoDecodeEscape_n : echoDecodeEscape ['n', 'x'] = some ([10], ['x']) := rfl

/-- `\t` decodes to a tab byte. -/
theorem echoDecodeEscape_t : echoDecodeEscape ['t', 'x'] = some ([9], ['x']) := rfl

/-- `\\` decodes to a backslash byte. -/
theorem echoDecodeEscape_backslash :
    echoDecodeEscape ['\\', 'x'] = some ([92], ['x']) := rfl

/-- `\a`, `\b`, `\e`, `\f`, `\r` and `\v` decode to their control bytes. -/
theorem echoDecodeEscape_controls :
    echoDecodeEscape ['a'] = some ([7], []) ∧
      echoDecodeEscape ['b'] = some ([8], []) ∧
      echoDecodeEscape ['e'] = some ([27], []) ∧
      echoDecodeEscape ['f'] = some ([12], []) ∧
      echoDecodeEscape ['r'] = some ([13], []) ∧
      echoDecodeEscape ['v'] = some ([11], []) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A bare `\x` with no hex digit stays literal. -/
theorem echoDecodeEscape_x_bare : echoDecodeEscape ['x'] = none := rfl

/-- A bare `\u` with no hex digit stays literal. -/
theorem echoDecodeEscape_u_bare : echoDecodeEscape ['u'] = none := rfl

/-- `\0` alone decodes to a zero byte. -/
theorem echoDecodeEscape_0_bare : echoDecodeEscape ['0'] = some ([0], []) := rfl

/-- `\0` followed by a non-octal digit decodes to a zero byte and
keeps the digit. -/
theorem echoDecodeEscape_0_keep (c : Char) (h : octVal? c = none) :
    echoDecodeEscape ['0', c] = some ([0], [c]) := by
  simp only [echoDecodeEscape, takeOct, takeOctAux, h]

/-- `\x41` decodes to the byte `A`. -/
theorem echoDecodeEscape_x41 : echoDecodeEscape ['x', '4', '1'] = some ([65], []) := rfl

/-- `\x4` decodes to the single hex digit. -/
theorem echoDecodeEscape_x4 : echoDecodeEscape ['x', '4'] = some ([4], []) := rfl

/-- `\x` consumes at most two hex digits. -/
theorem echoDecodeEscape_x_max : echoDecodeEscape ['x', '4', '1', '2'] = some ([65], ['2']) := rfl

/-- `\u0041` decodes to the UTF-8 bytes of `A`. -/
theorem echoDecodeEscape_u0041 : echoDecodeEscape ['u', '0', '0', '4', '1'] = some ([65], []) := rfl

/-- `\u41` decodes to the two-byte UTF-8 form of code point 0x41. -/
theorem echoDecodeEscape_u_short :
    echoDecodeEscape ['u', '4', '1'] = some ([65], []) := rfl

/-- `\U00000041` decodes to the UTF-8 bytes of `A`. -/
theorem echoDecodeEscape_U00000041 :
    echoDecodeEscape ['U', '0', '0', '0', '0', '0', '0', '4', '1'] = some ([65], []) := rfl

/-- An out-of-range `\U` decodes to nothing, so the escape stays
literal in the operand. -/
theorem echoDecodeEscape_U_out :
    echoDecodeEscape ['U', '1', '1', '1', '1', '1', '2', '0', '0'] = none := rfl

/-- A non-escape letter decodes to nothing. -/
theorem echoDecodeEscape_q : echoDecodeEscape ['q', 'x'] = none := rfl

/-- `\0` followed by three octal digits decodes to that byte. -/
theorem echoDecodeEscape_0_octal :
    echoDecodeEscape ['0', '1', '0', '1'] = some ([65], []) := rfl

/-- `\0` consumes at most three octal digits. -/
theorem echoDecodeEscape_0_max :
    echoDecodeEscape ['0', '1', '0', '1', '2'] = some ([65], ['2']) := rfl

/-- `\0` values truncate at 255. -/
theorem echoDecodeEscape_0_trunc :
    echoDecodeEscape ['0', '7', '7', '7'] = some ([255], []) := rfl

/-! ## Operand decoding -/

/-- With escapes off, an operand is verbatim. -/
theorem echoOperandBytes_off (s : String) :
    echoOperandBytes false s = some s.toUTF8.toList := rfl

/-- With escapes off, `\c` does not stop output. -/
theorem echoOperandBytes_off_c : echoOperandBytes false "\\c" = some [92, 99] := by
  unfold echoOperandBytes
  decide +kernel

/-- An empty operand decodes to no bytes. -/
theorem echoOperandBytes_empty : echoOperandBytes true "" = some [] := by
  unfold echoOperandBytes
  decide +kernel

/-- A plain operand decodes to its bytes. -/
theorem echoOperandBytes_plain : echoOperandBytes true "hi" = some [104, 105] := by
  unfold echoOperandBytes
  decide +kernel

/-- `\c` stops decoding of the operand. -/
theorem echoDecodeEscapes_c : echoDecodeEscapes ['\\', 'c', 'x'] = none := rfl

/-- The prefix before `\c` is kept. -/
theorem echoOperandPrefix_c : echoOperandPrefix true "a\\cb" = [97] := by
  unfold echoOperandPrefix
  decide +kernel

/-- The prefix before `\c` in an operand with escapes off is the
whole operand. -/
theorem echoOperandPrefix_off : echoOperandPrefix false "a\\cb" = [97, 92, 99, 98] := by
  unfold echoOperandPrefix
  decide +kernel

/-- A decoded escape contributes its bytes to the prefix. -/
theorem echoOperandPrefix_escape : echoOperandPrefix true "a\\tb" = [97, 9, 98] := by
  unfold echoOperandPrefix
  decide +kernel

/-- An operand that decodes fully is not stopped. -/
theorem echoOperandFull_ok : echoOperandFull true "hi" = ([104, 105], false) := by
  unfold echoOperandFull
  decide +kernel

/-- An operand hitting `\c` is stopped with its prefix. -/
theorem echoOperandFull_stopped : echoOperandFull true "a\\cb" = ([97], true) := by
  unfold echoOperandFull
  decide +kernel

/-! ## Whole output -/

/-- No operands writes just the newline. -/
theorem echoOutput_nil : echoOutput {} [] = ([10], false) := by
  unfold echoOutput
  decide +kernel

/-- No operands with `-n` writes nothing. -/
theorem echoOutput_nil_n : echoOutput { newline := false } [] = ([], false) := by
  unfold echoOutput
  decide +kernel

/-- One operand is followed by the newline. -/
theorem echoOutput_one : echoOutput {} ["hi"] = ([104, 105, 10], false) := by
  unfold echoOutput
  decide +kernel

/-- Operands are joined by a single space. -/
theorem echoOutput_two :
    echoOutput {} ["a", "b"] = ([97, 32, 98, 10], false) := by
  unfold echoOutput
  decide +kernel

/-- `-n` drops the newline but keeps the join. -/
theorem echoOutput_two_n :
    echoOutput { newline := false } ["a", "b"] = ([97, 32, 98], false) := by
  unfold echoOutput
  decide +kernel

/-- `\c` drops later operands and the newline. -/
theorem echoOutput_c : echoOutput { escapes := true } ["a\\cb", "d"] = ([97], true) := by
  unfold echoOutput
  decide +kernel

/-- `\c` in a later operand keeps the earlier operands and the
joining space. -/
theorem echoOutput_c_later :
    echoOutput { escapes := true } ["a", "b\\c"] = ([97, 32, 98], true) := by
  unfold echoOutput
  decide +kernel

/-- An empty operand still joins with spaces. -/
theorem echoOutput_empty : echoOutput {} ["", ""] = ([32, 10], false) := by
  unfold echoOutput
  decide +kernel

/-! ## `runEcho` -/

/-- An empty output writes nothing and reports `0`, whatever the
world. -/
theorem runEcho_empty (w : World) : runEcho w ["-n"] = some (0, w) := rfl

/-- A failed write reports `1` with the world unchanged. -/
theorem runEcho_error {w w' : World} {e : Errno}
    (h : w.syscall (.write 1 [104, 105, 10]) = (.error e, w')) :
    runEcho w ["hi"] = some (1, w) := by
  have hsplit : echoSplit ["hi"] = ({}, ["hi"]) := by
    unfold echoSplit
    decide +kernel
  have hout : echoOutput {} ["hi"] = ([104, 105, 10], false) := by
    unfold echoOutput
    decide +kernel
  unfold runEcho
  rw [hsplit]
  simp only []
  rw [hout, h]
  split
  · next h1 => exact absurd h1 (by decide)
  · rfl

/-- A successful write reports `0` with the world the write
produced. -/
theorem runEcho_ok {w w' : World}
    (h : w.syscall (.write 1 [104, 105, 10]) = (.ok (.okNat 3), w')) :
    runEcho w ["hi"] = some (0, w') := by
  have hsplit : echoSplit ["hi"] = ({}, ["hi"]) := by
    unfold echoSplit
    decide +kernel
  have hout : echoOutput {} ["hi"] = ([104, 105, 10], false) := by
    unfold echoOutput
    decide +kernel
  unfold runEcho
  rw [hsplit]
  simp only []
  rw [hout, h]
  split
  · next h1 => exact absurd h1 (by decide)
  · rfl

/-- A short write reports `1` with the world unchanged. -/
theorem runEcho_short {w w' : World} {n : Nat} (hn : n ≠ 3)
    (h : w.syscall (.write 1 [104, 105, 10]) = (.ok (.okNat n), w')) :
    runEcho w ["hi"] = some (1, w) := by
  have hsplit : echoSplit ["hi"] = ({}, ["hi"]) := by
    unfold echoSplit
    decide +kernel
  have hout : echoOutput {} ["hi"] = ([104, 105, 10], false) := by
    unfold echoOutput
    decide +kernel
  unfold runEcho
  rw [hsplit]
  simp only []
  rw [hout, h]
  simp [hn]

/-- A blocked write fails closed. -/
theorem runEcho_blocked {w w' : World}
    (h : w.syscall (.write 1 [104, 105, 10]) = (.blocked, w')) :
    runEcho w ["hi"] = none := by
  have hsplit : echoSplit ["hi"] = ({}, ["hi"]) := by
    unfold echoSplit
    decide +kernel
  have hout : echoOutput {} ["hi"] = ([104, 105, 10], false) := by
    unfold echoOutput
    decide +kernel
  unfold runEcho
  rw [hsplit]
  simp only []
  rw [hout, h]
  rfl

/-- The default world has descriptor `1` closed, so `echo hi`
reports `1` and keeps the world. -/
theorem runEcho_default : runEcho ({} : World) ["hi"] = some (1, ({} : World)) := by
  have hsplit : echoSplit ["hi"] = ({}, ["hi"]) := by
    unfold echoSplit
    decide +kernel
  have hout : echoOutput {} ["hi"] = ([104, 105, 10], false) := by
    unfold echoOutput
    decide +kernel
  unfold runEcho
  rw [hsplit]
  simp only []
  rw [hout]
  have hsys : (({} : World)).syscall (.write 1 [104, 105, 10]) =
      (.error Errno.EBADF, ({} : World)) := by
    decide +kernel
  rw [hsys]
  split
  · next h1 => exact absurd h1 (by decide)
  · rfl

end BashLean.Semantics
