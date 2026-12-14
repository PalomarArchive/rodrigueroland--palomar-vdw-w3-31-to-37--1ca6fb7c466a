module

public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Data.Nat.Lattice
public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Tactic.Common
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Certificate formalization for a lower bound on the van der Waerden number `W(3, 33)`.
The finite-existence and certificate bridge below are adapted from Dominic
Dabish's Apache-2.0 Green14 proofs, revision 013a0f04de0057d2bd1034c7cc4caf10ac8dc2cf of
https://github.com/DomTheDeveloper/formal-conjectures. Credit: @Deldor14. -/

open Set
open scoped Classical

/- The definitions below match those of the `formal-conjectures` repository
(`FormalConjectures/GreensOpenProblems/14.lean`, namespace `Green14`, and
`FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`); `Challenge.lean` carries the same
definitions for the Comparator check. -/

variable {α : Type*} [AddCommMonoid α]

/-- `s` is the arithmetic progression of length `l` with first term `a` and difference `d`. -/
def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

/-- `s` is an arithmetic progression of length `l`, for some first term and difference. -/
def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

namespace Green14

/-- `N` is in this set if every 2-colouring of `{1, ..., N}` has a colour-`0` AP of length `k` or a
colour-`1` AP of length `r`. -/
def mixedMonoAPGuaranteeSet (k r : ℕ) : Set ℕ :=
  { N | ∀ coloring : Icc 1 N → Fin 2,
    (∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength k ∧ ∀ x ∈ s, coloring x = 0) ∨
    (∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength r ∧ ∀ x ∈ s, coloring x = 1) }

/-- The least `N` in `mixedMonoAPGuaranteeSet k r`. -/
noncomputable def W (k r : ℕ) : ℕ := sInf (mixedMonoAPGuaranteeSet k r)

end Green14


namespace Green14

/-- For positive progression lengths, some finite interval forces either a
color-0 progression of length `k` or a color-1 progression of length `r`.

This is deliberately only an existence theorem; its bound is the enormous
Hales--Jewett bound and is not intended for computation. -/
theorem nonempty (k r : ℕ) :
    (mixedMonoAPGuaranteeSet k r).Nonempty := by
  let m := max k r
  obtain ⟨ι,instι,hι⟩ :=
    Combinatorics.Line.exists_mono_in_high_dimension (Fin m) (Fin 2)
  let _ : Fintype ι := instι
  let N := Fintype.card ι*(m-1)+1
  let wordPoint (v : ι → Fin m) : Icc 1 N :=
    ⟨1+∑ i, (v i : ℕ), by
      have bound : ∑ i, (v i : ℕ) ≤ ∑ _i : ι, (m-1) :=
        Finset.sum_le_sum fun i _ => Nat.le_pred_of_lt (v i).isLt
      rw [show (∑ _i : ι, (m-1)) = Fintype.card ι*(m-1) by simp] at bound
      dsimp [N]
      constructor <;> omega⟩
  refine ⟨N, fun coloring => ?_⟩
  obtain ⟨line,color,mono⟩ := hι (fun v => coloring (wordPoint v))
  let d : ℕ := ∑ i, if line.idxFun i=none then 1 else 0
  let b : ℕ := ∑ i, ((line.idxFun i).map Fin.val).getD 0
  have pos : 0<d := by
    obtain ⟨i,hi⟩ := line.proper
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,Finset.mem_univ _,by simp [hi]⟩
  have linear (x : Fin m) : ∑ i, (line x i : ℕ) = b+(x:ℕ)*d := by
    dsimp only [b,d]
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases h : line.idxFun i <;> simp [Combinatorics.Line.coe_apply,h]
  have build (q : ℕ) (hq : q ≤ m) : ∃ s : Finset (Icc 1 N),
      ({(z : ℕ) | z ∈ s}).IsAPOfLength q ∧ ∀ z ∈ s, coloring z=color := by
    let point (i : Fin q) := wordPoint (line (Fin.castLE hq i))
    let value (i : Fin q) := 1+b+i.val*d
    have val (i : Fin q) : (point i : ℕ)=value i := by
      change 1+(∑ j, (line (Fin.castLE hq i) j : ℕ))=1+b+i.val*d
      rw [linear]
      simp [Nat.add_assoc]
    have inj : Function.Injective value := by
      intro i j hij
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right pos (by simpa [value] using hij))
    let s := Finset.univ.image point
    have es : ({(z : ℕ) | z ∈ s} : Set ℕ)=Set.range value := by
      ext z
      simp [s, ← val, Set.mem_range]
    refine ⟨s,?_,?_⟩
    · rw [es]
      refine ⟨1+b,d,?_,?_⟩
      · rw [ENat.card_coe_set_eq,←Set.image_univ,inj.encard_image]
        simp
      · ext z
        constructor
        · rintro ⟨i,rfl⟩
          exact ⟨i.val,by exact_mod_cast i.isLt,by simp [value]⟩
        · rintro ⟨i,hi,rfl⟩
          exact ⟨⟨i,by exact_mod_cast hi⟩,by simp [value]⟩
    · intro z hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      exact mono (Fin.castLE hq i)
  fin_cases color
  · exact Or.inl (build k (le_max_left k r))
  · exact Or.inr (build r (le_max_right k r))



/-- Bit i of starts m d j records that i through i+j*d all belong to m. -/
def starts (m d : ℕ) : ℕ → ℕ
  | 0 => m
  | j+1 => starts m d j &&& (m >>> ((j+1)*d))

theorem start_bit {m d a j : ℕ} (h : ∀ i ≤ j, m.testBit (a + i*d)) :
    (starts m d j).testBit a := by
  induction j with
  | zero => simpa [starts] using h 0 le_rfl
  | succ j ih =>
    simp only [starts, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
    exact ⟨ih fun i hi => h i (by omega), by simpa [Nat.add_comm] using h (j+1) le_rfl⟩

def clear (N k m : ℕ) : Bool :=
  (List.range ((N-1)/(k-1))).all fun d => starts m (d+1) (k-1) == 0

/-- If every progression of length `k` in `{0, ..., N-1}` misses the bits of `m`, then no
progression of length `k` in `{1, ..., M}`, `M ≤ N`, has color `c` when color `c` lies inside `m`. -/
theorem noAP {M N k m : ℕ} {f : ℕ → Fin 2} {c : Fin 2} (hMN : M ≤ N) (hk : 2 ≤ k)
    (hc : clear N k m) (hm : ∀ i < N, f i = c → m.testBit i) :
    ¬ ∃ s : Finset (Icc 1 M), {(x : ℕ) | x ∈ s}.IsAPOfLength k ∧ ∀ x ∈ s, f (x - 1) = c := by
  rintro ⟨s, ⟨a, d, h1, h2⟩, hs⟩
  have mem (i) (hi : i < k) : ∃ x ∈ s, (x : ℕ) = a + i * d := by
    simpa using h2.ge ⟨i, by exact_mod_cast hi, rfl⟩
  obtain ⟨x, y, hx, hy, hxy⟩ := one_lt_encard_iff.1
    (by rw [← ENat.card_coe_set_eq, h1]; exact_mod_cast hk)
  rw [h2] at hx hy
  obtain ⟨i, -, rfl⟩ := hx
  obtain ⟨j, -, rfl⟩ := hy
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => hxy (by simp [h])
  obtain ⟨x, -, e0⟩ := mem 0 (by omega)
  obtain ⟨y, -, el⟩ := mem (k-1) (by omega)
  have := x.2.1
  have := y.2.2
  have := start_bit (m := m) (a := a-1) (j := k-1) (d := d) fun i hi => by
    obtain ⟨x, hx, e⟩ := mem i (by omega)
    have := x.2.2
    have := Nat.mul_le_mul_right d hi
    exact hm _ (by omega) (by convert hs x hx using 2; omega)
  have hle := (Nat.le_div_iff_mul_le (show 0 < k-1 by omega)).2
    (show d*(k-1) ≤ N-1 by rw [Nat.mul_comm]; omega)
  have hz := List.all_eq_true.1 hc (d-1) (List.mem_range.2 (by omega))
  simp [Nat.sub_add_cancel hd] at hz
  simp [hz] at this

end Green14



namespace Green14.Cert_31_954
/-- Bit `i` is set iff `i + 1` has colour 0 (Red, avoiding 3-APs). -/
def red : ℕ := 0x8800210004000300000080004001800242000000100400201000200028850000004000080080202140065100000002004000018000420004001600000400a00000080001000044282800002040000010010a001088081000104200000c000200000400218000200100001800000400880001000
def f (i : ℕ) : Fin 2 := if red.testBit i then 0 else 1
end Green14.Cert_31_954

open Green14 Green14.Cert_31_954 in
theorem Green14.W_3_31_gt_954_aux : W 3 31 > 954 := by
  have : 955 ≤ W 3 31 :=
    le_csInf (nonempty 3 31) fun M hM => not_lt.1 fun hM' => by
      rcases hM fun x => f (x - 1) with h | h
      · exact noAP (N := 954) (m := red) (by omega) (by decide) (by decide +kernel)
          (fun i _ h => by simpa [f] using h) h
      · exact noAP (N := 954) (m := (2^954-1) ^^^ red) (by omega) (by decide) (by decide +kernel)
          (fun i hi h => by simpa [f, Nat.testBit_xor, hi] using h) h
  omega

namespace Green14.Cert_32_1014
/-- Bit `i` is set iff `i + 1` has colour 0 (Red, avoiding 3-APs). -/
def red : ℕ := 0x5000000082000020100000240090000000800100080400200040016140004002000000804040011000800008a200040000101000022004000018440000004000210000000b02000000100000840000800c000614004510808000288480001000002000820040400000010200120800000010000280040200100004000000
def f (i : ℕ) : Fin 2 := if red.testBit i then 0 else 1
end Green14.Cert_32_1014

open Green14 Green14.Cert_32_1014 in
theorem Green14.W_3_32_gt_1014_aux : W 3 32 > 1014 := by
  have : 1015 ≤ W 3 32 :=
    le_csInf (nonempty 3 32) fun M hM => not_lt.1 fun hM' => by
      rcases hM fun x => f (x - 1) with h | h
      · exact noAP (N := 1014) (m := red) (by omega) (by decide) (by decide +kernel)
          (fun i _ h => by simpa [f] using h) h
      · exact noAP (N := 1014) (m := (2^1014-1) ^^^ red) (by omega) (by decide) (by decide +kernel)
          (fun i hi h => by simpa [f, Nat.testBit_xor, hi] using h) h
  omega

namespace Green14.Cert_33_1088
/-- Bit `i` is set iff `i + 1` has colour 0 (Red, avoiding 3-APs). -/
def red : ℕ := 0x80000004090800000008001000420220000002100c000040006000800040000030008000008110800408080200004001200100022000020a014400004000000284000000100000800001210000010000860020080030000040000008181100000010026000020412001010000800a00010000005088000000041100040c02000001000400010
def f (i : ℕ) : Fin 2 := if red.testBit i then 0 else 1
end Green14.Cert_33_1088

open Green14 Green14.Cert_33_1088 in
theorem Green14.W_3_33_gt_1088_aux : W 3 33 > 1088 := by
  have : 1089 ≤ W 3 33 :=
    le_csInf (nonempty 3 33) fun M hM => not_lt.1 fun hM' => by
      rcases hM fun x => f (x - 1) with h | h
      · exact noAP (N := 1088) (m := red) (by omega) (by decide) (by decide +kernel)
          (fun i _ h => by simpa [f] using h) h
      · exact noAP (N := 1088) (m := (2^1088-1) ^^^ red) (by omega) (by decide) (by decide +kernel)
          (fun i hi h => by simpa [f, Nat.testBit_xor, hi] using h) h
  omega

namespace Green14.Cert_34_1150
/-- Bit `i` is set iff `i + 1` has colour 0 (Red, avoiding 3-APs). -/
def red : ℕ := 0x6000080000800040001002400008000014000100b0000320000100190408000000206000001008000002804010010040000008a206040000002000030000040000000c280000010000021001000000084040008002000000a204100001100020002000000018000428000001600006400800003288100000044000000800020400040020000100018000010000
def f (i : ℕ) : Fin 2 := if red.testBit i then 0 else 1
end Green14.Cert_34_1150

open Green14 Green14.Cert_34_1150 in
theorem Green14.W_3_34_gt_1150_aux : W 3 34 > 1150 := by
  have : 1151 ≤ W 3 34 :=
    le_csInf (nonempty 3 34) fun M hM => not_lt.1 fun hM' => by
      rcases hM fun x => f (x - 1) with h | h
      · exact noAP (N := 1150) (m := red) (by omega) (by decide) (by decide +kernel)
          (fun i _ h => by simpa [f] using h) h
      · exact noAP (N := 1150) (m := (2^1150-1) ^^^ red) (by omega) (by decide) (by decide +kernel)
          (fun i hi h => by simpa [f, Nat.testBit_xor, hi] using h) h
  omega

namespace Green14.Cert_35_1212
/-- Bit `i` is set iff `i + 1` has colour 0 (Red, avoiding 3-APs). -/
def red : ℕ := 0x10040a00000020000400000080200000140001000400c0000028042040100001000002418000000a04c0000200000400028020200010190000040000080000004000004021000003400000044008000000802000011000100008040880000000c0080225002000010022000001001010001a04008020002200000480100008000101004080080000240000400040020000000100000010
def f (i : ℕ) : Fin 2 := if red.testBit i then 0 else 1
end Green14.Cert_35_1212

open Green14 Green14.Cert_35_1212 in
theorem Green14.W_3_35_gt_1212_aux : W 3 35 > 1212 := by
  have : 1213 ≤ W 3 35 :=
    le_csInf (nonempty 3 35) fun M hM => not_lt.1 fun hM' => by
      rcases hM fun x => f (x - 1) with h | h
      · exact noAP (N := 1212) (m := red) (by omega) (by decide) (by decide +kernel)
          (fun i _ h => by simpa [f] using h) h
      · exact noAP (N := 1212) (m := (2^1212-1) ^^^ red) (by omega) (by decide) (by decide +kernel)
          (fun i hi h => by simpa [f, Nat.testBit_xor, hi] using h) h
  omega

namespace Green14.Cert_36_1267
/-- Bit `i` is set iff `i + 1` has colour 0 (Red, avoiding 3-APs). -/
def red : ℕ := 0x200000003000000100800401040000004020404000100a02001008400001000002000800040000010090200320018100010400200042000140000001000002884800008040000008000010000000a020000005040018000000008020600002510202001280080000004040800020100000010000000220040500110008080000002100044001000000080000008400020000001010002000800000
def f (i : ℕ) : Fin 2 := if red.testBit i then 0 else 1
end Green14.Cert_36_1267

open Green14 Green14.Cert_36_1267 in
theorem Green14.W_3_36_gt_1267_aux : W 3 36 > 1267 := by
  have : 1268 ≤ W 3 36 :=
    le_csInf (nonempty 3 36) fun M hM => not_lt.1 fun hM' => by
      rcases hM fun x => f (x - 1) with h | h
      · exact noAP (N := 1267) (m := red) (by omega) (by decide) (by decide +kernel)
          (fun i _ h => by simpa [f] using h) h
      · exact noAP (N := 1267) (m := (2^1267-1) ^^^ red) (by omega) (by decide) (by decide +kernel)
          (fun i hi h => by simpa [f, Nat.testBit_xor, hi] using h) h
  omega

namespace Green14.Cert_37_1341
/-- Bit `i` is set iff `i + 1` has colour 0 (Red, avoiding 3-APs). -/
def red : ℕ := 0x4000048000000020010500000000080040004100040108080020080810000002028000001620000010300001080000001040000000c8000000020001020020004000010400408000000200002510800001280100000004002000082001000040000200008840400000008200000014000020008020022001000019000000004200010000400108002000001002040080800820000000180020200110000100004020000080
def f (i : ℕ) : Fin 2 := if red.testBit i then 0 else 1
end Green14.Cert_37_1341

open Green14 Green14.Cert_37_1341 in
theorem Green14.W_3_37_gt_1341_aux : W 3 37 > 1341 := by
  have : 1342 ≤ W 3 37 :=
    le_csInf (nonempty 3 37) fun M hM => not_lt.1 fun hM' => by
      rcases hM fun x => f (x - 1) with h | h
      · exact noAP (N := 1341) (m := red) (by omega) (by decide) (by decide +kernel)
          (fun i _ h => by simpa [f] using h) h
      · exact noAP (N := 1341) (m := (2^1341-1) ^^^ red) (by omega) (by decide) (by decide +kernel)
          (fun i hi h => by simpa [f, Nat.testBit_xor, hi] using h) h
  omega

