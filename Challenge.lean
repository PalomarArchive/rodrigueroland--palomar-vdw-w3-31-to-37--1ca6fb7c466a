module

public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Data.Nat.Lattice

@[expose] public section

/-!
# New lower bounds for van der Waerden numbers `W(3, t)` for `31 ≤ t ≤ 37`

Matches the definitions of `google-deepmind/formal-conjectures`
(`FormalConjectures/GreensOpenProblems/14.lean`, namespace `Green14`).
-/

variable {α : Type*} [AddCommMonoid α]

def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

open Set

namespace Green14

def mixedMonoAPGuaranteeSet (k r : ℕ) : Set ℕ :=
  { N | ∀ coloring : Icc 1 N → Fin 2,
    (∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength k ∧ ∀ x ∈ s, coloring x = 0) ∨
    (∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength r ∧ ∀ x ∈ s, coloring x = 1) }

noncomputable def W (k r : ℕ) : ℕ := sInf (mixedMonoAPGuaranteeSet k r)

theorem W_3_31_gt_954 : W 3 31 > 954 := by sorry
theorem W_3_32_gt_1014 : W 3 32 > 1014 := by sorry
theorem W_3_33_gt_1088 : W 3 33 > 1088 := by sorry
theorem W_3_34_gt_1150 : W 3 34 > 1150 := by sorry
theorem W_3_35_gt_1212 : W 3 35 > 1212 := by sorry
theorem W_3_36_gt_1267 : W 3 36 > 1267 := by sorry
theorem W_3_37_gt_1341 : W 3 37 > 1341 := by sorry

end Green14
