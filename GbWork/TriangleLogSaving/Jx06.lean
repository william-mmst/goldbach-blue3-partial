import Mathlib

/-!
# Preliminary reductions for JX06

JX06 asks whether a robust family of 175 cuts on 171 points can contain two
cell-disjoint partitions of `D` into at least three cells each.

This file records the unconditional reductions used in the notes:

* recovery is monotone under adding more cuts (not under deleting cuts);
* a partition of a finite set gives one linear relation between its cell
  sign rows and the all-ones row;
* two disjoint-cell partitions therefore produce an explicit dependence
  among their sign rows.

The remaining combinatorial step (excluding the possible star incidence
patterns using the full `n+4` robustness, not merely pairwise
compatibility) is not formalized here.
-/

open Finset

noncomputable section

namespace Jx06

abbrev Row := Finset ℕ
abbrev Family := Finset Row
abbrev Vec := ℕ → ℝ

def signed (D U : Finset ℕ) (z : Vec) : ℝ :=
  ∑ x ∈ D, if x ∈ U then -z x else z x

def good (D : Finset ℕ) (w : Vec) : Prop :=
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card

def recovers (D : Finset ℕ) (H : Family) : Prop :=
  ∀ w v : Vec, good D w → good D v →
    (∀ U ∈ H, (signed D U w) ^ 2 = (signed D U v) ^ 2) →
    ∀ x ∈ D, w x = v x

def robust (D : Finset ℕ) (H : Family) : Prop :=
  ∀ E ∈ H, recovers D (H.erase E)

/-- Two cuts are compatible if some one of their four Venn regions is empty. -/
def miss (D : Finset ℕ) (U V : Finset ℕ) : Prop :=
  ∃ b c : Prop, ∀ x ∈ D, (x ∈ U ↔ b) → ¬ (x ∈ V ↔ c)

def Compat (D : Finset ℕ) (H : Family) : Prop :=
  ∀ U ∈ H, ∀ V ∈ H, miss D U V

lemma signed_add (D U : Finset ℕ) (a b : Vec) :
    signed D U (fun x => a x + b x) = signed D U a + signed D U b := by
  unfold signed
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> ring

/-- Recovery is monotone under adding cuts. -/
lemma recovers_of_subset {D : Finset ℕ} {H H' : Family} (hsub : H' ⊆ H)
    (hrec : recovers D H') : recovers D H := by
  intro w v hw hv heq
  exact hrec w v hw hv (fun U hU => heq U (hsub hU))

/-- A direct restatement of robustness: deleting any selected cut leaves a
recovering family. -/
lemma robust_erase_recover {D : Finset ℕ} {H : Family} (hrob : robust D H)
    {E : Row} (hE : E ∈ H) : recovers D (H.erase E) := hrob E hE

/-- A partition predicate expressed by unique membership. -/
def IsPartition (D : Finset ℕ) (P : Family) : Prop :=
  (∀ U ∈ P, U ⊆ D) ∧
    (∀ x ∈ D, ∃! U, U ∈ P ∧ x ∈ U)

lemma sum_partition_sign (D : Finset ℕ) (P : Family) (z : Vec)
    (hpart : IsPartition D P) :
    (∑ U ∈ P, signed D U z) =
      ((P.card : ℝ) - 2) * ∑ x ∈ D, z x := by
  unfold signed
  rw [Finset.sum_comm]
  calc
    ∑ x ∈ D, ∑ U ∈ P, (if x ∈ U then -z x else z x)
        = ∑ x ∈ D, ((P.card : ℝ) - 2) * z x := by
          apply Finset.sum_congr rfl
          intro x hx
          obtain ⟨U0, hU0, huniq⟩ := hpart.2 x hx
          have hval : (∑ U ∈ P, (if x ∈ U then -z x else z x)) =
              (-z x) + ∑ U ∈ P.erase U0, z x := by
            rw [← Finset.add_sum_erase P (f := fun U => if x ∈ U then -z x else z x) hU0.1]
            have hfirst : (if x ∈ U0 then -z x else z x) = -z x := by
              simp [hU0.2]
            rw [hfirst]
            congr 1
            apply Finset.sum_congr rfl
            intro U hU
            have hne : U ≠ U0 := (Finset.mem_erase.mp hU).1
            have hxnot : x ∉ U := by
              intro hxU
              exact hne (huniq U ⟨(Finset.mem_erase.mp hU).2, hxU⟩)
            exact if_neg hxnot
          rw [hval]
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcarderase : (P.erase U0).card = P.card - 1 := by
            exact Finset.card_erase_of_mem hU0.1
          have hcardpos : 1 ≤ P.card := Finset.card_pos.mpr ⟨U0, hU0.1⟩
          rw [hcarderase]
          have hcast : ((P.card - 1 : ℕ) : ℝ) = (P.card : ℝ) - 1 := by
            rw [Nat.cast_sub hcardpos]
            norm_num
          rw [hcast]
          ring
    _ = ((P.card : ℝ) - 2) * ∑ x ∈ D, z x := by
          rw [Finset.mul_sum]

/-- Two partitions of the same finite set give a linear dependence among
their cell sign rows. -/
theorem partition_relation (D : Finset ℕ) (P Q : Family) (z : Vec)
    (hP : IsPartition D P) (hQ : IsPartition D Q) :
    ((Q.card : ℝ) - 2) * (∑ U ∈ P, signed D U z) =
      ((P.card : ℝ) - 2) * (∑ V ∈ Q, signed D V z) := by
  rw [sum_partition_sign D P z hP, sum_partition_sign D Q z hQ]
  ring

end Jx06
