import QG.Scalar.Fields.Newton.Profiles.NewtonColourMask
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! The finite correction between two physical count-cut carrier sums. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering
open Scattering.RadialRegistration (base)

set_option autoImplicit false

/-- When the retained shells eventually differ only by a two-sided carrier
mask, a single finite correction accounts for the difference on every
right count cutoff. -/
theorem newton_colour_carrier_sum (c : Constants) (P : Op completedHilbert)
    (hP : NewtonColourMask c P) (S T A G : ℕ → Op completedHilbert)
    (keep : ℕ → Prop) [DecidablePred keep] :
    let N (n : ℕ) : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
    (∀ n, HasSum (fun i => if keep i then S i * N n else 0) (A n)) →
    (∀ n, HasSum (fun i => if keep i then T i * N n else 0) (G n)) →
    (∀ᶠ i : ℕ in atTop, T i = P * S i * P) →
    ∃ F : Op completedHilbert, ∀ n, G n = P * A n * P + F * N n := by
  intro N hA hG hLate
  obtain ⟨k, hk⟩ := eventually_atTop.mp hLate
  let d (i : ℕ) := if keep i then T i - P * S i * P else 0
  refine ⟨∑ i ∈ Finset.range k, d i, ?_⟩
  intro n
  have hComm : Commute P (N n) := hP.number measurableSet_Iic
  have hMasked : HasSum (fun i => if keep i then (P * S i * P) * N n else 0) (P * A n * P) := by
    refine (((hA n).mul_left P).mul_right P).congr_fun fun i => ?_
    change (if keep i then (P * S i * P) * N n else 0) =
      P * (if keep i then S i * N n else 0) * P
    by_cases hi : keep i
    · simp only [ite_eq_left hi, mul_assoc, hComm.eq]
    · simp only [ite_eq_right hi, mul_zero, zero_mul]
  have hDiff : HasSum (fun i => d i * N n) (G n - P * A n * P) := by
    refine ((hG n).sub hMasked).congr_fun fun i => ?_
    change d i * N n =
      (if keep i then T i * N n else 0) - (if keep i then (P * S i * P) * N n else 0)
    by_cases hi : keep i
    · simp only [d, ite_eq_left hi, sub_mul]
    · simp only [d, ite_eq_right hi, zero_mul, sub_self]
  have hFinite : HasSum (fun i => d i * N n) ((∑ i ∈ Finset.range k, d i) * N n) := by
    rw [Finset.sum_mul]
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    have hi' := hk i (Nat.le_of_not_gt fun h => hi (Finset.mem_range.mpr h))
    simp only [d, hi', sub_self, ite_self, zero_mul]
  exact (sub_eq_iff_eq_add.mp (hDiff.unique hFinite)).trans (add_comm _ _)

end QG.Scalar.Fields
