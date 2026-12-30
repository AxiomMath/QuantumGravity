import QG.Scalar.Integration.SlowRows.RegisteredSlowMixedLegs
import QG.Scalar.Integration.SlowRows.RegisteredSlowActiveCounts

/-! The occupied mixed form on two adjacent sharp annular counts. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Removal Fields Fields.OccupiedSandwich
open Scattering.RadialRegistration (base)
open private cubicMixedSplitter from QG.Scalar.Fields.Occupation.OccupiedMixedRow
open private mixedAnnularIn mixedAnnularOut mixedAnnularIn_norm mixedAnnularOut_norm mixedAnnular_pair
  from QG.Scalar.Integration.SlowRows.RegisteredSlowMixedLegs

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

/-- The annular count prices the two outgoing legs and the single incoming
leg of a mixed spin block, with the norm of the original splitter. -/
theorem slow_mixed_form (c : Constants) {ann : Set Space3} (ha : MeasurableSet ann)
    (cut : ShearCut) (j m M : ℕ) (a : Spins 3)
    (hAnn : ∀ q : Space3 × Space3, cubicLabMixed c cut j (cubicMixedPlane q) a ≠ 0 →
      q.1 ∈ ann ∧ q.2 ∈ ann ∧ q.1+q.2 ∈ ann)
    (u v : (base c).H.E)
    (hu : ((relativeEntry_countBandNumber ann ha).spectral completedSectors).P
      {((M+1 : ℕ) : ℝ)} u = u)
    (hv : ((relativeEntry_countBandNumber ann ha).spectral completedSectors).P {(M : ℝ)} v = v) :
    ‖⟪u, cubicMixedSpinBlock (base c).F c cut j m a v⟫_ℂ‖ ≤
      ‖cubicMixedSplitter c cut j m a‖ * ((M : ℝ)+1) * Real.sqrt M *
        (‖hardFockColumn (base c).F (2+m) u‖ * ‖hardFockColumn (base c).F (1+m) v‖) := by
  let F := (base c).F
  let V := hardFockColumn F (1+m) v
  let U := hardFockColumn F (2+m) u
  let L := mixedAnnularOut F ha m ![a 0, a 1] u
  let R := mixedAnnularIn F ha m (a 2) v
  let K := cubicMixedSplitter c cut j m a
  have hL : ‖L‖ ≤ ((M : ℝ)+1) * ‖U‖ := by
    refine (mixedAnnularOut_norm F ha m ![a 0, a 1] u).trans ?_
    apply (sq_le_sq₀ (by unfold mixedRemovalFactor; positivity) (by positivity)).mp
    simpa only [mul_pow, Nat.cast_add, Nat.cast_one] using slow_active_counts c ha (M+1) 2 m u hu
  have hR : ‖R‖ ≤ Real.sqrt M * ‖V‖ := by
    refine (mixedAnnularIn_norm F ha m (a 2) v).trans ?_
    apply (sq_le_sq₀ (by unfold mixedRemovalFactor; positivity) (by positivity)).mp
    simpa only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M), pow_one] using
      slow_active_counts c ha M 1 m v hv
  rw [mixedAnnular_pair F ha c cut j m a hAnn u v]
  change ‖⟪L, K R⟫_ℂ‖ ≤ ‖K‖ * ((M : ℝ)+1) * Real.sqrt M * (‖U‖ * ‖V‖)
  calc
    _ ≤ ‖L‖ * (‖K‖ * ‖R‖) := (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (K.le_opNorm R) (norm_nonneg _))
    _ = ‖K‖ * (‖L‖ * ‖R‖) := mul_left_comm _ _ _
    _ ≤ ‖K‖ * ((((M : ℝ)+1) * ‖U‖) * (Real.sqrt M * ‖V‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hL hR (norm_nonneg _) (by positivity)) (norm_nonneg _)
    _ = _ := by ring

end QG.Scalar.Integration.RegisteredSplitting
