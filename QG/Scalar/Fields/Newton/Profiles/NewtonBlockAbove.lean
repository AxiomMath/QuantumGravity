import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarseTails
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialTransfer

/-! A contracting upper-tail step for the bounded coarse trial cut. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel Recognition Scattering
open QG.Scalar.Binding.BoundedBlockSpectrum (boundedSpectrum)
open private trialEnergyClamp trialEnergyClamp_continuous trialEnergyClamp_bounded from
  QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial
open private event_projection event_mul_zero from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarsePartition
open private inverseAbove inverseAbove_mul inverseAbove_fix inverseAbove_norm
  boundedEnergy_cut_commutes complement_upper_cut from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarseTails

set_option autoImplicit false

/-- A perturbation with upward transfer at most `w` contracts the free-energy
tail of the coarse trial cut in one step of size `2 * w`. -/
theorem newton_block_above {c : Constants} (x : Realized c) {b : ℝ} (hb : 0 < b)
    (T : Op x.H) (hT : IsSelfAdjoint T) {w : ℝ} (hw : 0 < w) :
    let E := coarseFreeEnergy x b
    let P := (boundedSpectrum T hT).P (Iio b)
    ‖T * P‖ ≤ b → ‖T - E‖ ≤ b / 5 → TrialTransferUp x.F.energy (T - E) w →
      ∀ s ∈ Icc (3 * b / 2) (2 * b),
        ‖x.F.energy.P (Ici s) * P‖ ≤
          (2 / 3 : ℝ) * ‖x.F.energy.P (Ici (s - 2 * w)) * P‖ := by
  intro E P hTP hdiff htransfer s hs
  let A := x.F.energy
  let Q := A.P (Ici s)
  let R := A.P (Ici (s - 2 * w))
  let D := A.bounded (inverseAbove (trialEnergyClamp b) s)
  let a := (3 * b / 2)⁻¹
  have hb' : 0 < 3 * b / 2 := by positivity
  have hclamp (e : ℝ) (he : e ∈ Ici s) : 3 * b / 2 ≤ trialEnergyClamp b e :=
    (le_min (hs.1.trans he) (by linarith)).trans (le_max_right _ _)
  have hmeas := (trialEnergyClamp_continuous b).measurable
  have hDE : D * E = Q :=
    inverseAbove_mul A hmeas (trialEnergyClamp_bounded hb) hb' hclamp
  have hDQ : D * Q = D := inverseAbove_fix A hmeas hb' hclamp
  have hD : ‖D‖ ≤ a := inverseAbove_norm A hmeas hb' hclamp
  let L := A.P (Iio (s - 2 * w))
  let V := A.P (Iic (s - 2 * w))
  let U := A.P (Iic (s - 2 * w + w))
  have hVL : V * L = L := by
    change A.P (Iic (s - 2 * w)) * A.P (Iio (s - 2 * w)) = _
    rw [← A.inter _ _ measurableSet_Iic measurableSet_Iio, inter_eq_right.mpr]
    intro e he
    exact (show e < s - 2 * w from he).le
  have hUV : U * (T - E) * V = (T - E) * V := htransfer (s - 2 * w)
  have hUL : U * ((T - E) * L) = (T - E) * L := by
    simpa only [mul_assoc, hVL] using congrArg (fun X : Op x.H => X * L) hUV
  have hQU : Q * U = 0 := by
    apply event_mul_zero A measurableSet_Ici measurableSet_Iic
    refine disjoint_left.mpr fun e he hu => ?_
    have he' : s ≤ e := he
    have hu' : e ≤ s - 2 * w + w := hu
    linarith
  have hQL : Q * ((T - E) * L) = 0 := by
    calc
      _ = Q * (U * ((T - E) * L)) := congrArg (Q * ·) hUL.symm
      _ = 0 := by rw [← mul_assoc, hQU, zero_mul]
  have hDL : D * (T - E) * L = 0 := by
    rw [mul_assoc, ← hDQ, mul_assoc, hQL, mul_zero]
  have hRL : 1 - L = R := complement_upper_cut A _
  have hmove : D * (T - E) = D * (T - E) * R := by
    rw [← hRL, mul_sub (D * (T - E)) 1 L, mul_one, hDL, sub_zero]
  have hab : a * b = 2 / 3 := by
    dsimp [a]
    field_simp [hb.ne']
  have hdiff' : ‖D * (T - E)‖ ≤ (2 / 15 : ℝ) := by
    calc
      _ ≤ ‖D‖ * ‖T - E‖ := norm_mul_le _ _
      _ ≤ a * (b / 5) := mul_le_mul hD hdiff (norm_nonneg _) (by positivity)
      _ = (a * b) / 5 := by ring
      _ = _ := by norm_num [hab]
  have hstep := upperTrialTail_step E T P Q R D
    (event_projection (boundedSpectrum T hT) measurableSet_Iio)
    (boundedEnergy_cut_commutes T hT measurableSet_Iio)
    hDE hDQ hmove (by positivity) (by rw [hab]; norm_num) hD hTP hdiff'
  exact hstep.trans (mul_le_mul_of_nonneg_right (by norm_num [hab]) (norm_nonneg _))

end QG.Scalar.Fields
