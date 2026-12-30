import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageGram

/-! Column bounds across the physical dilation and the two free-energy cuts. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Recognition Scattering Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open private trialWeightedGramWindowed from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageGram
open private trialStageRadius_nonneg trialStageOmega_norm_le trialStageTheta_prime_support
  trialStageTheta_support_annulus from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageTaylor

set_option autoImplicit false

/-- A contractive cut on both sides of a transported column costs the
discarded vector norm times the operator bound and the scalar magnitude. -/
theorem newton_window_column {H : Hilbert} (U : Unitary H H)
    {P T : Op H} {u : H.E} {t B δ ε : ℝ}
    (hP : ‖P‖ ≤ 1) (hT : ‖T‖ ≤ B)
    (hTail : ‖u - P u‖ ≤ ε)
    (hCol : ‖T (U.symm u) - t • U.symm u‖ ≤ δ) :
    ‖(P * QG.Recognition.carry U T * P) u - t • u‖ ≤ δ + (B + |t|) * ε := by
  let S := carry U T
  have hS : ‖S‖ ≤ B := (carryBound U T).trans hT
  have hTail' : ‖P u - u‖ ≤ ε := (norm_sub_rev _ _).le.trans hTail
  have hContract (v : H.E) : ‖P v‖ ≤ ‖v‖ :=
    (P.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) hP)
  have hTransport : ‖S u - t • u‖ ≤ δ := by
    change ‖carry U T u - t • u‖ ≤ δ
    have hMap : U (T (U.symm u) - t • U.symm u) = carry U T u - t • u := by
      rw [map_sub, map_real_smul U U.continuous, U.apply_symm_apply, carryApply]
    rw [← hMap, U.norm_map]
    exact hCol
  have hSplit : (P * S * P) u - t • u =
      P (S (P u - u)) + P (S u - t • u) + t • (P u - u) := by
    change P (S (P u)) - t • u = _
    simp only [map_sub, ContinuousLinearMap.map_smul_of_tower, smul_sub]
    abel
  have hInput : ‖P (S (P u - u))‖ ≤ B * ε :=
    ((hContract _).trans (S.le_opNorm _)).trans
      ((mul_le_mul_of_nonneg_right hS (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hTail' ((norm_nonneg S).trans hS)))
  have hScalar : ‖t • (P u - u)‖ ≤ |t| * ε := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hTail' (abs_nonneg t)
  change ‖(P * S * P) u - t • u‖ ≤ _
  rw [hSplit]
  calc
    _ ≤ ‖P (S (P u - u))‖ + ‖P (S u - t • u)‖ + ‖t • (P u - u)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ B * ε + δ + |t| * ε :=
      add_le_add (add_le_add hInput ((hContract _).trans hTransport)) hScalar
    _ = δ + (B + |t|) * ε := by ring

section Stage

variable {c : Constants} (x : Realized c) (F : Profiles) (j : ℕ) (hj : 3 ≤ j)
    {a : ℝ} (ha : 0 < a) {q r : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (L : ℝ) (hL : 0 < L)

local notation "ω" => omega c 1
local notation "R" => 2 * bandScale j ^ 16 / c.length
local notation "N" => trialAnnularEnergyBudget j a + 1
local notation "g" => fun z : Space3 => trialPositionBump (L⁻¹ • z)

/-- The stage weighted Gram on its count window, before physical dilation
and the two free-energy cuts. -/
def newtonWindowGram {w : Space3 → ℝ} {W : ℝ}
    (hw : Measurable w) (hwC : ∀ k, |w k| ≤ W) : Op x.H :=
  let hω : Continuous ω := by unfold omega; fun_prop
  let hθ := (trialThetaAtLowerEdge_continuous F j q).comp hω
  let hθ' := ((trialPrimeThetaAtLowerEdge_continuous j q).comp hω).measurable
  let hg : Measurable g :=
    ((trialPositionBump_contDiff 0).continuous.comp (continuous_id.const_smul L⁻¹)).measurable
  trialWeightedGramWindowed x (trialPhysicalAnnulus_measurable c j 1) hg hθ hθ'
    (fun k => trialThetaAtLowerEdge_range F j q (ω k))
    (fun k => trialPrimeThetaAtLowerEdge_range j q (ω k))
    (trialPositionBump_scaled_integrable L hL) (isCompact_closedBall (0 : Space3) R)
    (trialStageTheta_prime_support (c := c) j (trialPrimeThetaAtLowerEdge_support j hq))
    (trialStageRadius_nonneg (c := c) j)
    (fun _ hk => trialStageOmega_norm_le (c := c) j
      (trialStageTheta_support_annulus j (trialThetaAtLowerEdge_support F hj hq) hk))
    hr (show 0 ≤ N from add_nonneg
      (div_nonneg (mul_nonneg (by norm_num) ha.le) (by positivity)) zero_le_one)
    (trialAnnularEnergyWindow j a) hw hwC

/-- The physical stage Gram is the dilation of the windowed Gram between
the original two free-energy cuts. -/
theorem trialStagePhysicalWeightedGram_eq_newtonWindowGram {w : Space3 → ℝ} {W : ℝ}
    (hw : Measurable w) (hwC : ∀ k, |w k| ≤ W) :
    let P := x.F.energy.P (Iic (c.mass * (4*a*r)))
    trialStagePhysicalWeightedGram x F j hj ha hq hr L hL hw hwC =
      P * carry (x.F.scaling r) (newtonWindowGram x F j hj ha hq hr L hL hw hwC) * P := rfl

end Stage

end QG.Scalar.Fields
