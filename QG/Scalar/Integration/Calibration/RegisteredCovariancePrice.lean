import QG.Scalar.Integration.Calibration.RegisteredCompactCalibration
import QG.Scalar.Geometry.MassVariation.MixedSelectedRemainders

/-! Uniform bounds on the installed signed covariance multiplier and its loaded direction,
using the original second action derivative. -/

noncomputable section

open Metric Set
open scoped ContDiff

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness
open QG.Approximation hiding multiplier
open Canonical Canonical.BH.Calibration
open QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

open private registeredSelectedBranches from QG.Scalar.Integration.Calibration.RegisteredCompactCalibration
open private toEnergy_real_smul from QG.Scalar.Geometry.MassVariation.MassRayScale

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- The bound on the normalized directions gives a squared scale bound on the Hessian of
every original smooth signed packet. The constant is uniform on the compact set and over
all directions. -/
theorem continuation_selected_hessian_bound
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ C ≥ (0 : ℝ), ∀ a ∈ K, ∀ (M : Branch (A.y a) (A.a a)),
      M.lift = A.solve a → ∀ v, SmoothEnergy (toEnergy units v) →
      |M.hessian v| ≤ C * covarianceScale v ^ 2 := by
  obtain ⟨r, hr, hJets⟩ := continuation_selected_mixed_action_uniformJets A hK
  obtain ⟨C, hC, hBound⟩ := hJets.bounds
  refine ⟨C, hC, fun a ha M hM v hv => ?_⟩
  let i : K × MixedUnitDirection :=
    (⟨a, ha⟩, ⟨toEnergy units (normalizedCovariance v), normalizedCovariance_smooth hv,
      normalizedCovariance_xNorm hv⟩)
  let G (t : ℝ) :=
    let Y := A.y a + t • i.2.val
    Energy.action units Y 0 (A.solve a Y)
  let c := covarianceScale v
  have hG : ContDiffOn ℝ 3 G (ball (0 : ℝ) r) := hJets.smooth i
  have hIn : (0 : ℝ) ∈ ball (0 : ℝ) r := mem_ball_self hr
  have hDeriv : |iteratedDeriv 2 G 0| ≤ C := by
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      ← iteratedFDerivWithin_of_isOpen _ isOpen_ball hIn]
    exact hBound i 0 hIn 2 (by decide)
  have hPacket : (fun t => G (c * t)) = M.energy ∘ packet (A.y a) v := by
    funext t
    change Energy.action units (packet (A.y a) (normalizedCovariance v) (c * t)) 0
      (A.solve a (packet (A.y a) (normalizedCovariance v) (c * t))) = _
    rw [packet_normalizedCovariance]
    simp only [Function.comp_apply, Branch.energy, hM]
  have hScale := iteratedDeriv_comp_scale_on_open isOpen_ball
    (hG.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3))
    (show c * 0 ∈ ball (0 : ℝ) r by simpa only [mul_zero] using hIn)
  rw [hPacket, mul_zero] at hScale
  rw [Branch.hessian, hScale, abs_mul, abs_of_nonneg (sq_nonneg c), mul_comm C]
  exact mul_le_mul_of_nonneg_left hDeriv (sq_nonneg c)

private theorem weighted_multiplier_bound {prior : Prior} {n : ℕ} {S : Tangent}
    (D : Difference prior n S) {y : Amp} {z : Aux} (M : Branch y z) {C : ℝ}
    (hUnit : M.energy y = 1)
    (hHess : ∀ v, SmoothEnergy (toEnergy units v) → |M.hessian v| ≤ C * covarianceScale v ^ 2) :
    |multiplier D M| ≤ C * (∑ l, |D.weight l| * covarianceScale (D.dir l) ^ 2) / 2 := by
  have hSum : |D.contract M.hessian| ≤ C * ∑ l, |D.weight l| * covarianceScale (D.dir l) ^ 2 := by
    unfold Difference.contract
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l _
    rw [abs_mul, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hHess _ (D.regular l).2) (abs_nonneg _)
  rw [multiplier, hUnit, mul_one, abs_div, abs_neg,
    abs_of_nonneg (show (0 : ℝ) ≤ 2 from zero_le_two)]
  exact div_le_div_of_nonneg_right hSum zero_le_two

section Registered

variable {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
    {F : FactorFamily (elementaryBoundary c)}
    {p : CutPlan F.finalLaws P m} {q : CutPlan F.stopLaws P k}
    {o s : OperatingData completedHilbert} {J : ℝ} {prior : Prior} {barrier : Barrier}
    (B : Canonical.BH.System (Fields.field F.finalLaws p o) (registeredFactors F p o) J barrier)
    (h : RegisteredPair F p q o s)
    (D : ∀ i a n, Difference prior n ((B.pair.ref i).evolution.tangent a prior.date))
    (v : Bool → ℝ → ℕ → Amp)
    (hScale : ∀ i a n, scaleGen (toAmp units ((B.pair.ref i).evolution.y a)) (v i a n))
    (hSmooth : ∀ i a n, SmoothEnergy (toEnergy units (v i a n)))

local notation "M₀" => registeredSelectedBranches B
local notation "T₀" => RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen B h D M₀ v hScale hSmooth

/-- On a compact date set of either original reference, the multiplier
uses the literal absolute weights and squared scales of the installed
finite covariance difference. The entire loaded direction then pays the
same price times the native order-six velocity cap. -/
theorem RegisteredPair.pairedSelectedCovarianceLoad_bound
    (i : Bool) {K : Set ℝ} (hK : IsCompact K) :
    ∃ C ≥ (0 : ℝ), ∀ n a, a ∈ K →
      let T := T₀ i a n
      let μ := multiplier T.diff T.mass
      let W := ∑ l, |(D i a n).weight l| * covarianceScale ((D i a n).dir l) ^ 2
      |μ| ≤ C * W / 2 ∧
        ∀ {Q V : ℝ}, W ≤ Q → xNorm 6 (toEnergy units (v i a n)) ≤ V →
          covarianceScale (μ • T.velocity) ≤ 1 + (C * Q / 2) * V := by
  let A := (B.pair.ref i).evolution
  obtain ⟨C, hC, hJets⟩ := continuation_selected_hessian_bound A hK
  refine ⟨C, hC, fun n a ha => ?_⟩
  let T := T₀ i a n
  let μ := multiplier T.diff T.mass
  let W := ∑ l, |(D i a n).weight l| * covarianceScale ((D i a n).dir l) ^ 2
  obtain ⟨hDiff, hMass, hVelocity, _⟩ :=
    RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen_spec B h D M₀ v hScale hSmooth i a n
  have hLift : T.mass.lift = A.solve a := by
    change (T₀ i a n).mass.lift = _
    rw [hMass]
    exact selectedMixedCalibrationBranch_lift mixedScalarRigidity A a
  have hUnit : T.mass.energy (A.y a) = 1 := by
    rw [Branch.energy, T.mass.base, Canonical.BH.represents.energy (A.lift a)]
  have hμ : |μ| ≤ C * W / 2 := by
    have hp := weighted_multiplier_bound T.diff T.mass hUnit (hJets a ha T.mass hLift)
    change |μ| ≤ C * (∑ l, |(T₀ i a n).diff.weight l| * covarianceScale ((T₀ i a n).diff.dir l) ^ 2) / 2 at hp
    rwa [hDiff] at hp
  change |μ| ≤ C * W / 2 ∧ _
  refine ⟨hμ, fun {Q V} hQ hV => ?_⟩
  have hμ' := hμ.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQ hC) zero_le_two)
  have hLoaded : covarianceScale (μ • T.velocity) = 1 + |μ| * xNorm 6 (toEnergy units (v i a n)) := by
    change covarianceScale (μ • (T₀ i a n).velocity) = _
    rw [covarianceScale, hVelocity, toEnergy_real_smul, xNorm_smul _ (hSmooth i a n 6)]
  rw [hLoaded]
  exact add_le_add le_rfl (mul_le_mul hμ' hV (xNorm_nonneg _ _) ((abs_nonneg μ).trans hμ'))

/-- The two explicit price inputs give one uniform bound on the actual
loaded packet on any tested subset of a compact date set at a fixed
stage. The subset may restrict to nonblank entrances. -/
theorem RegisteredPair.pairedSelectedCovarianceLoad_uniform
    (i : Bool) (n : ℕ) {K S : Set ℝ} (hK : IsCompact K) (hS : S ⊆ K)
    {Q V : ℝ}
    (hCov : ∀ a ∈ S, (∑ l, |(D i a n).weight l| * covarianceScale ((D i a n).dir l) ^ 2) ≤ Q)
    (hVel : ∀ a ∈ S, xNorm 6 (toEnergy units (v i a n)) ≤ V) :
    ∃ C ≥ (0 : ℝ), ∀ a ∈ S,
      let T := T₀ i a n
      let μ := multiplier T.diff T.mass
      |μ| ≤ C * Q / 2 ∧ covarianceScale (μ • T.velocity) ≤ 1 + (C * Q / 2) * V := by
  obtain ⟨C, hC, h⟩ := RegisteredPair.pairedSelectedCovarianceLoad_bound B h D v hScale hSmooth i hK
  refine ⟨C, hC, fun a ha => ?_⟩
  obtain ⟨hMult, hLoad⟩ := h n a (hS ha)
  exact ⟨hMult.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hCov a ha) hC) zero_le_two),
    hLoad (hCov a ha) (hVel a ha)⟩

end Registered

end QG.Scalar.Integration
