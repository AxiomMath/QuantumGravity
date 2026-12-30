import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOpticalMargins
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinPhysicalModulation

/-! Smooth kept and omitted optical effects on the full physical
polarization carrier, with fixed date margins after the joint phase. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.Recognition
open QG.Scalar.Microscopic
open scoped InnerProductSpace

namespace QG.Scalar.Evaporation.ClockJoinPhysicalOpticalMargins

open ClockJoinCoherentCoordinates ClockJoinCartesianIntensity ClockJoinOpticalMargins
open ClockJoinPhysicalModulation
open private smoothDatedLine from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinCartesianIntensity
open private physicalTaper_measurable physicalTaper_bound from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalSpeedCut
open private tapered_tail_mono from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOpticalMargins
open private sandwich_star from QG.Scalar.BlackHoles.Binding.Pressure.PressureSymmetricCounts

variable {χ : ℝ → ℝ}

/-- Apply the original date- and length-transported smooth line effect
to every physical Cartesian polarization. -/
def physicalSmoothCut {L : ℝ} (hL : 0 < L)
    (hc : positiveBand (fun k => (χ k : ℂ))) (hχ : ∀ k, χ k ∈ Icc 0 1)
    (a b : ℝ) : Op PhysicalModes :=
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Component => CartesianCoefficients)
  let A := cartesianRadialOperator (scaledLineCut hL (smoothDatedLine hc hχ a b))
  e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun j : Component =>
    A.comp (PiLp.proj 2 (fun _ : Component => CartesianCoefficients) j))

theorem physicalSmoothCut_apply {L : ℝ} (hL : 0 < L)
    (hc : positiveBand (fun k => (χ k : ℂ))) (hχ : ∀ k, χ k ∈ Icc 0 1)
    (a b : ℝ) (u : PhysicalModes.E) (j : Component) :
    physicalSmoothCut hL hc hχ a b u j =
      cartesianRadialOperator (scaledLineCut hL (smoothDatedLine hc hχ a b)) (u j) := rfl

private theorem smoothDatedLine_selfAdjoint
    (hc : positiveBand (fun k => (χ k : ℂ))) (hχ : ∀ k, χ k ∈ Icc 0 1)
    (a b : ℝ) : IsSelfAdjoint (smoothDatedLine hc hχ a b) := by
  let A := speedOperator (physicalTaper_measurable hc) (physicalTaper_bound hχ) a
  have hA : IsSelfAdjoint A :=
    (speedOperator_positive (physicalTaper_measurable hc) (physicalTaper_bound hχ) a).isSelfAdjoint
  change star (lineDate b * A * lineDate (-b)) = lineDate b * A * lineDate (-b)
  rw [star_mul, star_mul, hA.star_eq]
  simp only [ContinuousLinearMap.star_eq_adjoint]
  rw [lineDate_adjoint, lineDate_adjoint, neg_neg, mul_assoc]

theorem physicalSmoothCut_selfAdjoint {L : ℝ} (hL : 0 < L)
    (hc : positiveBand (fun k => (χ k : ℂ))) (hχ : ∀ k, χ k ∈ Icc 0 1)
    (a b : ℝ) : IsSelfAdjoint (physicalSmoothCut hL hc hχ a b) := by
  let D := lineDilation hL
  let A := smoothDatedLine hc hχ a b
  have hA : IsSelfAdjoint A := smoothDatedLine_selfAdjoint hc hχ a b
  have hLine : IsSelfAdjoint (scaledLineCut hL A) := by
    change star ((D : Op lineHilbert) * A * (D.symm : Op lineHilbert)) =
      (D : Op lineHilbert) * A * (D.symm : Op lineHilbert)
    rw [star_mul, star_mul, hA.star_eq]
    simp only [LinearIsometryEquiv.star_eq_symm, LinearIsometryEquiv.symm_symm, mul_assoc]
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ => cartesianRadialOperator_symmetric hLine (u j) (v j)

private theorem physical_operator_le_of_diag {A B : Op PhysicalModes}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (h : ∀ u, (⟪u, A u⟫_ℂ).re ≤ (⟪u, B u⟫_ℂ).re) : A ≤ B := by
  have hD : IsSelfAdjoint (B - A) := hB.sub hA
  apply sub_nonneg.mp
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  refine ContinuousLinearMap.isPositive_def'.mpr ⟨hD, fun u => ?_⟩
  change 0 ≤ (⟪(B - A) u, u⟫_ℂ).re
  calc
    0 ≤ (⟪u, (B - A) u⟫_ℂ).re := by
      rw [sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg]
      exact h u
    _ = _ := congrArg Complex.re (hD.isSymmetric u u).symm

private theorem physical_sandwich_selfAdjoint (U : Op PhysicalModes) {A : Op PhysicalModes}
    (hA : IsSelfAdjoint A) : IsSelfAdjoint (sandwich U A) := by
  change star (sandwich U A) = sandwich U A
  rw [sandwich_star, hA.star_eq]

/-- The modulated kept diagonal is bounded by the original smooth
effect evaluated at the earliest allowed date. -/
theorem physicalSmoothCut_modulated_kept_diag_le {L : ℝ} (hL : 0 < L)
    (hc : positiveBand (fun k => (χ k : ℂ))) (hχ : ∀ k, χ k ∈ Icc 0 1)
    (a b d : ℝ) (X : Space3) (u : PhysicalModes.E) :
    let M := (|d| + ‖X‖) / L
    let v := physicalModulation d X u
    (⟪v, physicalSmoothCut hL hc hχ a b v⟫_ℂ).re ≤
      (⟪u, physicalSmoothCut hL hc hχ a (b - M) u⟫_ℂ).re := by
  let M := (|d| + ‖X‖) / L
  let v := physicalModulation d X u
  dsimp only
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  let f : CartesianCoefficients := u j
  let g : CartesianCoefficients := v j
  change (⟪g, cartesianRadialOperator (scaledLineCut hL (smoothDatedLine hc hχ a b)) g⟫_ℂ).re ≤
    (⟪f, cartesianRadialOperator (scaledLineCut hL (smoothDatedLine hc hχ a (b - M))) f⟫_ℂ).re
  have hMargin := cartesian_smooth_kept_optical_margin hL hc hχ a b d X
    f g (cartesianModulation_ae d X f)
  have hCut := cartesian_smooth_kept_intensity hL hc hχ a (b - M) f
  dsimp only at hCut hMargin
  rw [hCut]
  simpa only [add_sub_assoc] using hMargin

/-- The modulated omitted diagonal is bounded by the original
smooth complement evaluated at the latest allowed date. -/
theorem physicalSmoothCut_modulated_omitted_diag_le {L : ℝ} (hL : 0 < L)
    (hc : positiveBand (fun k => (χ k : ℂ))) (hχ : ∀ k, χ k ∈ Icc 0 1)
    (a b d : ℝ) (X : Space3) (u : PhysicalModes.E) :
    let M := (|d| + ‖X‖) / L
    let v := physicalModulation d X u
    (⟪v, (1 - physicalSmoothCut hL hc hχ a b) v⟫_ℂ).re ≤
      (⟪u, (1 - physicalSmoothCut hL hc hχ a (b + M)) u⟫_ℂ).re := by
  let M := (|d| + ‖X‖) / L
  let v := physicalModulation d X u
  dsimp only
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  let f : CartesianCoefficients := u j
  let g : CartesianCoefficients := v j
  change (⟪g, (1 - cartesianRadialOperator (scaledLineCut hL (smoothDatedLine hc hχ a b))) g⟫_ℂ).re ≤
    (⟪f, (1 - cartesianRadialOperator (scaledLineCut hL (smoothDatedLine hc hχ a (b + M)))) f⟫_ℂ).re
  have hMargin := cartesian_smooth_omitted_optical_margin hL hc hχ a b d X
    f g (cartesianModulation_ae d X f)
  have hCut := cartesian_smooth_omitted_intensity hL hc hχ a (b + M) f
  dsimp only at hCut hMargin
  rw [hCut]
  simpa only [add_assoc] using hMargin

/-- Operator order for the kept effect pulled back by the physical
unitary on the complete polarization carrier. -/
theorem physicalSmoothCut_modulated_kept_le {L : ℝ} (hL : 0 < L)
    (hc : positiveBand (fun k => (χ k : ℂ))) (hχ : ∀ k, χ k ∈ Icc 0 1)
    (a b d : ℝ) (X : Space3) :
    let M := (|d| + ‖X‖) / L
    let U : Op PhysicalModes := (physicalModulation d X).toLinearIsometry.toContinuousLinearMap
    sandwich U (physicalSmoothCut hL hc hχ a b) ≤ physicalSmoothCut hL hc hχ a (b - M) := by
  dsimp only
  apply physical_operator_le_of_diag
    (physical_sandwich_selfAdjoint _ (physicalSmoothCut_selfAdjoint hL hc hχ a b))
    (physicalSmoothCut_selfAdjoint hL hc hχ a _)
  intro u
  rw [sandwichEntry]
  exact physicalSmoothCut_modulated_kept_diag_le hL hc hχ a b d X u

/-- Operator order for the omitted effect pulled back by the same
unitary, with the original smooth complement as the comparator. -/
theorem physicalSmoothCut_modulated_omitted_le {L : ℝ} (hL : 0 < L)
    (hc : positiveBand (fun k => (χ k : ℂ))) (hχ : ∀ k, χ k ∈ Icc 0 1)
    (a b d : ℝ) (X : Space3) :
    let M := (|d| + ‖X‖) / L
    let U : Op PhysicalModes := (physicalModulation d X).toLinearIsometry.toContinuousLinearMap
    sandwich U (1 - physicalSmoothCut hL hc hχ a b) ≤
      1 - physicalSmoothCut hL hc hχ a (b + M) := by
  dsimp only
  have hOne : IsSelfAdjoint (1 : Op PhysicalModes) := star_one _
  apply physical_operator_le_of_diag
    (physical_sandwich_selfAdjoint _ (hOne.sub (physicalSmoothCut_selfAdjoint hL hc hχ a b)))
    (hOne.sub (physicalSmoothCut_selfAdjoint hL hc hχ a _))
  intro u
  rw [sandwichEntry]
  exact physicalSmoothCut_modulated_omitted_diag_le hL hc hχ a b d X u

/-- Delaying the smooth cut reduces the kept effect in operator order. -/
theorem physicalSmoothCut_antitone {L : ℝ} (hL : 0 < L)
    (hc : positiveBand (fun k => (χ k : ℂ))) (hχ : ∀ k, χ k ∈ Icc 0 1)
    (a : ℝ) : Antitone (physicalSmoothCut hL hc hχ a) := by
  intro b₁ b₂ hb
  apply physical_operator_le_of_diag
    (physicalSmoothCut_selfAdjoint hL hc hχ a b₂) (physicalSmoothCut_selfAdjoint hL hc hχ a b₁)
  intro u
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  let f : CartesianCoefficients := u j
  change (⟪f, cartesianRadialOperator (scaledLineCut hL (smoothDatedLine hc hχ a b₂)) f⟫_ℂ).re ≤
    (⟪f, cartesianRadialOperator (scaledLineCut hL (smoothDatedLine hc hχ a b₁)) f⟫_ℂ).re
  rw [cartesian_smooth_kept_intensity hL hc hχ a b₂ f, cartesian_smooth_kept_intensity hL hc hχ a b₁ f]
  refine integral_mono (cartesian_kept_tail_integrable hL hc hχ (a + b₂) f)
    (cartesian_kept_tail_integrable hL hc hχ (a + b₁) f) fun ω => ?_
  exact tapered_tail_mono hc hχ _
    (Ioi_subset_Ioi_iff.mpr (add_le_add le_rfl hb))

end QG.Scalar.Evaporation.ClockJoinPhysicalOpticalMargins
