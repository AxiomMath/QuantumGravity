import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinHalfThreshold
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinReachedBudget
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinPhysicalOpticalMargins

/-! The two half-threshold estimates on the original optical line,
at the same transported physical cuts used by the merge. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 50000

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Scalar.Microscopic QG.Recognition
open QG.Scalar.Scattering
open QG.Scalar.Binding.PressureHardExterior
open MeasureTheory
open scoped ComplexOrder InnerProductSpace

namespace QG.Scalar.Evaporation.ClockJoinOpticalRejection

open ClockJoinOneParticle ClockJoinCoherentCoordinates
open private diag_mono diag_smul
  from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinTensorComparison
open private sandwich_mono from QG.Scalar.BlackHoles.Binding.Pressure.PressureHardExterior
open private Cartesian length_pos physicalLine crossSquare old new tensorGenerator_mono
  from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOneParticle
open private openingCut_apply from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinCoherentCoordinates
open private cartesian_diagonal_fubini cartesian_norm_sq_fubini
  from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinCartesianIntensity
open private physicalTaper_measurable physicalTaper_bound
  from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalSpeedCut

open ClockJoinHalfThreshold
open private positive_of_re_inner of_diag_le selfAdjoint_real_smul
  from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinHalfThreshold

private def transport (c : Constants) (b : ℝ) : Between lineHilbert lineHilbert :=
  (lineDate (-b)).comp (lineDilation (length_pos c)).symm.toLinearIsometry.toContinuousLinearMap

private theorem transport_sandwich (c : Constants) (b : ℝ) (T : Op lineHilbert) :
    sandwich (transport c b) T =
      scaledLineCut (length_pos c) (datedLineCut T b) := by
  let D := lineDilation (length_pos c)
  have hD : (D.symm.toLinearIsometry.toContinuousLinearMap).adjoint =
      D.toLinearIsometry.toContinuousLinearMap := by
    change star (D.symm : Op lineHilbert) = (D : Op lineHilbert)
    rw [LinearIsometryEquiv.star_eq_symm, LinearIsometryEquiv.symm_symm]
  ext u : 1
  change ((lineDate (-b)).comp D.symm.toLinearIsometry.toContinuousLinearMap).adjoint
      (T (lineDate (-b) (D.symm u))) = D (lineDate b (T (lineDate (-b) (D.symm u))))
  rw [ContinuousLinearMap.adjoint_comp, lineDate_adjoint, neg_neg, hD]
  rfl

private theorem transport_one (c : Constants) (b : ℝ) :
    sandwich (transport c b) 1 = 1 := by
  rw [transport_sandwich]
  ext u : 1
  change lineDilation (length_pos c) (lineDate b (lineDate (-b)
    ((lineDilation (length_pos c)).symm u))) = u
  rw [lineDate_inverse, LinearIsometryEquiv.apply_symm_apply]

private abbrev smoothLine (s : IdleLaw.Setting) :=
  speedOperator (physicalTaper_measurable (openingFrequency_taper s).1)
    (physicalTaper_bound (openingFrequency_taper s).2) (r s.1 ^ (9 / 4 : ℝ))

/-- The same optical window after the physical date and length changes. -/
def datedOptical (c : Constants) (s : IdleLaw.Setting) (b : ℝ) : Op lineHilbert :=
  scaledLineCut (length_pos c) (datedLineCut (smoothLine s) b)

theorem physicalLine_order (c : Constants) (s : IdleLaw.Setting) (b : ℝ) :
    1 - physicalLine c s b ≤ (2 : ℝ) • (1 - datedOptical c s b) ∧
      physicalLine c s b ≤ (2 : ℝ) • datedOptical c s b := by
  have h := timeSelector_order (physicalTaper_measurable (openingFrequency_taper s).1)
    (physicalTaper_bound (openingFrequency_taper s).2) (r s.1 ^ (9 / 4 : ℝ))
  have hOld := sandwich_mono (transport c b) h.1
  have hNew := sandwich_mono (transport c b) h.2
  simp only [map_sub, ContinuousLinearMap.map_smul_of_tower, transport_one] at hOld hNew
  rw [transport_sandwich, transport_sandwich] at hOld hNew
  exact ⟨hOld, hNew⟩

/-- The date- and length-transported smooth optical window on physical momentum. -/
def cartesianOptical (c : Constants) (s : IdleLaw.Setting) (b : ℝ) : Op Cartesian :=
  cartesianRadialOperator (datedOptical c s b)

private theorem datedOptical_selfAdjoint (c : Constants) (s : IdleLaw.Setting) (b : ℝ) :
    IsSelfAdjoint (datedOptical c s b) := by
  rw [datedOptical, ← transport_sandwich]
  exact ((ContinuousLinearMap.nonneg_iff_isPositive.mp
    (speedOperator_positive (physicalTaper_measurable (openingFrequency_taper s).1)
      (physicalTaper_bound (openingFrequency_taper s).2) (r s.1 ^ (9 / 4 : ℝ)))).adjoint_conj
        (transport c b)).isSelfAdjoint

private theorem cartesian_complement_fubini (A : Op lineHilbert) (v : CartesianCoefficients) :
    let g := radialFubini solid (radialChart v)
    Integrable (fun ω => (⟪g ω, (1 - A) (g ω)⟫_ℂ).re) solid ∧
      (⟪v, (1 - cartesianRadialOperator A) v⟫_ℂ).re =
        ∫ ω, (⟪g ω, (1 - A) (g ω)⟫_ℂ).re ∂solid := by
  let g := radialFubini solid (radialChart v)
  have e (w : lineHilbert.E) :
      (⟪w, (1 - A) w⟫_ℂ).re = ‖w‖ ^ 2 - (⟪w, A w⟫_ℂ).re := by
    rw [sub_apply, one_apply_eq_self, inner_sub_right, Complex.sub_re]
    exact congrArg (fun x : ℝ => x - (⟪w, A w⟫_ℂ).re)
      (norm_sq_eq_re_inner (𝕜 := ℂ) w).symm
  have ev : (⟪v, (1 - cartesianRadialOperator A) v⟫_ℂ).re =
      ‖v‖ ^ 2 - (⟪v, cartesianRadialOperator A v⟫_ℂ).re := by
    rw [sub_apply, one_apply_eq_self, inner_sub_right, Complex.sub_re]
    exact congrArg (fun x : ℝ => x - (⟪v, cartesianRadialOperator A v⟫_ℂ).re)
      (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
  change Integrable (fun ω => (⟪g ω, (1 - A) (g ω)⟫_ℂ).re) solid ∧
    (⟪v, (1 - cartesianRadialOperator A) v⟫_ℂ).re =
      ∫ ω, (⟪g ω, (1 - A) (g ω)⟫_ℂ).re ∂solid
  simp_rw [e, ev]
  refine ⟨(cartesian_norm_sq_fubini v).1.sub (cartesian_diagonal_fubini A v).1, ?_⟩
  rw [integral_sub (cartesian_norm_sq_fubini v).1 (cartesian_diagonal_fubini A v).1,
    ← (cartesian_norm_sq_fubini v).2, ← (cartesian_diagonal_fubini A v).2]

set_option backward.isDefEq.respectTransparency false in
theorem physicalCut_order (c : Constants) (s : IdleLaw.Setting) (b : ℝ) :
    1 - physicalCut c s b ≤ (2 : ℝ) • (1 - cartesianOptical c s b) ∧
      physicalCut c s b ≤ (2 : ℝ) • cartesianOptical c s b := by
  let P := physicalLine c s b
  let A := datedOptical c s b
  let PC := physicalCut c s b
  let AC := cartesianOptical c s b
  have h := physicalLine_order c s b
  have hPC := (physicalCut_project c s b).isSelfAdjoint
  have hAC : IsSelfAdjoint AC := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (cartesianRadialOperator_symmetric (datedOptical_selfAdjoint c s b))
  have hOne : IsSelfAdjoint (1 : Op Cartesian) := star_one _
  change 1 - PC ≤ (2 : ℝ) • (1 - AC) ∧ PC ≤ (2 : ℝ) • AC
  constructor
  · apply of_diag_le (hOne.sub hPC) (selfAdjoint_real_smul (hOne.sub hAC) 2)
    intro v
    rw [smul_apply, diag_smul]
    let vC : CartesianCoefficients := v
    change (⟪vC, (1 - cartesianRadialOperator P) vC⟫_ℂ).re ≤
      2 * (⟪vC, (1 - cartesianRadialOperator A) vC⟫_ℂ).re
    rw [(cartesian_complement_fubini P vC).2, (cartesian_complement_fubini A vC).2,
      ← integral_const_mul]
    apply integral_mono (cartesian_complement_fubini P vC).1
      ((cartesian_complement_fubini A vC).1.const_mul 2)
    intro ω
    let w : lineHilbert.E := radialFubini solid (radialChart vC) ω
    have hw := diag_mono h.1 w
    change (⟪w, (1 - P) w⟫_ℂ).re ≤ (⟪w, (2 : ℝ) • ((1 - A) w)⟫_ℂ).re at hw
    rw [diag_smul] at hw
    exact hw
  · apply of_diag_le hPC (selfAdjoint_real_smul hAC 2)
    intro v
    rw [smul_apply, diag_smul]
    let vC : CartesianCoefficients := v
    change (⟪vC, cartesianRadialOperator P vC⟫_ℂ).re ≤
      2 * (⟪vC, cartesianRadialOperator A vC⟫_ℂ).re
    rw [(cartesian_diagonal_fubini P vC).2, (cartesian_diagonal_fubini A vC).2,
      ← integral_const_mul]
    apply integral_mono (cartesian_diagonal_fubini P vC).1
      ((cartesian_diagonal_fubini A vC).1.const_mul 2)
    intro ω
    let w : lineHilbert.E := radialFubini solid (radialChart vC) ω
    have hw := diag_mono h.2 w
    change (⟪w, P w⟫_ℂ).re ≤ (⟪w, (2 : ℝ) • A w⟫_ℂ).re at hw
    rw [diag_smul] at hw
    exact hw

open ClockJoinPhysicalOpticalMargins

/-- The smooth comparison is applied to every physical polarization. -/
def openingOptical (c : Constants) (s : IdleLaw.Setting) (b : ℝ) : Op PhysicalModes :=
  physicalSmoothCut (length_pos c) (openingFrequency_taper s).1
    (openingFrequency_taper s).2 (r s.1 ^ (9 / 4 : ℝ)) b

private theorem openingOptical_apply (c : Constants) (s : IdleLaw.Setting) (b : ℝ)
    (v : PhysicalModes.E) (j : Component) :
    openingOptical c s b v j = cartesianOptical c s b (v j) := rfl

private theorem openingOptical_selfAdjoint (c : Constants) (s : IdleLaw.Setting) (b : ℝ) :
    IsSelfAdjoint (openingOptical c s b) :=
  physicalSmoothCut_selfAdjoint (length_pos c) (openingFrequency_taper s).1
    (openingFrequency_taper s).2 (r s.1 ^ (9 / 4 : ℝ)) b

/-- A later opening reduces the smooth kept effect on the actual carrier. -/
theorem openingOptical_antitone (c : Constants) (s : IdleLaw.Setting) :
    Antitone (openingOptical c s) :=
  physicalSmoothCut_antitone (length_pos c) (openingFrequency_taper s).1
    (openingFrequency_taper s).2 (r s.1 ^ (9 / 4 : ℝ))

set_option backward.isDefEq.respectTransparency false in
/-- The original sharp cut satisfies both optical bounds on the whole one-body space. -/
theorem openingCut_order (c : Constants) (s : IdleLaw.Setting) (b : ℝ) :
    1 - openingCut c s b ≤ (2 : ℝ) • (1 - openingOptical c s b) ∧
      openingCut c s b ≤ (2 : ℝ) • openingOptical c s b := by
  let P := openingCut c s b
  let A := openingOptical c s b
  have hP := (openingCut_project c s b).isSelfAdjoint
  have hA := openingOptical_selfAdjoint c s b
  have hOne : IsSelfAdjoint (1 : Op PhysicalModes) := star_one _
  have h := physicalCut_order c s b
  change 1 - P ≤ (2 : ℝ) • (1 - A) ∧ P ≤ (2 : ℝ) • A
  constructor
  · apply of_diag_le (hOne.sub hP) (selfAdjoint_real_smul (hOne.sub hA) 2)
    intro v
    rw [smul_apply, diag_smul, PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum,
      Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [sub_apply, one_apply_eq_self, PiLp.sub_apply]
    change (⟪v j, v j - openingCut c s b v j⟫_ℂ).re ≤
      2 * (⟪v j, v j - openingOptical c s b v j⟫_ℂ).re
    rw [openingCut_apply, openingOptical_apply]
    simpa only [smul_apply, diag_smul, sub_apply, one_apply_eq_self] using diag_mono h.1 (v j)
  · apply of_diag_le hP (selfAdjoint_real_smul hA 2)
    intro v
    rw [smul_apply, diag_smul, PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum,
      Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    change (⟪v j, openingCut c s b v j⟫_ℂ).re ≤
      2 * (⟪v j, openingOptical c s b v j⟫_ℂ).re
    rw [openingCut_apply, openingOptical_apply]
    simpa only [smul_apply, diag_smul] using diag_mono h.2 (v j)

/-- The old omission and the new admission keep their separate smooth weights. -/
def opticalRejection (c : Constants) (s : IdleLaw.Setting) (b : ℝ) :
    Op (WaveInputs PhysicalModes) :=
  sandwich old (1 - openingOptical c s b) + sandwich new (openingOptical c s b)

private theorem projectedSquare {H K : Hilbert} {P : Op H} (hP : IsStarProjection P)
    (V : Between K H) : crossSquare (P.comp V) = sandwich V P := by
  change (P.comp V).adjoint.comp (P.comp V) = _
  rw [ContinuousLinearMap.adjoint_comp, hP.isSelfAdjoint.adjoint_eq]
  ext u : 1
  change V.adjoint (P (P (V u))) = V.adjoint (P (V u))
  exact congrArg V.adjoint (DFunLike.congr_fun hP.isIdempotentElem.eq (V u))

theorem rejection_le_optical (c : Constants) (s : IdleLaw.Setting) (b : ℝ) :
    rejection (openingCut c s b) ≤ (2 : ℝ) • opticalRejection c s b := by
  let P := openingCut c s b
  let A := openingOptical c s b
  let V : Between (WaveInputs PhysicalModes) PhysicalModes := old
  let W : Between (WaveInputs PhysicalModes) PhysicalModes := new
  have hP := openingCut_project c s b
  have h := openingCut_order c s b
  have hOld : sandwich V (1 - P) ≤ sandwich V ((2 : ℂ) • (1 - A)) :=
    sandwich_mono V h.1
  have hNew : sandwich W P ≤ sandwich W ((2 : ℂ) • A) :=
    sandwich_mono W h.2
  rw [map_smul] at hOld hNew
  change rejection P ≤ (2 : ℂ) • (sandwich V (1 - A) + sandwich W A)
  rw [rejection, projectedSquare hP.one_sub, projectedSquare hP, smul_add]
  exact add_le_add hOld hNew

/-- The smooth price summed over every occupied leg in both dated cuts. -/
def opticalIntensity {c : Constants} (x : Realized c)
    (h : QG.ScalarModel.Null.Harmonics) (s : IdleLaw.Setting) (a b : ℝ)
    (v : (openingWaveCombine x h s).total.E) (n : ℕ) : ℝ :=
  let w := physicalInputCoordinates x h s v n
  (⟪w, tensorGenerator physicalModel
    (opticalRejection c s a + opticalRejection c s b) n w⟫_ℂ).re

/-- The expected total rejected occupation on the full entangled section
is paid by twice the total smooth optical intensity at the two dates. -/
theorem rejectedIntensity_le_optical {c : Constants} (x : Realized c)
    (h : QG.ScalarModel.Null.Harmonics) (s : IdleLaw.Setting) (a b : ℝ)
    (v : (openingWaveCombine x h s).total.E) (n : ℕ) :
    ClockJoinReachedBudget.rejectedIntensity x h s a b v n ≤
      2 * opticalIntensity x h s a b v n := by
  have h₁ := add_le_add (rejection_le_optical c s a) (rejection_le_optical c s b)
  change rejection (openingCut c s a) + rejection (openingCut c s b) ≤
    (2 : ℂ) • opticalRejection c s a + (2 : ℂ) • opticalRejection c s b at h₁
  rw [← smul_add] at h₁
  change _ ≤ (2 : ℝ) • (opticalRejection c s a + opticalRejection c s b) at h₁
  have h₂ := tensorGenerator_mono physicalModel h₁ n
  rw [tensorGenerator_real_smul] at h₂
  have h₃ := diag_mono h₂ (physicalInputCoordinates x h s v n)
  rwa [smul_apply, diag_smul] at h₃

end QG.Scalar.Evaporation.ClockJoinOpticalRejection
