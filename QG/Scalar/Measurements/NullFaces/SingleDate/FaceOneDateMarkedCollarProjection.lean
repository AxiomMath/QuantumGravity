import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCommonLocalRead
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedReadSymmetry
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingSmoothCollarMomentum

/-! The same binding collar lift and half-threshold projection for the full closed position
sector at every count. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Recognition
open scoped Classical ENNReal

namespace QG.Scalar.Laboratory

open QG.Scalar.Binding.PressureFillingOccupationLocalization (PositionSector exterior)
open QG.Scalar.Binding.PressureFillingTensorRead (positionHilbert radialGate_one_of_margins smoothPositionRead)
open QG.Scalar.Binding.PressureFillingPositionTensorModel (model vacuum vacuum_norm equivalence equivalence_eq_positionIsometry)
open QG.Scalar.Binding.PressureFillingClosedTensorRead (workingBand positionClosure workingBand_read_interior
  closed_rejection_of_halfThreshold)
open QG.Scalar.Binding.PressureFillingWeylHilbert (FillingOperators componentOperator fillingOperators_exists)
open QG.Scalar.Binding.PressureFillingPositionReadTrace (smoothPositionRead_gate_trace_cubic)
open QG.Scalar.Binding.PressureFillingLocalRank (halfThreshold_of_hilbertSchmidt)
open QG.Scalar.Binding.PressureFillingPhysicalCollarLabels (compactLabel_taperedGate)
open QG.Scalar.Binding.PressureFillingSmoothCollarMomentum (gatedCollarMomentum gatedCollarMomentum_spec)
open QG.Scalar.Binding.PressureFillingRetainedRange (retained)
open QG.Scalar.Binding.PressureFillingGateCovariance (componentMotion componentRealMate)
open QG.Scalar.Binding.PressureFillingOneParticle (physicalAmp)

/-- Real radial taper with a fixed spatial plateau and fixed outer collar. -/
def oneDateMarkedCollarTaper (r R : ℝ) (p : Space3) : ℝ :=
  Real.smoothTransition ((R ^ 2 - ‖p‖ ^ 2) / (R ^ 2 - r ^ 2))

private theorem oneDateMarkedCollarTaper_measurable (r R : ℝ) :
    Measurable (oneDateMarkedCollarTaper r R) :=
  Real.smoothTransition.continuous.measurable.comp (by
    fun_prop)

private theorem oneDateMarkedCollarTaper_bound (r R : ℝ) (p : Space3) :
    |oneDateMarkedCollarTaper r R p| ≤ 1 := by
  unfold oneDateMarkedCollarTaper
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

/-- Coefficient of the one-particle Hilbert–Schmidt bound with a fixed
outer frequency edge and fixed spatial collar. -/
def oneDateMarkedCollarTraceConstant (u R : ℝ) : ℝ :=
  (Fintype.card Component : ℝ) *
    ((((2 * Real.pi) ^ 3)⁻¹ * (4 * Real.pi * (2*u) ^ 3 / 3)) *
      (volume (Metric.ball (0 : Space3) R)).toReal)

/-- The actual retained eigenfamily with the norm-two binding collar lift and a
simultaneous projector estimate at every ordered count. -/
structure OneDateMarkedCollarProjection (b K l u r R : ℝ) where
  gate : FillingOperators b 1 2 1 1 (l/2) (2*u) (l^2/2) K
  index : Type
  basis : HilbertBasis index ℂ positionHilbert.E
  weights : index → ℝ
  keep : Finset index
  eigen : let A := (smoothPositionRead (oneDateMarkedCollarTaper_measurable r R)
        (oneDateMarkedCollarTaper_bound r R)).comp (componentOperator gate.gate)
    ∀ i, (A.adjoint.comp A) (basis i) = (weights i : ℂ) • basis i
  threshold : ∀ i, i ∈ keep ↔ (1/2 : ℝ) ≤ weights i
  rank : (Module.finrank ℂ (retained basis keep) : ℝ) ≤ 2 * (oneDateMarkedCollarTraceConstant u R * K ^ 3)
  lift : retained basis keep →L[ℂ] positionHilbert.E
  lift_norm : ‖lift‖ ≤ 2
  gate_lift : ∀ v, componentOperator gate.gate (lift v) = (v : positionHilbert.E)
  lift_support : ∀ v j, ∀ᵐ p ∂volume, p ∉ Metric.ball (0 : Space3) R → lift v j p = 0
  output_band : ∀ v, (retained basis keep).starProjection v ∈ workingBand K (l/2) (2*u)
  rotation : ∀ R₀ : Space3 ≃ₗᵢ[ℝ] Space3,
    Function.Commute (retained basis keep).starProjection (componentMotion R₀ 0)
  reality : Function.Commute (retained basis keep).starProjection componentRealMate
  loss : ∀ n, ∀ v : positionClosure (workingBand K l u) n,
    ‖(v : PositionSector n) - oneDatePositionPower (retained basis keep).starProjection n v‖ ^ 2 ≤
      2 * ‖exterior r n v‖ ^ 2

set_option maxHeartbeats 1600000 in
/-- The lower working edge and gate margin may move. The trace coefficient
uses only the upper frequency edge and the fixed outer spatial collar. -/
theorem oneDateMarkedCollarProjection_exists {b K l u r R : ℝ}
    (hb : 0 ≤ b) (hK : 0 < K) (hl : 0 < l) (hlu : l ≤ u) (hr : 0 < r) (hR : r < R) :
    Nonempty (OneDateMarkedCollarProjection b K l u r R) := by
  have hu := hl.trans_le hlu
  have hα : 0 < l/2 := by positivity
  have hβ : 0 ≤ 2*u := by positivity
  have hd : 0 < l^2/2 := by positivity
  have hWidth : 0 < R ^ 2 - r ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hR hr.le (by decide))
  have hPlateau : ∀ s ∈ Icc l u, QG.Scalar.Binding.PressureFillingSemiclassical.radialGate (l/2) (2*u) (l^2/2) s = 1 := by
    intro s hs
    have hls := pow_le_pow_left₀ hl.le hs.1 2
    have hsu := pow_le_pow_left₀ (hl.le.trans hs.1) hs.2 2
    have hlu' := pow_le_pow_left₀ hl.le hlu 2
    exact radialGate_one_of_margins hd (by nlinarith only [hls, sq_nonneg l])
      (by nlinarith only [hsu, hlu', sq_nonneg u])
  obtain ⟨G⟩ := fillingOperators_exists (δ := 1) (ε := 1) (α := 1) (β := 2)
    (αGate := l/2) (βGate := 2*u) (d := l^2/2)
    hb one_pos (by norm_num) one_pos hα hβ hd hK
  let t := Metric.ball (0 : Space3) R
  let m := oneDateMarkedCollarTaper r R
  have hm : Measurable m := oneDateMarkedCollarTaper_measurable r R
  have hbM : ∀ p, |m p| ≤ 1 := oneDateMarkedCollarTaper_bound r R
  have hMask : ∀ᵐ p ∂volume, p ∉ t → m p = 0 := ae_of_all _ fun p hp => by
    have hpR : R ≤ ‖p‖ := by simpa [t, Metric.mem_ball, dist_zero_right] using hp
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (pow_le_pow_left₀ (hr.trans hR).le hpR 2)) hWidth.le)
  have hOne : ∀ᵐ p ∂volume, ‖p‖ < r → m p = 1 := ae_of_all _ fun p hp =>
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hWidth).2 (by
      have hp2 := pow_le_pow_left₀ (norm_nonneg p) hp.le 2
      linarith only [hp2]))
  let A := (smoothPositionRead hm hbM).comp (componentOperator G.gate)
  obtain ⟨ι, basis, _⟩ := exists_hilbertBasis ℂ positionHilbert.E
  obtain ⟨hA,hSum,hTrace⟩ := smoothPositionRead_gate_trace_cubic basis hK hα hβ hd
    G measurableSet_ball measure_ball_lt_top hm hbM hMask
  obtain ⟨κ, e, μ, keep, hEig, hKeep, hRank, hCut, I, hI, hInv, _⟩ :=
    halfThreshold_of_hilbertSchmidt (H := positionHilbert) A hA basis hSum
      (V := oneDateMarkedCollarTraceConstant u R * K ^ 3) hTrace
  obtain ⟨F, hF, hLabel, _, hCollar⟩ := compactLabel_taperedGate G hm hbM hMask
    (retained e keep) I hI hInv
  have hSym := oneDate_taperedGate_threshold_symmetry hm hbM
    (fun R₀ p => by simp only [m,oneDateMarkedCollarTaper,R₀.symm.norm_map]) G e μ keep hEig hKeep
  let U := retained e keep
  let P := U.starProjection
  refine ⟨⟨G,κ,e,μ,keep,hEig,hKeep,hRank,F,hF,hLabel,hCollar,?_,hSym.1,hSym.2,?_⟩⟩
  · intro v
    let w := U.orthogonalProjectionOnto v
    have hRep := gatedCollarMomentum_spec hK (by positivity : 0 < 2*Real.pi)
      hα hβ hd G (F w) Metric.isBounded_ball (hCollar w)
    have hAE := hRep.2.2.2.2
    rw [hLabel w] at hAE
    change (w : positionHilbert.E) ∈ workingBand K (l/2) (2*u)
    apply oneDateWorkingBand_of_physicalAmp hK
    · exact hAE.symm.mono fun p hp => hp ▸ hRep.2.2.1 p
    · exact hAE.symm.mono fun p hp hOut => hp.trans (hRep.2.2.2.1 p hOut)
  · intro n v
    have h := closed_rejection_of_halfThreshold (workingBand K l u) model n vacuum vacuum_norm
      r A P isStarProjection_starProjection hCut
      (workingBand_read_interior hK hl G hPlateau hm hbM hOne) v
    dsimp only at h
    rw [← equivalence_eq_positionIsometry (workingBand K l u) n v,
      ← (equivalence n).symm.norm_map, map_sub, LinearIsometryEquiv.symm_apply_apply] at h
    exact h

end QG.Scalar.Laboratory
