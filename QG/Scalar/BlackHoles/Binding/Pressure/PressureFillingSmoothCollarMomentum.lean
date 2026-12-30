import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPhysicalCollarLabels
import QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! Smooth annular representatives of the original gated collar labels. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Recognition QG.Boson
open scoped Classical ContDiff ENNReal FourierTransform

namespace QG.Scalar.Binding.PressureFillingSmoothCollarMomentum

open PressureFillingOneParticle (momentumAmp physicalAmp screen_scaled_iff)
open PressureFillingPhysicalCollarLabels (componentGate_physicalAmp taperedGate_halfThreshold_collar)
open PressureFillingPositionReadTrace (gateAnnulus)
open PressureFillingRetainedRange (retained)
open PressureFillingSemiclassical (Spatial radialGate radialGate_support)
open PressureFillingTensorRead (positionHilbert smoothPositionRead)
open PressureFillingWeylHilbert (ComponentSpace FillingOperators componentOperator)
open PressureFillingWeylPhaseVolume (scalarTTProjection scalarTTProjection_screen)
open PressureFillingWeylTraceRemainder (fillingTT_gate fillingTT_gate_smooth_compact)
open private fourier_ae from QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis

private theorem positionFourier_integrable_moments (f : Spatial)
    {t : Set Space3} (ht : Bornology.IsBounded t)
    (hSupp : ∀ᵐ x ∂volume, x ∉ t → f x = 0) :
    Integrable (⇑f) ∧ ∀ n : ℕ, Integrable (fun x => ‖x‖ ^ n * ‖f x‖) := by
  obtain ⟨r, _, hSub⟩ := ht.subset_ball_lt 0 (0 : Space3)
  have hi : Integrable (⇑f) :=
    (integrableOn_Lp_of_measure_ne_top f (by norm_num) measure_ball_lt_top.ne).integrable_of_ae_notMem_eq_zero
      (hSupp.mono fun x hx hxOff => hx (fun hxIn => hxOff (hSub hxIn)))
  refine ⟨hi, fun n => ?_⟩
  apply (hi.norm.const_mul (r ^ n)).mono'
    ((continuous_norm.aestronglyMeasurable.pow n).mul hi.aestronglyMeasurable.norm)
  filter_upwards [hSupp] with x hx
  change ‖‖x‖ ^ n * ‖f x‖‖ ≤ r ^ n * ‖f x‖
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
  by_cases hxIn : x ∈ t
  · have hxBound : ‖x‖ ≤ r := by
      exact (by simpa only [Metric.mem_ball, dist_zero_right] using hSub hxIn : ‖x‖ < r).le
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hxBound _) (norm_nonneg _)
  · simp only [hx hxIn, norm_zero, mul_zero, le_refl]

/-- The Fourier integral of the position input uses the same physical
normalization as the Hilbert Fourier amplitude. -/
private def collarFourier (a : ℝ) (h : ComponentSpace Component) : Amp :=
  dilate (a / (2 * Real.pi)) (fun p j => (𝓕 (⇑(h j) : Space3 → ℂ)) p)

/-- Apply the original scalar-plus-TT symbol to the Bochner Fourier integral
of the collar input, in the physical momentum chart. -/
def gatedCollarMomentum (αGate βGate d K a : ℝ) (h : ComponentSpace Component) : Amp :=
  fun p i => ∑ j, fillingTT_gate αGate βGate d ((a / K) • p) i j * collarFourier a h p j

private theorem collarFourier_ae (h : ComponentSpace Component) {a : ℝ} (ha : 0 < a)
    (hi : ∀ j : Component, Integrable (⇑(h j))) :
    collarFourier a h =ᵐ[volume] physicalAmp a h := by
  let scalarHilbert : Hilbert := { E := ℂ }
  have hFourier (j : Component) : ((𝓕 (h j) : Spatial) : Space3 → ℂ) =ᵐ[volume]
      𝓕 (⇑(h j) : Space3 → ℂ) := fourier_ae (H := scalarHilbert) (h j) (hi j)
  have hScale : a / (2 * Real.pi) ≠ 0 := by positivity
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hScale).ae
    (ae_all_iff.mpr hFourier)] with p hp
  funext j
  change ((a / (2 * Real.pi)) ^ (3 / 2 : ℝ) : ℝ) *
      (𝓕 (⇑(h j) : Space3 → ℂ)) ((a / (2 * Real.pi)) • p) =
    ((a / (2 * Real.pi)) ^ (3 / 2 : ℝ) : ℝ) * (𝓕 (h j) : Spatial) ((a / (2 * Real.pi)) • p)
  rw [hp j]

private theorem collarFourier_smooth (h : ComponentSpace Component) (a : ℝ)
    (hs : ∀ (j : Component) (n : ℕ), Integrable (fun x : Space3 => ‖x‖ ^ n * ‖h j x‖))
    (j : Component) : ContDiff ℝ ∞ (fun p => collarFourier a h p j) := by
  have hFourier : ContDiff ℝ ∞ (𝓕 (⇑(h j) : Space3 → ℂ)) :=
    Real.contDiff_fourier fun n _ => hs j n
  have hScale : ContDiff ℝ ∞ (fun p : Space3 => (a / (2 * Real.pi)) • p) :=
    contDiff_id.const_smul (a / (2 * Real.pi))
  change ContDiff ℝ ∞ (fun p : Space3 => (((a / (2 * Real.pi)) ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
    (𝓕 (⇑(h j) : Space3 → ℂ)) ((a / (2 * Real.pi)) • p))
  exact contDiff_const.mul (hFourier.comp hScale)

private theorem gatedCollarMomentum_zero {αGate βGate d K a : ℝ}
    (hK : 0 < K) (ha : 0 < a) (hβGate : 0 ≤ βGate) (hd : 0 < d)
    (h : ComponentSpace Component) (p : Space3)
    (hOff : ¬ (αGate * K / a < ‖p‖ ∧ ‖p‖ < βGate * K / a)) :
    gatedCollarMomentum αGate βGate d K a h p = 0 := by
  have haK : 0 < a / K := div_pos ha hK
  have hRadial : radialGate αGate βGate d ‖(a / K) • p‖ = 0 := by
    by_contra h
    obtain ⟨hl, hu⟩ := radialGate_support hβGate hd (norm_nonneg _) h
    rw [norm_smul, Real.norm_of_nonneg haK.le, div_mul_eq_mul_div, lt_div_iff₀ hK] at hl
    rw [norm_smul, Real.norm_of_nonneg haK.le, div_mul_eq_mul_div, div_lt_iff₀ hK] at hu
    exact hOff ⟨(div_lt_iff₀ ha).mpr (by rwa [mul_comm ‖p‖]),
      (lt_div_iff₀ ha).mpr (by rwa [mul_comm ‖p‖])⟩
  funext i
  simp [gatedCollarMomentum, fillingTT_gate, hRadial]

private theorem gatedCollarMomentum_screen {αGate βGate d K a : ℝ}
    (hScale : a / K ≠ 0) (h : ComponentSpace Component) (p : Space3) :
    Screen p (gatedCollarMomentum αGate βGate d K a h p) := by
  let k := (a / K) • p
  let v := collarFourier a h p
  let g := (radialGate αGate βGate d ‖k‖ : ℂ)
  have he : gatedCollarMomentum αGate βGate d K a h p =
      g • (scalarTTProjection k).toLin' v := by
    funext i
    change (∑ j, g * scalarTTProjection k i j * v j) =
      g * ∑ j, scalarTTProjection k i j * v j
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  rw [he]
  exact (screen_scaled_iff hScale p _).mp (screen_smul g (scalarTTProjection_screen k v))

set_option maxHeartbeats 1000000 in
/-- For a bounded collar input, the literal gated output has one explicit
smooth, compact, pointwise screened representative. The identity with the
original Hilbert Fourier amplitude holds under physical Lebesgue measure. -/
theorem gatedCollarMomentum_spec {b α β δ ε αGate βGate d K a : ℝ}
    (hK : 0 < K) (ha : 0 < a) (hαGate : 0 < αGate) (hβGate : 0 ≤ βGate) (hd : 0 < d)
    (W : FillingOperators b α β δ ε αGate βGate d K)
    (h : ComponentSpace Component) {t : Set Space3} (ht : Bornology.IsBounded t)
    (hCollar : ∀ j : Component, ∀ᵐ x ∂volume, x ∉ t → h j x = 0) :
    let v := gatedCollarMomentum αGate βGate d K a h
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      (∀ p, Screen p (v p)) ∧
      (∀ p, ¬ (αGate * K / a < ‖p‖ ∧ ‖p‖ < βGate * K / a) → v p = 0) ∧
      v =ᵐ[volume] physicalAmp a (componentOperator W.gate h) := by
  intro v
  have hMom (j : Component) := positionFourier_integrable_moments (h j) ht (hCollar j)
  have hZero := gatedCollarMomentum_zero (αGate := αGate) hK ha hβGate hd h
  refine ⟨?_, ?_, gatedCollarMomentum_screen (div_ne_zero ha.ne' hK.ne') h, hZero, ?_⟩
  · apply contDiff_pi.mpr
    intro i
    change ContDiff ℝ ∞ (fun p : Space3 =>
      ∑ j, fillingTT_gate αGate βGate d ((a / K) • p) i j * collarFourier a h p j)
    have hScale : ContDiff ℝ ∞ (fun p : Space3 => (a / K) • p) :=
      contDiff_id.const_smul (a / K)
    exact ContDiff.sum fun j _ =>
      ((fillingTT_gate_smooth_compact hαGate hβGate hd i j).1.comp hScale).mul
        (collarFourier_smooth h a (fun j => (hMom j).2) j)
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) (βGate * K / a))
    intro p hp
    have hu : ‖p‖ < βGate * K / a := (not_not.mp (fun hOff => hp (hZero p hOff))).2
    simpa only [Metric.mem_closedBall, dist_zero_right] using hu.le
  · filter_upwards [collarFourier_ae h ha (fun j => (hMom j).1),
      componentGate_physicalAmp hK W ha h] with p hp hGate
    funext i
    change (∑ j, fillingTT_gate αGate βGate d ((a / K) • p) i j * collarFourier a h p j) = _
    rw [show collarFourier a h p = physicalAmp a h p from hp, hGate i]

set_option maxHeartbeats 1500000 in
/-- One norm-two collar map supplies the smooth representative of every
retained vector, at every positive physical chart length. -/
theorem taperedGate_halfThreshold_smoothMomentum {b α β δ ε αGate βGate d K : ℝ}
    (hK : 0 < K) (hαGate : 0 < αGate) (hβGate : 0 ≤ βGate) (hd : 0 < d)
    (W : FillingOperators b α β δ ε αGate βGate d K)
    {t : Set Space3} (ht : MeasurableSet t) (htBounded : Bornology.IsBounded t)
    (hν : volume t < (∞ : ℝ≥0∞)) {m : Space3 → ℝ} (hm : Measurable m)
    (hb : ∀ x, |m x| ≤ 1) (hMask : ∀ᵐ x ∂volume, x ∉ t → m x = 0) :
    let G : Op positionHilbert := componentOperator W.gate
    let A : Op positionHilbert := (smoothPositionRead hm hb).comp G
    let V := (Fintype.card Component : ℝ) *
      ((((2 * Real.pi) ^ 3)⁻¹ * (volume (gateAnnulus αGate βGate K)).toReal) * (volume t).toReal)
    ∃ (ι : Type) (e : HilbertBasis ι ℂ positionHilbert.E) (w : ι → ℝ) (keep : Finset ι),
      (∀ i, (A.adjoint.comp A) (e i) = (w i : ℂ) • e i) ∧
      (∀ i, i ∈ keep ↔ (1 / 2 : ℝ) ≤ w i) ∧
      (Module.finrank ℂ (retained e keep) : ℝ) ≤ 2 * V ∧
      (∀ v : positionHilbert.E, ‖v - (retained e keep).starProjection v‖ ^ 2 ≤
        2 * (‖v‖ ^ 2 - ‖A v‖ ^ 2)) ∧
      ∃ F : retained e keep →L[ℂ] positionHilbert.E, ‖F‖ ≤ 2 ∧
        (∀ u, G (F u) = (u : positionHilbert.E)) ∧
        (∀ (u : retained e keep) (j : Component), ∀ᵐ x ∂volume, x ∉ t → F u j x = 0) ∧
        ∀ (u : retained e keep) {a : ℝ}, 0 < a →
          let v := gatedCollarMomentum αGate βGate d K a (F u)
          ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
            (∀ p, Screen p (v p)) ∧
            (∀ p, ¬ (αGate * K / a < ‖p‖ ∧ ‖p‖ < βGate * K / a) → v p = 0) ∧
            v =ᵐ[volume] physicalAmp a (u : positionHilbert.E) := by
  intro G A V
  obtain ⟨ι, e, w, keep, hE, hKeep, hDim, hErr, F, hF, hLabel, hCollar, _⟩ :=
    taperedGate_halfThreshold_collar hK hαGate hβGate hd W ht hν hm hb hMask
  refine ⟨ι, e, w, keep, hE, hKeep, hDim, hErr, F, hF, hLabel, hCollar, ?_⟩
  intro u a ha
  have hSpec := gatedCollarMomentum_spec hK ha hαGate hβGate hd W (F u) htBounded (hCollar u)
  simpa only [hLabel u] using hSpec

end QG.Scalar.Binding.PressureFillingSmoothCollarMomentum
