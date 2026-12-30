import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedMeanDerivativeDifference
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanBudget

/-! Commute the original projected mean wave in ordinary spatial coordinates. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Interval

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cutDensity cutDensity_measurable cutPrice_finite from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource
open private hasDerivAt_mean_line from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedLocalizedMeanDerivatives

set_option maxRecDepth 6000
set_option maxHeartbeats 6500000

/-- The ordinary directional derivative as a bounded operator on the original cut. -/
def carrierCutAxisJet (n : ℕ) (i : Axis) : ℕ → CylinderL2 →L[ℂ] CylinderL2
  | 0 => cylinderCut n
  | d + 1 => (cylinderCutDerivative 0 n i).comp (carrierCutAxisJet n i d)

theorem carrierCutAxisJet_ae (n : ℕ) (i : Axis) (d : ℕ) (f : CylinderL2) :
    ⇑(carrierCutAxisJet n i d f) =ᵐ[phaseFrequencyMeasure]
      (cylinderCutSet n).indicator (fun p : PhaseFrequency => auxModeMultiplier 0 i p.1 p.2 ^ d * f p) := by
  induction d with
  | zero => simpa only [carrierCutAxisJet,pow_zero,one_mul] using cylinderCut_ae n f
  | succ d ih =>
    change ⇑(cylinderCutDerivative 0 n i (carrierCutAxisJet n i d f)) =ᵐ[_] _
    filter_upwards [cylinderCutDerivative_ae 0 n i (carrierCutAxisJet n i d f),ih] with p hp hq
    by_cases h : p ∈ cylinderCutSet n
    · simp only [Set.indicator_of_mem h] at hp hq ⊢
      rw [hp,hq,pow_succ',mul_assoc]
    · simpa only [Set.indicator_of_notMem h] using hp

theorem cylinderCut_carrierCutAxisJet (n : ℕ) (i : Axis) (d : ℕ) (f : CylinderL2) :
    cylinderCut n (carrierCutAxisJet n i d f) = carrierCutAxisJet n i d f := by
  cases d with
  | zero => exact cylinderCut_idem n f
  | succ d => exact cylinderCut_cutDerivative 0 n i (carrierCutAxisJet n i d f)

theorem carrierCutAxisJet_waveFrequencySq (Q : ℝ) (n : ℕ) (i : Axis) (d : ℕ) (f : CylinderL2) :
    carrierCutAxisJet n i d (cylinderCutWaveFrequencySq Q n f) =
      cylinderCutWaveFrequencySq Q n (carrierCutAxisJet n i d f) := by
  apply Lp.ext
  filter_upwards [carrierCutAxisJet_ae n i d (cylinderCutWaveFrequencySq Q n f),
    cylinderCutWaveFrequencySq_ae Q n (carrierCutAxisJet n i d f),
    carrierCutAxisJet_ae n i d f,cylinderCutWaveFrequencySq_ae Q n f] with p ha hb hc hd
  by_cases hp : p ∈ cylinderCutSet n
  · simp only [Set.indicator_of_mem hp] at ha hb hc hd
    rw [ha,hb,hc,hd,mul_left_comm]
  · simp [ha,hb,hc,hp]

/-- The operator represents the usual iterated derivative on each physical spatial line. -/
theorem iteratedDeriv_carrierCutMean_line (n : ℕ) (i : Axis) (d : ℕ)
    (f : CylinderL2) (x : Space3) :
    iteratedDeriv d (fun r : ℝ => carrierCutMeanReadout n (x + r • axis i) f) =
      fun r => carrierCutMeanReadout n (x + r • axis i) (carrierCutAxisJet n i d f) := by
  induction d with
  | zero =>
    funext r
    rw [iteratedDeriv_zero,carrierCutAxisJet,carrierCutMeanReadout_apply,
      carrierCutMeanReadout_apply,cylinderCut_idem]
  | succ d ih =>
    rw [iteratedDeriv_succ,ih]
    funext r
    let a := carrierCutAxisJet n i d f
    have h := hasDerivAt_mean_line (cutDensity_measurable n a) (cutPrice_finite 1 n a).1 i x r
    simp_rw [carrierCutMeanReadout_apply]
    change deriv (fun s => carrierMeanReadout (cutDensity n a) (x + s • axis i)) r = _
    rw [h.deriv]
    apply carrierMeanReadout_congr
    apply cylinder_ae_section (f := fun p : PhaseFrequency =>
      phaseModeDerivative 0 i (cutDensity n a) p.1 p.2)
        (g := ⇑(cylinderCut n (cylinderCutDerivative 0 n i a))) _ 0
    rw [cylinderCut_cutDerivative]
    filter_upwards [cylinderCutDerivative_ae 0 n i a,cylinderCut_ae n a] with p hD hP
    change auxModeMultiplier 0 i p.1 p.2 * cylinderCut n a p = cylinderCutDerivative 0 n i a p
    by_cases hp : p ∈ cylinderCutSet n
    · simp only [hD,hP,Set.indicator_of_mem hp]
    · simp only [hD,hP,Set.indicator_of_notMem hp,mul_zero]

/-- The signed Kirchhoff estimate on the commuted cutoff wave. Its
forcing hypotheses are the value and ordinary gradient of the
commuted physical forcing, uniformly on the signed integration slab. -/
theorem carrierCut_axis_timeMean_le_of_commuted_source (Q : ℝ) (n : ℕ)
    {t T : ℝ} (ht : |t| < T) (x : Space3) (i : Axis) (d : ℕ)
    (u v F : ℝ → CylinderL2)
    (hu : ∀ s ∈ Ioo (-T) T, HasDerivAt u (v s) s)
    (hv : ∀ s ∈ Ioo (-T) T, HasDerivAt v (-cylinderCutWaveFrequencySq Q n (u s) + F s) s)
    (hF : Continuous F)
    {b : Space3 → ℝ} (hb : Integrable b volume)
    (hB : ∀ᵐ k ∂volume,
      ‖k‖ * ‖(carrierCutAxisJet n i d (u 0)) (0,k)‖ +
        ‖(carrierCutAxisJet n i d (v 0)) (0,k)‖ ≤ b k)
    (M N : ℝ → ℝ) (hM : ContinuousOn M (uIcc 0 t)) (hN : ContinuousOn N (uIcc 0 t))
    (hFM : ∀ s ∈ uIcc 0 t, ∀ y,
      |carrierRealMean n (fun r => carrierCutAxisJet n i d (F r)) s y| ≤ M s)
    (hDN : ∀ s ∈ uIcc 0 t, ∀ y,
      ‖carrierCutRealMeanGradient n (fun r => carrierCutAxisJet n i d (F r)) (s,y)‖ ≤ N s) :
    |(iteratedDeriv d (fun r : ℝ => carrierCutMeanReadout n (x + r • axis i) (v t)) 0).re| ≤
      ‖(auxFourierNormalization : ℂ)‖ * (∫ k, b k) + ∫ s in Ι 0 t, (M s + T * N s) := by
  let D := carrierCutAxisJet n i d
  have hU s hs := (D.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hu s hs)
  have hV s hs := (D.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hv s hs)
  have hcomm s :
      D (-cylinderCutWaveFrequencySq Q n (u s) + F s) =
        -cylinderCutWaveFrequencySq Q n (D (u s)) + D (F s) := by
    simp only [D,map_add,map_neg,carrierCutAxisJet_waveFrequencySq]
  have h := carrierRealMean_signed_rates_le Q n ht x (fun s => D (u s)) (fun s => D (v s))
    (fun s => D (F s)) (fun s _ => cylinderCut_carrierCutAxisJet n i d (u s))
    (fun s hs => hU s hs) (fun s hs => (hV s hs).congr_deriv (hcomm s))
    (D.continuous.comp hF) hb hB M N hM hN hFM hDN
  simpa only [iteratedDeriv_carrierCutMean_line,zero_smul,add_zero,carrierRealMean,D] using h.1

end QG.Scalar.Geometry.AuxiliaryPrice
