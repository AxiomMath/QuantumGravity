import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedReducedInputs
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedMeanCenteredFlight
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderStrongL1

/-! Transfer of the exact centered homogeneous mean at the original cutoff. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private norm_carrierMeanEntrance_time_aux fderiv_carrierCutMeanReadout_apply_axis
  from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanBudget
open private reopenedMean_gradient_apply from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedMeanCenteredFlight
open private cylinderL1_readout_modeNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderL1Readout

set_option maxRecDepth 5000
set_option maxHeartbeats 6000000

/-- The signed homogeneous time and spatial rates are stable under a change
of entrance velocity priced only in unweighted L¹ of its phase zero mode. -/
theorem carrierMean_homogeneous_velocity_difference_le (Q : ℝ) (n : ℕ)
    (t : ℝ) (x : Space3) (v w : CylinderL2) {B : ℝ≥0∞} (hB : B < ∞)
    (hΔ : eLpNorm (fun k => (v - w) (0,k)) 1 volume ≤ B) :
    let L := ‖(auxFourierNormalization : ℂ)‖ * B.toReal
    |carrierRealMean n (fun s => cylinderCutWaveCos Q n s v) t x -
      carrierRealMean n (fun s => cylinderCutWaveCos Q n s w) t x| ≤ L ∧
    ∀ i : Axis, |carrierCutRealMeanGradient n (fun s => cylinderCutWaveSine Q n s v) (t,x) (axis i) -
      carrierCutRealMeanGradient n (fun s => cylinderCutWaveSine Q n s w) (t,x) (axis i)| ≤ L := by
  let f (k : Space3) := (v - w) (0,k)
  change eLpNorm f 1 volume ≤ B at hΔ
  have hfi : Integrable f volume := memLp_one_iff_integrable.mp (hΔ.trans_lt hB)
  have h₀ : ⇑(0 : CylinderL2) =ᵐ[phaseFrequencyMeasure] fun _ => (0 : ℂ) :=
    Lp.coeFn_zero ℂ 2 phaseFrequencyMeasure
  have hMaj : ∀ᵐ k ∂volume, ‖k‖ * ‖(0 : CylinderL2) (0,k)‖ + ‖(v - w) (0,k)‖ ≤ ‖f k‖ := by
    filter_upwards [cylinder_ae_section h₀ 0] with k hk
    simp only [hk,norm_zero,mul_zero,zero_add,f,le_rfl]
  have hCost : (∫ k, ‖f k‖) ≤ B.toReal := by
    rw [integral_norm_eq_lintegral_enorm hfi.aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_enorm hfi.aestronglyMeasurable]
    exact ENNReal.toReal_mono hB.ne hΔ
  intro L
  have hL : ‖(auxFourierNormalization : ℂ)‖ * (∫ k, ‖f k‖) ≤ L :=
    mul_le_mul_of_nonneg_left hCost (norm_nonneg _)
  constructor
  · change |(carrierCutMeanReadout n x (cylinderCutWaveCos Q n t v)).re -
      (carrierCutMeanReadout n x (cylinderCutWaveCos Q n t w)).re| ≤ _
    rw [← Complex.sub_re, ← map_sub, ← map_sub]
    have h := norm_carrierMeanEntrance_time_aux Q n 0 (v - w) t x hfi.norm hMaj
    simp only [map_zero,zero_add] at h
    exact (Complex.abs_re_le_norm _).trans (h.trans hL)
  · intro i
    rw [reopenedMean_gradient_apply,reopenedMean_gradient_apply, ← Complex.sub_re, ← map_sub,
      ← map_sub, ← map_sub]
    have hS := norm_fderiv_carrierMeanEntrance_complex_apply_axis_le Q n 0 (v-w) t x i hfi.norm hMaj
    simp only [map_zero,zero_add,fderiv_carrierCutMeanReadout_apply_axis 0] at hS
    exact (Complex.abs_re_le_norm _).trans (hS.trans hL)

/-- Strong convergence of the same old cutoff rates, with the ordinary
weight used for the first-flight readout, gives a small L¹ error on the
zero harmonic before applying either free-wave multiplier. -/
theorem eventually_firstFlight_timeMean_cutoff_difference {I : Set ℝ}
    {v : ℕ → ℝ → CylinderL2} {V : ℝ → CylinderL2}
    (hConv : TendstoUniformlyOn v V atTop I) {H : ℝ≥0∞} (hH : H < ∞)
    (hHigh : ∀ᶠ n : ℕ in atTop, ∀ t ∈ I,
      eLpNorm (cylinderWeightedMode 2 (fun l ξ => v n t (l,ξ))) 2 phaseFrequencyMeasure ≤ H)
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ I,
      eLpNorm (fun k => (V t - v n t) (0,k)) 1 volume ≤ ENNReal.ofReal e := by
  obtain ⟨v₁,V₁,hv₁,hV₁,hLim⟩ := exists_cylinderL1_of_tendstoUniformlyOn hConv hH hHigh
  filter_upwards [hv₁, Metric.tendstoUniformlyOn_iff.mp hLim e he] with n hn hdist
  intro t ht
  let f := V₁ t - v₁ n t
  have hEq : ⇑f =ᵐ[phaseFrequencyMeasure] ⇑(V t - v n t) := by
    filter_upwards [Lp.coeFn_sub (V₁ t) (v₁ n t), Lp.coeFn_sub (V t) (v n t), hV₁ t ht, hn t ht]
      with k h1 h2 h3 h4
    simp only [f,h1,h2,Pi.sub_apply,h3,h4]
  have hN : ‖f‖ ≤ e := by simpa only [dist_eq_norm,f] using (hdist t ht).le
  rw [← eLpNorm_congr_ae (cylinder_ae_section hEq 0)]
  calc
    _ ≤ modeSourceNorm 0 1 (fun l k => f (l,k)) := by
      have h := ENNReal.le_tsum (f := fun l => eLpNorm (weightedMode 0 (fun m k => f (m,k)) l) 1 volume) 0
      have he : weightedMode 0 (fun m k => f (m,k)) 0 = fun k => f (0,k) := by
        funext k
        simp [weightedMode,auxModeWeight]
      rw [he] at h
      exact h
    _ = ‖f‖ₑ := cylinderL1_readout_modeNorm f
    _ ≤ _ := by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hN

/-- Match the actual reopened reduced Cauchy time rate to the old
cutoff homogeneous response. The two errors are the old strong-limit
error and the literal old-to-new zero harmonic. -/
theorem CarrierReopenedReducedInputs.signed_homogeneous_rates_of_old {c : Constants}
    {Q t τ : ℝ} {v : CarrierData} {Z : ℝ → Development} {a : ℝ → Aux} {B W : ℝ≥0∞}
    {E : CarrierReopenedFourierEntrance c Q t τ v Z a B W} (R : CarrierReopenedReducedInputs E)
    (n : ℕ) (j : ReducedComponent) (old oldCut : CylinderL2)
    {D L : ℝ≥0∞} (hD : D < ∞) (hL : L < ∞)
    (hLim : eLpNorm (fun k => (old - oldCut) (0,k)) 1 volume ≤ L)
    (hChange : eLpNorm (fun k => (R.velocity (0,j) - old) (0,k)) 1 volume ≤ D)
    (s : ℝ) (x : Space3) {A : ℝ}
    (hTime : |carrierRealMean n (fun r => cylinderCutWaveCos Q n r oldCut) s x| ≤ A)
    (hSpace : ∀ i : Axis, |carrierCutRealMeanGradient n (fun r => cylinderCutWaveSine Q n r oldCut)
      (s,x) (axis i)| ≤ A) :
    let C := A + ‖(auxFourierNormalization : ℂ)‖ * (D.toReal + L.toReal)
    |carrierRealMean n (fun r => cylinderCutWaveCos Q n r (R.velocity (0,j))) s x| ≤ C ∧
    ∀ i : Axis, |carrierCutRealMeanGradient n (fun r => cylinderCutWaveSine Q n r (R.velocity (0,j)))
      (s,x) (axis i)| ≤ C := by
  obtain ⟨hT₀,hS₀⟩ := carrierMean_homogeneous_velocity_difference_le Q n s x old oldCut hL hLim
  obtain ⟨hT₁,hS₁⟩ := carrierMean_homogeneous_velocity_difference_le Q n s x (R.velocity (0,j)) old hD hChange
  intro C
  constructor
  · have hOld := (abs_le.mp hTime)
    have hLim := (abs_le.mp hT₀)
    have hΔ := (abs_le.mp hT₁)
    dsimp only [C]
    rw [mul_add]
    exact abs_le.mpr ⟨by linarith only [hOld.1,hLim.1,hΔ.1],by linarith only [hOld.2,hLim.2,hΔ.2]⟩
  · intro i
    have hOld := abs_le.mp (hSpace i)
    have hLim := abs_le.mp (hS₀ i)
    have hΔ := abs_le.mp (hS₁ i)
    dsimp only [C]
    rw [mul_add]
    exact abs_le.mpr ⟨by linarith only [hOld.1,hLim.1,hΔ.1],by linarith only [hOld.2,hLim.2,hΔ.2]⟩

end QG.Scalar.Geometry.AuxiliaryPrice
