import QG.Scalar.Measurements.Stations.Waves.StationWaveProjection
import QG.Scalar.Measurements.NullFaces.Operators.FaceProjectedGreenRows
import QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

/-! Smooth annular vectors are dense on the physical momentum screen and on its shells. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open ScalarModel Boson Set Filter MeasureTheory Metric
open scoped ContDiff Topology

set_option autoImplicit false

open private annular_weight from QG.Scalar.Fields.Reconstruction.ReadingBasis
open private stationWaveProjection_measurable from QG.Scalar.Measurements.Stations.Waves.StationWaveProjection
open private openingIndicator_ampLp from QG.Scalar.Dynamics.Einstein.Opening.OpeningIntervalMotion
open private annulus_indicator_valid from QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability
open private ampDensity ampDensity_integrable ampDensity_weighted normAmp_eq_integral_density from
  QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

theorem stationWaveAnnular_approx (v : QG.Scalar.Laboratory.FaceOneBody) :
    ∀ ε > (0:ℝ), ∃ z : Amp, ∃ hz : Annular z, ‖QG.Scalar.Laboratory.faceOneBodyOfAmp z hz.1 - v‖ ≤ ε := by
  intro ε hε
  have hv := QG.Scalar.Laboratory.faceOneBodyBand_valid v
  obtain ⟨z, hz, hNear⟩ := Fields.annular_approx_amp hv hε
  refine ⟨z, hz, ?_⟩
  change ‖ampLp z - v.val‖ ≤ ε
  rw [norm_sub_rev, ← QG.Scalar.Laboratory.ampLp_faceOneBodyBand_rep v, ← ampLp_sub hv hz.1,
    ampLp_norm (amplitude_sub hv hz.1)]
  exact hNear.le

theorem stationWaveShell_approx {b H : ℝ} (hb : 0 < b) (hH : 1 ≤ H) (v : QG.Scalar.Laboratory.FaceOneBody)
    (hv : stationWaveProjection b H v.val = v.val) :
    ∀ ε > (0:ℝ), ∃ z : Amp, ∃ hz : Annular z, ‖QG.Scalar.Laboratory.faceOneBodyOfAmp z hz.1 - v‖ ≤ ε ∧
      ∀ k ∈ tsupport z, H < 1+b*‖k‖ ∧ 1+b*‖k‖ < 2*H := by
  intro ε hε
  obtain ⟨g, hg, hNear⟩ := stationWaveAnnular_approx v (ε/2) (half_pos hε)
  let weight (k : Space3) := 1+b*‖k‖
  have hWeight : Continuous weight := continuous_const.add (continuous_const.mul continuous_norm)
  let S : Set Space3 := {k | H ≤ weight k ∧ weight k < 2*H}
  have hS : MeasurableSet S := stationWaveProjection_measurable b H
  let cut := S.indicator g
  have hCut : Amplitude cut := annulus_indicator_valid hS hg.1
  have hCutNear : ‖ampLp cut - v.val‖ ≤ ε/2 := by
    have hRep : stationWaveProjection b H (ampLp g) = ampLp cut := openingIndicator_ampLp hS hg.1
    rw [← hRep, ← hv, ← map_sub]
    exact (stationWaveProjection_contract b H (ampLp g - v.val)).trans hNear
  let δ (n : ℕ) := H / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := div_pos (zero_lt_one.trans_le hH) (by positivity)
  have hδLim : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)).const_mul H
  let U (n : ℕ) : Set Space3 := {k | H+δ n < weight k ∧ weight k < 2*H-δ n}
  let K (n : ℕ) : Set Space3 := {k | H+2*δ n ≤ weight k ∧ weight k ≤ 2*H-2*δ n}
  have hU (n : ℕ) : IsOpen (U n) := (isOpen_lt continuous_const hWeight).inter
    (isOpen_lt hWeight continuous_const)
  have hK (n : ℕ) : IsClosed (K n) := (isClosed_le continuous_const hWeight).inter
    (isClosed_le hWeight continuous_const)
  have hKU (n : ℕ) : K n ⊆ U n := by
    intro k hk
    change H+2*δ n ≤ weight k ∧ weight k ≤ 2*H-2*δ n at hk
    exact ⟨by linarith [hk.1, hδ n], by linarith [hk.2, hδ n]⟩
  choose χ hχ hRange hSupport hOne using fun n =>
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) (hU n) (hK n) (hKU n)
  let z (n : ℕ) := weightedAmp g (χ n)
  have hz (n : ℕ) : Annular (z n) :=
    annular_weight hg (fun m => (hχ n).of_le (WithTop.coe_le_coe.mpr le_top))
  have hTop (n : ℕ) (k : Space3) (hk : k ∈ tsupport (z n)) :
      H < weight k ∧ weight k < 2*H := by
    have hSub : U n ⊆ {q : Space3 | H+δ n ≤ weight q ∧ weight q ≤ 2*H-δ n} :=
      fun _ hq => ⟨hq.1.le, hq.2.le⟩
    have hClosed : IsClosed {q : Space3 | H+δ n ≤ weight q ∧ weight q ≤ 2*H-δ n} :=
      (isClosed_le continuous_const hWeight).inter (isClosed_le hWeight continuous_const)
    have hIn := closure_minimal hSub hClosed
      (by simpa only [tsupport, hSupport n] using tsupport_smul_subset_left (χ n) g hk)
    exact ⟨by linarith [hIn.1, hδ n], by linarith [hIn.2, hδ n]⟩
  let ρ := S.indicator (fun _ => (1 : ℝ))
  let diff (n : ℕ) (k : Space3) := χ n k - ρ k
  have hDiff (n : ℕ) : z n - cut = weightedAmp g (diff n) := by
    funext k
    by_cases hk : k ∈ S
    · simp only [z, cut, weightedAmp, Pi.sub_apply, indicator_of_mem hk, diff, ρ, sub_smul, one_smul]
    · simp only [z, cut, weightedAmp, Pi.sub_apply, indicator_of_notMem hk, diff, ρ, sub_zero]
  have hDiffBound (n : ℕ) (k : Space3) : |diff n k| ≤ 1 := by
    have hχk : χ n k ∈ Icc (0 : ℝ) 1 := hRange n ⟨k, rfl⟩
    by_cases hk : k ∈ S
    · simp only [diff, ρ, indicator_of_mem hk, abs_le]
      exact ⟨by linarith [hχk.1], by linarith [hχk.2]⟩
    · simp only [diff, ρ, indicator_of_notMem hk, sub_zero, abs_of_nonneg hχk.1]
      exact hχk.2
  have hBoundary : ∀ᵐ k : Space3 ∂volume, weight k ≠ H := by
    have hSet : {k : Space3 | weight k = H} = sphere 0 ((H-1)/b) := by
      ext k
      change 1+b*‖k‖ = H ↔ k ∈ sphere 0 ((H-1)/b)
      rw [mem_sphere, dist_zero_right, eq_div_iff hb.ne', mul_comm ‖k‖]
      constructor <;> intro hk <;> linarith
    exact ae_iff.mpr (by simpa only [not_not, hSet] using
      Measure.addHaar_sphere (volume : Measure Space3) 0 ((H-1)/b))
  have hEventually : ∀ᵐ k ∂volume, ∀ᶠ n in atTop, diff n k = 0 := by
    filter_upwards [hBoundary] with k hk
    by_cases hkS : k ∈ S
    · have hLeft : H < weight k := lt_of_le_of_ne hkS.1 hk.symm
      have hLimit : Tendsto (fun n => 2*δ n) atTop (𝓝 0) := by
        simpa only [mul_zero] using hδLim.const_mul (2 : ℝ)
      filter_upwards [hLimit.eventually (Iio_mem_nhds
        (lt_min (sub_pos.mpr hLeft) (sub_pos.mpr hkS.2)))] with n hn
      have hkK : k ∈ K n := ⟨by linarith [hn.trans_le (min_le_left _ _)],
        by linarith [hn.trans_le (min_le_right _ _)]⟩
      simp only [diff, ρ, indicator_of_mem hkS, (hOne n k).mp hkK, sub_self]
    · refine .of_forall fun n => ?_
      have hkU : k ∉ U n := fun h => hkS
        ⟨by linarith [h.1, hδ n], by linarith [h.2, hδ n]⟩
      have hχ0 : χ n k = 0 := by
        apply Function.notMem_support.mp
        rwa [hSupport n]
      simp only [diff, ρ, indicator_of_notMem hkS, hχ0, sub_zero]
  have hError (n : ℕ) : Amplitude (z n - cut) := amplitude_sub (hz n).1 hCut
  have hIntegrals : Tendsto (fun n => ∫ k, ampDensity (z n - cut) k) atTop (𝓝 0) := by
    have h : Tendsto (fun n => ∫ k, ampDensity (z n - cut) k) atTop
        (𝓝 (∫ _ : Space3, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (ampDensity g)
        (fun n => (ampDensity_integrable (hError n)).aestronglyMeasurable)
        (ampDensity_integrable hg.1) ?_ ?_
      · intro n
        filter_upwards with k
        rw [hDiff, ampDensity_weighted, norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
        have hPos : 0 ≤ ampDensity g k := Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [Real.norm_of_nonneg hPos]
        refine mul_le_of_le_one_left hPos ?_
        exact (pow_le_pow_left₀ (abs_nonneg _) (hDiffBound n k) 2).trans_eq (by norm_num)
      · exact hEventually.mono fun k hk => tendsto_const_nhds.congr' (hk.mono fun n hn => by
          change (0 : ℝ) = ampDensity (z n - cut) k
          rw [hDiff, ampDensity_weighted, hn]
          norm_num)
    simpa only [integral_zero] using h
  have hConverges : Tendsto (fun n => normAmp (z n - cut)) atTop (𝓝 0) := by
    simp_rw [normAmp_eq_integral_density (hError _)]
    simpa only [Real.sqrt_zero, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hIntegrals
  obtain ⟨n, hn⟩ := (hConverges.eventually (Iio_mem_nhds (half_pos hε))).exists
  refine ⟨z n, hz n, ?_, hTop n⟩
  change ‖ampLp (z n) - v.val‖ ≤ ε
  refine (show ‖ampLp (z n) - v.val‖ ≤ ‖ampLp (z n) - ampLp cut‖ + ‖ampLp cut - v.val‖ by
    simpa only [dist_eq_norm] using dist_triangle (ampLp (z n)) (ampLp cut) v.val).trans ?_
  rw [← ampLp_sub (hz n).1 hCut, ampLp_norm (hError n)]
  exact (add_le_add hn.le hCutNear).trans_eq (by ring)

end QG.Scalar.Measurements.Stations
