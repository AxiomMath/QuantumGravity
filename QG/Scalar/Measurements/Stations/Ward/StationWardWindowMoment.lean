import QG.Scalar.Measurements.Stations.Waves.StationWaveMoments
import QG.Scalar.BlackHoles.Records.Outgoing.ClockParseval

/-! Bounds on the path and derivative energies from the normalized Fourier coefficients. -/

open MeasureTheory Set QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The zeroth and second time moments control the path and derivative on the
full window when the path vanishes at its endpoints. -/
theorem stationWardWindowMoment {l : ℝ} (hl : 0 < l) :
    ∃ D ≥ (1:ℝ), ∀ (P V : ModeIndex → ℝ → Lp ℝ 2 (volume : Measure ℝ)),
    (∀ j, Continuous (V j)) → (∀ j t, HasDerivAt (P j) (V j t) t) →
    (∀ j, P j 0 = 0 ∧ P j l = 0) →
    ∀ (J : Finset ModeIndex) (C : ℝ),
      ((∀ S : Finset (ModeIndex × ℤ),
        (∑ i ∈ S, (1+|(i.2:ℝ)|)^2 * ‖stationWaveCoeff hl P i‖^2) ≤ C) →
        (∑ j ∈ J, ∫ t in (0:ℝ)..l, ‖P j t‖^2 + ‖V j t‖^2) ≤ D * C) ∧
      ((∀ S : Finset (ModeIndex × ℤ), (∑ i ∈ S, ‖stationWaveCoeff hl P i‖^2) ≤ C) →
        (∑ j ∈ J, ∫ t in (0:ℝ)..l, ‖P j t‖^2) ≤ C) := by
  classical
  let d := 2 * Real.pi / l
  let D := 1 + d^2
  have hD : 1 ≤ D := by dsimp only [D]; linarith only [sq_nonneg d]
  refine ⟨D, hD, ?_⟩
  intro P V hVc hDeriv hEndpoint J C
  have hPc (j : ModeIndex) : Continuous (P j) :=
    continuous_iff_continuousAt.mpr fun t => (hDeriv j t).continuousAt
  have hParseval (F : ModeIndex → ℝ → Lp ℝ 2 (volume : Measure ℝ)) (j : ModeIndex)
      (hF : Continuous (F j)) :
      HasSum (fun k : ℤ => ‖stationWaveCoeff hl F (j,k)‖^2)
        (∫ t in (0:ℝ)..l, ‖F j t‖^2) := by
    let f := stationWaveComplex ∘ F j
    have hf : Continuous f := stationWaveComplex.continuous.comp hF
    obtain ⟨b, hb⟩ := (isCompact_Icc (a := (0:ℝ)) (b := l)).exists_bound_of_continuousOn
      hf.continuousOn
    have hmem : MemLp f 2 (volume.restrict (Ioc (0:ℝ) l)) :=
      MemLp.of_bound hf.aestronglyMeasurable b
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => hb t (Ioc_subset_Icc_self ht))
    simpa only [stationWaveCoeff, f, Function.comp_apply, stationWaveComplex.norm_map] using
      Records.hasSum_sq_clockColumnCoeffOn hl hmem
  have hCoeff (j : ModeIndex) (k : ℤ) :
      ‖stationWaveCoeff hl V (j,k)‖^2 = (d * (k:ℝ))^2 * ‖stationWaveCoeff hl P (j,k)‖^2 := by
    have hF (t : ℝ) : HasDerivAt (stationWaveComplex ∘ P j) (stationWaveComplex (V j t)) t :=
      stationWaveComplex.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hDeriv j t)
    have hF' : Continuous (stationWaveComplex ∘ V j) := stationWaveComplex.continuous.comp (hVc j)
    have hZero : (stationWaveComplex ∘ P j) 0 = 0 := by simp only [Function.comp_apply, (hEndpoint j).1, map_zero]
    have hEnd : (stationWaveComplex ∘ P j) l = 0 := by simp only [Function.comp_apply, (hEndpoint j).2, map_zero]
    have hScale : Records.dialCenteredFreq (l-0) k = d * (k:ℝ) := by
      simp only [Records.dialCenteredFreq, sub_zero, d]
      ring
    simp only [stationWaveCoeff]
    rw [Records.clockColumnCoeffOn_deriv (f' := stationWaveComplex ∘ V j) hl hF hF' hZero hEnd, hScale, norm_smul,
      mul_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hSum (j : ModeIndex) : HasSum (fun k : ℤ =>
        ‖stationWaveCoeff hl P (j,k)‖^2 + ‖stationWaveCoeff hl V (j,k)‖^2)
      (∫ t in (0:ℝ)..l, ‖P j t‖^2 + ‖V j t‖^2) := by
    have hp : IntervalIntegrable (fun t => ‖P j t‖^2) volume 0 l :=
      ((hPc j).norm.pow 2).intervalIntegrable 0 l
    have hv : IntervalIntegrable (fun t => ‖V j t‖^2) volume 0 l :=
      ((hVc j).norm.pow 2).intervalIntegrable 0 l
    rw [intervalIntegral.integral_add hp hv]
    exact (hParseval P j (hPc j)).add (hParseval V j (hVc j))
  have hPoint (j : ModeIndex) (k : ℤ) :
      ‖stationWaveCoeff hl P (j,k)‖^2 + ‖stationWaveCoeff hl V (j,k)‖^2 ≤
        D * ((1+|(k:ℝ)|)^2 * ‖stationWaveCoeff hl P (j,k)‖^2) := by
    have h₁ : (1:ℝ)^2 ≤ (1+|(k:ℝ)|)^2 :=
      pow_le_pow_left₀ zero_le_one (by linarith only [abs_nonneg (k:ℝ)]) 2
    have hk := pow_le_pow_left₀ (abs_nonneg (k:ℝ))
      (show |(k:ℝ)| ≤ 1 + |(k:ℝ)| by linarith) 2
    rw [sq_abs] at hk
    rw [hCoeff, mul_pow, ← one_add_mul, ← mul_assoc D]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold D
    rw [add_mul]
    have hd := mul_le_mul_of_nonneg_left hk (sq_nonneg d)
    linarith only [h₁, hd]
  constructor
  · intro h
    refine le_of_tendsto' (hasSum_sum (s := J) fun j _ => hSum j) fun S => ?_
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ j ∈ J, ∑ k ∈ S, D * ((1+|(k:ℝ)|)^2 * ‖stationWaveCoeff hl P (j,k)‖^2) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hPoint j k
      _ = D * ∑ i ∈ J ×ˢ S, (1+|(i.2:ℝ)|)^2 * ‖stationWaveCoeff hl P i‖^2 := by
        rw [Finset.sum_product]
        simp only [Finset.mul_sum]
      _ ≤ D * C := mul_le_mul_of_nonneg_left (h (J ×ˢ S)) (zero_le_one.trans hD)
  · intro h
    refine le_of_tendsto' (hasSum_sum (s := J) fun j _ => hParseval P j (hPc j)) fun S => ?_
    rw [Finset.sum_comm]
    simpa only [Finset.sum_product] using h (J ×ˢ S)

end QG.Scalar.Measurements.Stations
