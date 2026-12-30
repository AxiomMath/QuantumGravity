import QG.Scalar.Measurements.Stations.Waves.StationWaveWindow
import QG.Scalar.Measurements.Stations.Waves.StationWaveComplex
import QG.Scalar.Measurements.Stations.Waves.StationWaveRadialPair
import QG.Scalar.Measurements.Stations.Waves.StationWaveSignedLists

/-! Assemble complex loaded paths and retain their physical radial pairing. -/

open Filter MeasureTheory Set QG.ScalarModel.Null
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationWardComplexVelocity {T b : ℝ} (ht : 0 < T) (hb : T < b)
    {ψ : ℝ × ℝ → ℝ} (cut : StationWaveWindow 0 T b ψ)
    (J : Finset ModeIndex) (Y Z : ModeIndex → ℝ × ℝ → ℝ)
    (w : ModeIndex → ℝ × ℝ → ℂ) (F : ModeIndex → ℝ → Lp ℂ 2 (volume : Measure ℝ))
    (hw : ∀ j, Continuous (w j))
    (hF : ∀ j t, ⇑(F j t) =ᵐ[volume] fun r => w j (t,r))
    (U V W X : ModeIndex → ℝ → Lp ℝ 2 (volume : Measure ℝ))
    (hu : ∀ j, Continuous (V j) ∧ (∀ t, HasDerivAt (U j) (V j t) t) ∧
      U j 0 = 0 ∧ U j T = 0 ∧
      ∀ t, ⇑(U j t) =ᵐ[volume] fun r => stationWaveLoad ψ (Y j) (t,r))
    (hz : ∀ j, Continuous (X j) ∧ (∀ t, HasDerivAt (W j) (X j t) t) ∧
      W j 0 = 0 ∧ W j T = 0 ∧
      ∀ t, ⇑(W j t) =ᵐ[volume] fun r => stationWaveLoad ψ (Z j) (t,r)) :
    ∃ P Q : ModeIndex → ℝ → Lp ℂ 2 (volume : Measure ℝ),
      (∀ j, Continuous (Q j) ∧ (∀ t, HasDerivAt (P j) (Q j t) t) ∧
        P j 0 = 0 ∧ P j T = 0) ∧
      (∑ j ∈ J, ∫ t in (0:ℝ)..T, ‖Q j t‖^2) ≤
        2 * ((∑ j ∈ J, ∫ t in (0:ℝ)..T, ‖V j t‖^2) +
          ∑ j ∈ J, ∫ t in (0:ℝ)..T, ‖X j t‖^2) ∧
      ∀ j, (∫ t in (0:ℝ)..T, (⟪P j t,F j t⟫_ℂ).im) =
        ∫ t in (0:ℝ)..T, ∫ r in (0:ℝ)..b,
          Y j (t,r) * stationWaveLoad ψ (Complex.im ∘ w j) (t,r) -
          Z j (t,r) * stationWaveLoad ψ (Complex.re ∘ w j) (t,r) := by
  classical
  let P (j : ModeIndex) (t : ℝ) :=
    stationWaveComplex (U j t) + Complex.I • stationWaveComplex (W j t)
  let Q (j : ModeIndex) (t : ℝ) :=
    stationWaveComplex (V j t) + Complex.I • stationWaveComplex (X j t)
  have hQ (j : ModeIndex) : Continuous (Q j) :=
    (stationWaveComplex.continuous.comp (hu j).1).add
      ((stationWaveComplex.continuous.comp (hz j).1).const_smul Complex.I)
  refine ⟨P, Q, ?_, ?_, ?_⟩
  · intro j
    refine ⟨hQ j, ?_, ?_, ?_⟩
    · intro t
      have hReal := stationWaveComplex.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
        t ((hu j).2.1 t)
      have hImag := stationWaveComplex.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
        t ((hz j).2.1 t)
      exact hReal.add (hImag.const_smul Complex.I)
    · simp only [P, (hu j).2.2.1, (hz j).2.2.1, map_zero, smul_zero, add_zero]
    · simp only [P, (hu j).2.2.2.1, (hz j).2.2.2.1, map_zero, smul_zero, add_zero]
  · rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hV : IntervalIntegrable (fun t => ‖V j t‖^2) volume 0 T :=
      ((hu j).1.norm.pow 2).intervalIntegrable 0 T
    have hX : IntervalIntegrable (fun t => ‖X j t‖^2) volume 0 T :=
      ((hz j).1.norm.pow 2).intervalIntegrable 0 T
    rw [← intervalIntegral.integral_add hV hX, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht.le
      (((hQ j).norm.pow 2).intervalIntegrable 0 T) ((hV.add hX).const_mul 2) ?_
    intro t _
    have hNorm : ‖Q j t‖ ≤ ‖V j t‖ + ‖X j t‖ := by
      simpa only [Q, norm_smul, Complex.norm_I, one_mul, stationWaveComplex.norm_map] using
        norm_add_le (stationWaveComplex (V j t)) (Complex.I • stationWaveComplex (X j t))
    change ‖Q j t‖^2 ≤ 2 * (‖V j t‖^2 + ‖X j t‖^2)
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hNorm 2, sq_nonneg (‖V j t‖ - ‖X j t‖)]
  · intro j
    have hRep (t : ℝ) : ⇑(P j t) =ᵐ[volume] fun r : ℝ => if 0 < r then
        ψ (t,r) • ((Y j (t,r):ℂ) + Complex.I * (Z j (t,r):ℂ)) else 0 := by
      filter_upwards [Lp.coeFn_add (stationWaveComplex (U j t))
          (Complex.I • stationWaveComplex (W j t)),
        Lp.coeFn_smul Complex.I (stationWaveComplex (W j t)),
        stationWaveComplex_apply (U j t), stationWaveComplex_apply (W j t),
        (hu j).2.2.2.2 t, (hz j).2.2.2.2 t] with r hadd hsmul hReal hImag hy hz
      simp only [P, hadd, Pi.add_apply, hsmul, Pi.smul_apply, hReal, hImag, hy, hz]
      by_cases hr : 0 < r
      · simp only [stationWaveLoad, hr, ite_true, Complex.ofReal_mul, Complex.real_smul, smul_eq_mul]
        ring
      · simp [stationWaveLoad, hr]
    apply intervalIntegral.integral_congr
    intro t ht'
    have ht0 : 0 ≤ t := (show t ∈ Icc 0 T by simpa only [uIcc_of_le ht.le] using ht').1
    have hOff (r : ℝ) (hr : b ≤ r) : ψ (t,r) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h =>
        (cut.support (t,r) h).2.2.not_ge (by dsimp; linarith only [ht0, hr])
    exact (stationWaveRadialPair (ht.trans hb) (fun r => Y j (t,r)) (fun r => Z j (t,r))
      (fun r => ψ (t,r)) (fun r => cut.bound (t,r)) hOff (fun r => w j (t,r))
      (cut.smooth.continuous.comp (continuous_const.prodMk continuous_id))
      ((hw j).comp (continuous_const.prodMk continuous_id)) (hRep t) (hF j t)).1

end QG.Scalar.Measurements.Stations
