import QG.Scalar.Measurements.Stations.Pulses.StationPulseMoments
import Mathlib.Analysis.Real.Pi.Bounds

/-! Scalar pulse primitives and uniform bounds on their prefixes. -/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate Interval

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Shares

set_option autoImplicit false

variable (h : ℝ → ℝ) (σ : ℝ)

def stationPulseSlope (s : ℝ) : ℂ :=
  (s:ℂ)*(h s:ℂ)*cis (2 * ∫ u in -σ..s, h u)

def stationPulseLinear (s : ℝ) : ℂ :=
  2 * ∫ t in -σ..s, stationPulseSlope h σ t

def stationPulseQuadratic (s : ℝ) : ℂ :=
  2 * ∫ t in -σ..s, (t:ℂ) * stationPulseSlope h σ t

def stationPulseOrdered (s : ℝ) : ℂ :=
  ∫ t in -σ..s, 2*Complex.I*(t:ℂ)^2*(h t:ℂ) -
    2*stationPulseSlope h σ t * conj (stationPulseLinear h σ t)

theorem stationPulseIntegral (hp : pulse h σ) :
    let g := stationPulseSlope h σ
    let a := stationPulseLinear h σ
    let b := stationPulseQuadratic h σ
    let d := stationPulseOrdered h σ
    (∀ t, HasDerivAt a (2*g t) t ∧ HasDerivAt b (2*(t:ℂ)*g t) t ∧
      HasDerivAt d (2*Complex.I*(t:ℂ)^2*(h t:ℂ)-2*g t*conj (a t)) t) ∧
    ∀ t ∈ Set.Icc (-σ) σ, ‖a t‖ ≤ 30*σ ∧ ‖b t‖ ≤ 30*σ^2 ∧ ‖d t‖ ≤ 1000*σ^2 := by
  let f (t : ℝ) := cis (2 * ∫ u in -σ..t, h u)
  let g := stationPulseSlope h σ
  let a := stationPulseLinear h σ
  let b := stationPulseQuadratic h σ
  let d := stationPulseOrdered h σ
  let k (t : ℝ) := 2 * Complex.I * (t : ℂ)^2 * (h t : ℂ) - 2 * g t * conj (a t)
  have hfDeriv (t : ℝ) : HasDerivAt f (2 * Complex.I * (h t : ℂ) * f t) t :=
    (stationPulseMoments hp).1 t
  obtain ⟨hσ, hSmooth, hSupport, _, hNonneg, hMass, _, _⟩ := hp
  have hc : Continuous h := (hSmooth 0).continuous
  have hcℂ : Continuous (fun t => (h t : ℂ)) := Complex.continuous_ofReal.comp hc
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hfDeriv t).continuousAt
  have hg : Continuous g := (Complex.continuous_ofReal.mul hcℂ).mul hf
  have hFTC (q : ℝ → ℂ) (hq : Continuous q) (t : ℝ) :
      HasDerivAt (fun s => ∫ u in -σ..s, q u) (q t) t :=
    intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable (-σ) t)
      hq.stronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt
  have haDeriv (t : ℝ) : HasDerivAt a (2 * g t) t :=
    (hFTC g hg t).const_mul 2
  have ha : Continuous a := continuous_iff_continuousAt.mpr fun t => (haDeriv t).continuousAt
  have hbDeriv (t : ℝ) : HasDerivAt b (2 * (t : ℂ) * g t) t := by
    have hDeriv : HasDerivAt b (2 * ((t : ℂ) * g t)) t :=
      (hFTC (fun u => (u : ℂ) * g u) (Complex.continuous_ofReal.mul hg) t).const_mul 2
    simpa only [mul_assoc] using hDeriv
  have hk : Continuous k :=
    ((continuous_const.mul (Complex.continuous_ofReal.pow 2)).mul hcℂ).sub
      ((continuous_const.mul hg).mul (Complex.continuous_conj.comp ha))
  refine ⟨fun t => ⟨haDeriv t, hbDeriv t, hFTC k hk t⟩, ?_⟩
  have hTotalMass : (∫ t in -σ..σ, h t) = 9 * Real.pi / 2 := by
    rw [intervalIntegral.integral_of_le (by linarith : -σ ≤ σ), ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc,
      indicator_eq_self.2 (fun _ ht => hSupport (subset_closure ht))]
    exact hMass
  have hPrefixMass (t : ℝ) (ht : t ∈ Icc (-σ) σ) : (∫ u in -σ..t, h u) ≤ 15 := by
    calc
      _ ≤ ∫ u in -σ..σ, h u :=
        intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (Filter.Eventually.of_forall hNonneg) (hc.intervalIntegrable (-σ) σ)
      _ ≤ 15 := by rw [hTotalMass]; linarith only [Real.pi_lt_d2]
  have hIntegralBound (q : ℝ → ℂ) {C : ℝ} (hC : 0 ≤ C)
      (hq : ∀ u ∈ Icc (-σ) σ, ‖q u‖ ≤ C * h u) (t : ℝ) (ht : t ∈ Icc (-σ) σ) :
      ‖∫ u in -σ..t, q u‖ ≤ 15 * C := by
    calc
      _ ≤ ∫ u in -σ..t, C * h u :=
        intervalIntegral.norm_integral_le_of_norm_le ht.1
          (Filter.Eventually.of_forall fun u hu => hq u ⟨hu.1.le, hu.2.trans ht.2⟩)
          ((continuous_const.mul hc).intervalIntegrable (-σ) t)
      _ = C * (∫ u in -σ..t, h u) := intervalIntegral.integral_const_mul C h
      _ ≤ 15 * C := by
        rw [mul_comm 15 C]
        exact mul_le_mul_of_nonneg_left (hPrefixMass t ht) hC
  have hAbs (u : ℝ) (hu : u ∈ Icc (-σ) σ) : |u| ≤ σ := abs_le.mpr hu
  have hAbsSq (u : ℝ) (hu : u ∈ Icc (-σ) σ) : |u|^2 ≤ σ^2 :=
    pow_le_pow_left₀ (abs_nonneg _) (hAbs u hu) 2
  have hgNorm (u : ℝ) : ‖g u‖ = |u| * h u := by
    simp only [g, stationPulseSlope, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hNonneg u), cis, Complex.norm_exp_I_mul_ofReal, mul_one]
  have haBound (t : ℝ) (ht : t ∈ Icc (-σ) σ) : ‖a t‖ ≤ 30 * σ := by
    have he := hIntegralBound g hσ.le
      (fun u hu => (hgNorm u).trans_le (mul_le_mul_of_nonneg_right (hAbs u hu) (hNonneg u))) t ht
    change ‖2 * ∫ u in -σ..t, g u‖ ≤ _
    rw [norm_mul, Complex.norm_ofNat]
    linarith only [he]
  have hbBound (t : ℝ) (ht : t ∈ Icc (-σ) σ) : ‖b t‖ ≤ 30 * σ^2 := by
    have he := hIntegralBound (fun u => (u : ℂ) * g u) (sq_nonneg σ) (fun u hu => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hgNorm, ← mul_assoc, ← pow_two]
      exact mul_le_mul_of_nonneg_right (hAbsSq u hu) (hNonneg u)) t ht
    change ‖2 * ∫ u in -σ..t, (u : ℂ) * g u‖ ≤ _
    rw [norm_mul, Complex.norm_ofNat]
    linarith only [he]
  have hkNorm (u : ℝ) (hu : u ∈ Icc (-σ) σ) : ‖k u‖ ≤ (62 * σ^2) * h u := by
    dsimp only [k]
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hNonneg u), Complex.norm_conj, hgNorm]
    have hFirst : 2 * |u|^2 * h u ≤ 2 * σ^2 * h u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hAbsSq u hu) (by norm_num)) (hNonneg u)
    have hSecond : 2 * (|u| * h u) * ‖a u‖ ≤ 2 * (σ * h u) * (30 * σ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hAbs u hu) (hNonneg u)) (by norm_num))
        (haBound u hu) (norm_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg hσ.le (hNonneg u)))
    nlinarith only [hFirst, hSecond]
  intro t ht
  refine ⟨haBound t ht, hbBound t ht, ?_⟩
  change ‖∫ u in -σ..t, k u‖ ≤ _
  exact (hIntegralBound k (by positivity) hkNorm t ht).trans (by nlinarith [sq_nonneg σ])

end QG.Scalar.Measurements.Stations
