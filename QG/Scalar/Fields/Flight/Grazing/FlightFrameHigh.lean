import QG.Scalar.Fields.Flight.Grazing.FlightGrazingBand
import QG.Scalar.Geometry.Flow.TangentLaws

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false

open private xWeight_zero_eq from QG.Scalar.Geometry.Flow.AmplitudeCurve
open private norm_congr from QG.Scalar.Geometry.Flow.Composition
open private normAmp_complex_smul from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointHamiltonian

theorem flight_frame_high (c : Constants) {r : ℝ} (hr : 0 < r)
    {u v w z : Amp} (hu : Amplitude u) (hv : Amplitude v) (hw : Amplitude w)
    (hz : Amplitude z) (he : Amplitude (toEnergy c u)) (hf : Amplitude (vectorField w))
    (hEq : toEnergy c v =ᵐ[volume] vectorField z) :
    let f := {k : Space3 | r^2 ≤ ‖k‖}.indicator (w - z)
    Amplitude f ∧ normAmp f ≤
      normAmp (toEnergy c u - vectorField w) / r^2 + Real.sqrt c.hbar / r * normAmp (u - v) := by

  intro f
  let S : Set Space3 := {k | r^2 ≤ ‖k‖}
  let a := toEnergy c u - vectorField w
  let b := u - v
  let m₁ : Space3 → ℝ := S.indicator fun k => ‖k‖⁻¹
  let m₂ : Space3 → ℝ := S.indicator fun k => Real.sqrt (c.hbar * ‖k‖) * ‖k‖⁻¹
  let g₁ : Amp := (-Complex.I) • weightedAmp a m₁
  let g₂ : Amp := Complex.I • weightedAmp b m₂
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  have hWeight {y : Amp} (hy : Amplitude y) {s : Space3 → ℝ} {B : ℝ}
      (hs : Measurable s) (hB : ∀ k, |s k| ≤ B) :
      Amplitude (weightedAmp y s) ∧ normAmp (weightedAmp y s) ≤ B * normAmp y := by
    have hy₀ : X 0 y := by simpa only [X, xWeight_zero_eq] using hy
    simpa only [xNorm_zero_eq_normAmp] using
      weighted_amplitude_of_X hy₀ hs (fun k => by simpa only [pow_zero, mul_one] using hB k)
  have hCut : Amplitude f := by
    have hIndicator : weightedAmp (w-z) (S.indicator fun _ => (1 : ℝ)) = f := by
      funext k
      change S.indicator (fun _ => (1 : ℝ)) k • (w-z) k = S.indicator (w-z) k
      by_cases hk : k ∈ S <;> simp [hk]
    rw [← hIndicator]
    exact (hWeight (amplitude_sub hw hz) (measurable_const.indicator hS)
      (B := 1) (fun k => by by_cases hk : k ∈ S <;> simp [hk])).1
  have h₁ (k : Space3) : |m₁ k| ≤ (r^2)⁻¹ := by
    change |S.indicator (fun p => ‖p‖⁻¹) k| ≤ (r^2)⁻¹
    by_cases hk : k ∈ S
    · rw [indicator_of_mem hk, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg k))]
      exact inv_anti₀ (pow_pos hr 2) hk
    · simpa only [indicator_of_notMem hk, abs_zero] using inv_nonneg.mpr (sq_nonneg r)
  have h₂ (k : Space3) : |m₂ k| ≤ Real.sqrt c.hbar / r := by
    change |S.indicator (fun p => Real.sqrt (c.hbar * ‖p‖) * ‖p‖⁻¹) k| ≤ _
    by_cases hk : k ∈ S
    · have hRoot : r ≤ Real.sqrt ‖k‖ := Real.le_sqrt_of_sq_le hk
      have hRootPos : 0 < Real.sqrt ‖k‖ := hr.trans_le hRoot
      have hCancel : Real.sqrt ‖k‖ * ‖k‖⁻¹ = (Real.sqrt ‖k‖)⁻¹ := by
        calc
          _ = Real.sqrt ‖k‖ * (Real.sqrt ‖k‖ * Real.sqrt ‖k‖)⁻¹ := by
            rw [Real.mul_self_sqrt (norm_nonneg k)]
          _ = _ := by rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hRootPos.ne', one_mul]
      rw [indicator_of_mem hk, abs_of_nonneg (by positivity), Real.sqrt_mul c.quantum.le,
        mul_assoc, hCancel, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hr hRoot) (Real.sqrt_nonneg _)
    · simpa only [indicator_of_notMem hk, abs_zero] using
        div_nonneg (Real.sqrt_nonneg c.hbar) hr.le
  obtain ⟨ha, haNorm⟩ := hWeight (y := a) (s := m₁) (amplitude_sub he hf) (measurable_norm.inv.indicator hS) h₁
  obtain ⟨hb, hbNorm⟩ := hWeight (y := b) (s := m₂) (amplitude_sub hu hv)
    (((Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_norm)).mul
      measurable_norm.inv).indicator hS) h₂
  have hg₁ : Amplitude g₁ := amplitude_smul _ ha
  have hg₂ : Amplitude g₂ := amplitude_smul _ hb
  have hg₁Norm : normAmp g₁ ≤ normAmp a / r^2 := by
    change normAmp ((-Complex.I) • weightedAmp a m₁) ≤ _
    rw [normAmp_complex_smul ha, norm_neg, Complex.norm_I, one_mul, div_eq_inv_mul]
    exact haNorm
  have hg₂Norm : normAmp g₂ ≤ Real.sqrt c.hbar / r * normAmp b := by
    change normAmp (Complex.I • weightedAmp b m₂) ≤ _
    rw [normAmp_complex_smul hb, Complex.norm_I, one_mul]
    exact hbNorm
  have hSplit : f =ᵐ[volume] g₁ + g₂ := by
    filter_upwards [hEq] with k hk
    by_cases hkS : k ∈ S
    · have hn : (‖k‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr ((pow_pos hr 2).trans_le hkS).ne'
      have hInverse : Complex.I * (‖k‖ : ℂ)⁻¹ * (-Complex.I * ‖k‖) = 1 := by
        calc
          _ = -(Complex.I ^ 2) * ((‖k‖ : ℂ)⁻¹ * ‖k‖) := by ring
          _ = _ := by rw [Complex.I_sq, neg_neg, inv_mul_cancel₀ hn, mul_one]
      funext i
      have hvz : (Real.sqrt (c.hbar * ‖k‖) : ℂ) * v k i = -Complex.I * ‖k‖ * z k i := by
        simpa only [toEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul, vectorField] using
          congrFun hk i
      change S.indicator (w-z) k i = (g₁+g₂) k i
      simp only [g₁, g₂, a, b, m₁, m₂, toEnergy, vectorField, weightedAmp, indicator_of_mem hkS,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
        Complex.ofReal_mul, Complex.ofReal_inv]
      symm
      calc
        _ = Complex.I * (‖k‖ : ℂ)⁻¹ *
            ((-Complex.I * ‖k‖ * w k i) - (Real.sqrt (c.hbar * ‖k‖) : ℂ) * v k i) := by ring
        _ = _ := by rw [hvz, ← mul_sub, ← mul_assoc, hInverse, one_mul]
    · change S.indicator (w-z) k = (g₁+g₂) k
      simp [g₁, g₂, m₁, m₂, weightedAmp, hkS]
  refine ⟨hCut, ?_⟩
  rw [norm_congr hSplit]
  calc
    _ ≤ normAmp g₁ + normAmp g₂ := by
      rw [← ampLp_norm (amplitude_add hg₁ hg₂), ampLp_add hg₁ hg₂,
        ← ampLp_norm hg₁, ← ampLp_norm hg₂]
      exact norm_add_le _ _
    _ ≤ _ := add_le_add hg₁Norm hg₂Norm

end QG.Scalar.Fields
