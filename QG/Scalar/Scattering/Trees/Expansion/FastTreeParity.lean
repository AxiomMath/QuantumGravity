import QG.Scalar.Scattering.DatedPackets.FastShearScale

/-! Scalar parity and positive-scale homogeneity of the uncut white shear. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields
open private trialRawEinsteinCubic from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear
open private fastShear_coefficient_diagonal fastShear_diagonal_extract
  fastShear_coefficient_scale fastShear_legScale from QG.Scalar.Scattering.DatedPackets.FastShearScale

private theorem cubicKernel_signAmp (c : Constants) (f : Amp) (k : Shell 3) :
    cubicKernel c (signAmp f) k = cubicKernel c f k := by
  have hTensor (q : Space3) : waveTensor (signAmp f) q = waveTensor f q := by
    funext x
    ext i j
    simp [waveTensor, signAmp, tt, sc]
  simp [cubicKernel, hTensor, signAmp, tt, sc]

/-- Every nonzero shear coefficient has an even number of scalar legs. -/
theorem fastShear_uncut_even (c : Constants) (k : Shell 3) (hk : ∀ i, k i ≠ 0)
    (s : Spins 3) (h : fastShear_uncut c k s ≠ 0) :
    ((if s 0 = sc then 1 else 0 : ℕ) + (if s 1 = sc then 1 else 0) +
      (if s 2 = sc then 1 else 0)) % 2 = 0 := by
  let sign (b : Component) : ℂ := if b = sc then -1 else 1
  let weight (b : Spins 3) := ∏ i, sign (b i)
  let D (b : Spins 3) := (weight b - 1) * trialEinsteinCubicCoefficient c k b
  have hD : D s = 0 := by
    apply fastShear_diagonal_extract k s D
    · intro σ hσ
      have hw : weight (s ∘ σ) = weight s :=
        Equiv.prod_comp σ (fun i => sign (s i))
      have hc : trialEinsteinCubicCoefficient c k (s ∘ σ) =
          trialEinsteinCubicCoefficient c k s := by
        simpa only [trialEinsteinCubicCoefficient, hσ] using
          WhiteSymbol.average_invariant (trialRawEinsteinCubic c) k s σ
      simp only [D, hw, hc]
    · intro f
      have hSign (q : Space3) (b : Component) : signAmp f q b = sign b * f q b := by
        by_cases hb : b = sc <;> simp [signAmp, sign, hb]
      have hDiag := fastShear_coefficient_diagonal c k hk (signAmp f)
      simp only [cubicKernel_signAmp, hSign, Finset.prod_mul_distrib] at hDiag
      have hEq := hDiag.trans (fastShear_coefficient_diagonal c k hk f).symm
      simp only [D, sub_mul, one_mul, Finset.sum_sub_distrib]
      apply sub_eq_zero.mpr
      refine Eq.trans ?_ hEq
      apply Finset.sum_congr rfl
      intro b _
      dsimp only [weight]
      ring
  have hc : trialEinsteinCubicCoefficient c k s ≠ 0 := fun hz =>
    h (by simp [fastShear_uncut, hz])
  have hw : weight s = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hD).resolve_right hc)
  by_cases h₀ : s 0 = sc <;> by_cases h₁ : s 1 = sc <;> by_cases h₂ : s 2 = sc <;>
    norm_num [weight, sign, Fin.prod_univ_three, h₀, h₁, h₂] at hw <;> norm_num [h₀, h₁, h₂]

/-- The uncut white shear kernel is homogeneous of degree minus one half. -/
theorem fastShear_uncut_scale (c : Constants) {a : ℝ} (ha : 0 < a) (k : Shell 3)
    (hk : ∀ i, k i ≠ 0) (s : Spins 3) :
    (Real.sqrt a : ℂ) * fastShear_uncut c (a • k) s = fastShear_uncut c k s := by
  unfold fastShear_uncut
  rw [← mul_assoc, fastShear_legScale c ha, mul_assoc, fastShear_coefficient_scale c ha k hk]

end QG.Scalar.Scattering
