import QG.Scalar.Dynamics.Radiation.Profiles.BroadProfileHessian
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadTangentBound

/-! Bounds on the differentiated product of the two fixed-scale profiles. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private normAmp_nonneg from QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadTangentBound

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem broad_factor_price {χ : ℝ → ℝ} {p : Amp} {A : ValidAmp → Amp}
    {x X D M K U : ℝ} (hp : Amplitude p) (hA : BroadTangentBound A U)
    (hX : 0 ≤ X) (hD : 0 ≤ D) (hM : 0 ≤ M) (hU : 0 ≤ U)
    (hp' : D * normAmp p ≤ M * X) (hU' : D ^ 2 * U ≤ M ^ 2 * X)
    (hc' : |deriv χ x| * X ≤ K) (hc'' : |iteratedDeriv 2 χ x| * X ^ 2 ≤ K) :
    ∃ P ≥ (0 : ℝ), BroadTangentBound (broadFactorHessian χ x p A) P ∧
      D ^ 2 * P ≤ 3 * K * M ^ 2 := by
  let P := |deriv χ x| * U + |iteratedDeriv 2 χ x / 2| * (4 * normAmp p * normAmp p)
  have hp₀ := normAmp_nonneg p
  refine ⟨P, by dsimp only [P]; positivity,
    (hA.smul (deriv χ x)).add ((BroadTangentBound.product hp hp).smul _), ?_⟩
  have hLinear : D ^ 2 * (|deriv χ x| * U) ≤ K * M ^ 2 := by
    calc
      _ = |deriv χ x| * (D ^ 2 * U) := by ring
      _ ≤ |deriv χ x| * (M ^ 2 * X) := mul_le_mul_of_nonneg_left hU' (abs_nonneg _)
      _ = (|deriv χ x| * X) * M ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc' (sq_nonneg _)
  have hSquare : (D * normAmp p) ^ 2 ≤ (M * X) ^ 2 :=
    (sq_le_sq₀ (mul_nonneg hD hp₀) (mul_nonneg hM hX)).2 hp'
  have hQuadratic : D ^ 2 * (|iteratedDeriv 2 χ x / 2| * (4 * normAmp p * normAmp p)) ≤
      2 * K * M ^ 2 := by
    calc
      _ = (2 * |iteratedDeriv 2 χ x|) * (D * normAmp p) ^ 2 := by
        rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      _ ≤ (2 * |iteratedDeriv 2 χ x|) * (M * X) ^ 2 :=
        mul_le_mul_of_nonneg_left hSquare (by positivity)
      _ = 2 * (|iteratedDeriv 2 χ x| * X ^ 2) * M ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc'' (by norm_num))
        (sq_nonneg _)
  dsimp only [P]
  rw [mul_add]
  linarith only [hLinear, hQuadratic]

/-- The bounds on the charge directions cancel the scaled derivatives of the
first profile before the two profile factors are combined. -/
theorem broad_profile_price {χ ψ : ℝ → ℝ} {p q : Amp} {A B : ValidAmp → Amp}
    {x z D M K J U V : ℝ} (hp : Amplitude p) (hq : Amplitude q)
    (hA : BroadTangentBound A U) (hB : BroadTangentBound B V)
    (hx : 0 ≤ x) (hD : 0 ≤ D) (hM : 0 ≤ M) (hK : 1 ≤ K) (hJ : 1 ≤ J)
    (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hp' : D * normAmp p ≤ M * x) (hq' : D * normAmp q ≤ M)
    (hU' : D ^ 2 * U ≤ M ^ 2 * x) (hV' : D ^ 2 * V ≤ M ^ 2)
    (hc : |χ x| ≤ 1) (hd : |ψ z| ≤ 1)
    (hc' : |deriv χ x| * x ≤ K) (hc'' : |iteratedDeriv 2 χ x| * x ^ 2 ≤ K)
    (hd' : |deriv ψ z| ≤ K * J) (hd'' : |iteratedDeriv 2 ψ z| ≤ K * J ^ 2) :
    let r := broadProfileDirection χ ψ x z p q
    Amplitude r ∧ D * normAmp r ≤ 2 * K * J * M ∧
      ∃ P ≥ (0 : ℝ), BroadTangentBound (broadProfileHessian χ ψ x z p q A B) P ∧
        D ^ 2 * P ≤ 10 * (K * J * M) ^ 2 := by
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hJ₀ : 0 ≤ J := zero_le_one.trans hJ
  have hp₀ := normAmp_nonneg p
  have hq₀ := normAmp_nonneg q
  have hpLinear : |deriv χ x| * (D * normAmp p) ≤ K * M := by
    calc
      _ ≤ |deriv χ x| * (M * x) := mul_le_mul_of_nonneg_left hp' (abs_nonneg _)
      _ = (|deriv χ x| * x) * M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc' hM
  have hqLinear : |deriv ψ z| * (D * normAmp q) ≤ K * J * M :=
    mul_le_mul hd' hq' (mul_nonneg hD hq₀) (mul_nonneg hK₀ hJ₀)
  have hFirstQ := line_valid hq (χ x * deriv ψ z)
  have hFirstP := line_valid hp (deriv χ x * ψ z)
  dsimp only
  refine ⟨amplitude_add hFirstQ hFirstP, ?_, ?_⟩
  · have hQ : |χ x| * (|deriv ψ z| * (D * normAmp q)) ≤ K * J * M := by
      simpa only [one_mul] using mul_le_mul hc hqLinear (by positivity) (by norm_num)
    have hP : |ψ z| * (|deriv χ x| * (D * normAmp p)) ≤ K * M := by
      simpa only [one_mul] using mul_le_mul hd hpLinear (by positivity) (by norm_num)
    have hPriceP : K * M ≤ K * J * M :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK₀ hJ) hM
    calc
      _ ≤ D * (normAmp ((χ x * deriv ψ z) • q) + normAmp ((deriv χ x * ψ z) • p)) :=
        mul_le_mul_of_nonneg_left (normAmp_add_bound hFirstQ hFirstP) hD
      _ = |χ x| * (|deriv ψ z| * (D * normAmp q)) +
          |ψ z| * (|deriv χ x| * (D * normAmp p)) := by
        rw [normAmp_real_smul _ hq, normAmp_real_smul _ hp, abs_mul, abs_mul]
        ring
      _ ≤ _ := by linarith only [hQ, hP, hPriceP]
  · have hJ₂ : J ≤ J ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_right hJ₀ hJ
    have hK₂ : K ≤ K ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_right hK₀ hK
    have hJ₁ : 1 ≤ J ^ 2 := hJ.trans hJ₂
    have hdWide : |deriv ψ z| ≤ K * J ^ 2 :=
      hd'.trans (mul_le_mul_of_nonneg_left hJ₂ hK₀)
    obtain ⟨Pχ, hPχ, hFactorχ, hPriceχ⟩ := broad_factor_price hp hA hx hD hM hU
      hp' hU' hc' hc''
    obtain ⟨Pψ, hPψ, hFactorψ, hPriceψ⟩ := broad_factor_price hq hB zero_le_one hD hM hV
      (by simpa only [mul_one] using hq') (by simpa only [mul_one] using hV')
      (by simpa only [mul_one] using hdWide) (by simpa only [one_pow, mul_one] using hd'')
    let P := |χ x| * Pψ + |deriv χ x * deriv ψ z| * (4 * normAmp p * normAmp q) + |ψ z| * Pχ
    refine ⟨P, by dsimp only [P]; positivity, ?_, ?_⟩
    · exact ((hFactorψ.smul (χ x)).add
        ((BroadTangentBound.product hp hq).smul (deriv χ x * deriv ψ z))).add
        (hFactorχ.smul (ψ z))
    · have hRight : D ^ 2 * (|χ x| * Pψ) ≤ 3 * (K * J ^ 2) * M ^ 2 := by
        rw [mul_left_comm]
        simpa only [one_mul] using mul_le_mul hc hPriceψ (by positivity) (by norm_num)
      have hLeft : D ^ 2 * (|ψ z| * Pχ) ≤ 3 * K * M ^ 2 := by
        rw [mul_left_comm]
        simpa only [one_mul] using mul_le_mul hd hPriceχ (by positivity) (by norm_num)
      have hMixed : D ^ 2 * (|deriv χ x * deriv ψ z| * (4 * normAmp p * normAmp q)) ≤
          4 * K ^ 2 * J * M ^ 2 := by
        calc
          _ = 4 * ((|deriv χ x| * (D * normAmp p)) * (|deriv ψ z| * (D * normAmp q))) := by
            rw [abs_mul]
            ring
          _ ≤ 4 * ((K * M) * (K * J * M)) := mul_le_mul_of_nonneg_left
            (mul_le_mul hpLinear hqLinear (by positivity) (mul_nonneg hK₀ hM)) (by norm_num)
          _ = _ := by ring
      have hBase : K * M ^ 2 ≤ (K * J * M) ^ 2 := by
        rw [mul_pow, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (hK₂.trans (le_mul_of_one_le_right (sq_nonneg _) hJ₁)) (sq_nonneg _)
      have hRightPrice : (K * J ^ 2) * M ^ 2 ≤ (K * J * M) ^ 2 := by
        rw [mul_pow, mul_pow]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK₂ (sq_nonneg _)) (sq_nonneg _)
      have hMixedPrice : (K ^ 2 * J) * M ^ 2 ≤ (K * J * M) ^ 2 := by
        rw [mul_pow, mul_pow]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ₂ (sq_nonneg _)) (sq_nonneg _)
      dsimp only [P]
      rw [mul_add, mul_add]
      nlinarith only [hRight, hLeft, hMixed, hBase, hRightPrice, hMixedPrice]

end QG.Scalar.Dynamics.Radiation
