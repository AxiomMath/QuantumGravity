import QG.Scalar.Fields.Newton.Spin.NewtonAnnularTotal
import QG.Scalar.Fields.Newton.Spin.NewtonCountWindow
import QG.Scalar.Fields.Newton.Spin.NewtonSpinSlice
import QG.Scalar.Fields.Newton.Spin.NewtonTensorLift
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialDividedLadders

/-! Coherent columns with the shifted count window and their tensor bound. -/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace TensorProduct

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering
open private factorial_ratio_desc normalized_desc_le from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialDividedLadders

set_option autoImplicit false

private theorem window_weighted_inner {ι X : Type*} [Fintype ι] [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] (c : ι → ℂ) (v : ι → X) :
    ⟪∑ i, c i • v i, ∑ j, c j • v j⟫_ℂ =
      ∑ i, ∑ j, (conj (c i) * c j) * ⟪v i, v j⟫_ℂ := by
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private def windowCountWeight (j : ℕ) (a r : ℝ) (k l s : ℕ) : ℝ :=
  trialAnnularEnergyWindow j a (((s + l : ℕ) : ℝ) / r ^ 2) ^ 2 *
    (((r ^ k)⁻¹) ^ 2 * (((s + k).factorial : ℝ) / s.factorial))

private theorem windowCountWeight_le (j : ℕ) (a : ℝ) {r : ℝ} (hr : 0 < r)
    {k l : ℕ} (hkl : k ≤ l) (s : ℕ) :
    windowCountWeight j a r k l s ≤ (Real.sqrt (1 + trialAnnularEnergyBudget j a) ^ k) ^ 2 := by
  let B := 1 + trialAnnularEnergyBudget j a
  let w := trialAnnularEnergyWindow j a (((s + l : ℕ) : ℝ) / r ^ 2)
  change w ^ 2 * (((r ^ k)⁻¹) ^ 2 * (((s + k).factorial : ℝ) / s.factorial)) ≤ _
  by_cases hw : w = 0
  · rw [hw, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
    positivity
  have hs : (((s + l : ℕ) : ℝ) / r ^ 2) ≤ B := by
    by_contra! h
    exact hw (trialAnnularEnergyWindow_zero j (by simpa only [B, add_comm] using h.le))
  have hB : 0 ≤ B := (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)).trans hs
  have hs' : (((s + k : ℕ) : ℝ)) ≤ B * r ^ 2 :=
    (by exact_mod_cast Nat.add_le_add_left hkl s : (((s + k : ℕ) : ℝ)) ≤ (s + l : ℕ)).trans
      ((div_le_iff₀ (sq_pos_of_pos hr)).mp hs)
  have hRatio : (((s + k).factorial : ℝ) / s.factorial) ≤ B ^ k * (r ^ 2) ^ k := by
    rw [factorial_ratio_desc]
    exact normalized_desc_le s k (by simpa only [Nat.cast_add] using hs')
  have hInverse : ((r ^ k)⁻¹) ^ 2 * (r ^ 2) ^ k = 1 := by
    rw [show (r ^ 2) ^ k = (r ^ k) ^ 2 by rw [← pow_mul, ← pow_mul, Nat.mul_comm],
      ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
  have hSwitch : w ^ 2 ≤ 1 := by
    rw [← sq_abs]
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg w)
      (trialAnnularEnergyWindow_bound j a _) 2
  calc
    _ ≤ w ^ 2 * (((r ^ k)⁻¹) ^ 2 * (B ^ k * (r ^ 2) ^ k)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRatio (sq_nonneg _)) (sq_nonneg _)
    _ = w ^ 2 * (B ^ k * (((r ^ k)⁻¹) ^ 2 * (r ^ 2) ^ k)) := by ring
    _ ≤ B ^ k := by
      rw [hInverse, mul_one]
      exact mul_le_of_le_one_left (pow_nonneg hB k) hSwitch
    _ = _ := by
      change B ^ k = (Real.sqrt B ^ k) ^ 2
      rw [← pow_mul, Nat.mul_comm k 2, pow_mul, Real.sq_sqrt hB]

/-- Removing active legs from a finite coherent combination costs the
annular count budget to the half power per leg. -/
theorem newton_window_combination {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    {V : Set Space3} (hV : MeasurableSet V) (j : ℕ) (a : ℝ) {r : ℝ} (hr : 0 < r)
    {k l : ℕ} (hkl : k ≤ l) {ι : Type*} [Fintype ι] (g : ι → Amp)
    (hg : ∀ i, Amplitude (g i)) (c : ι → ℂ) :
    ‖∑ i, c i • ((((r : ℂ) ^ k)⁻¹ • newtonSpinProduct k (newton_indicator_amp hV (hg i))) ⊗ₜ[ℂ]
      (newtonCountWindow F hV j a r l (F.expVec (g i))))‖ ≤
      Real.sqrt (1 + trialAnnularEnergyBudget j a) ^ k * ‖∑ i, c i • F.expVec (g i)‖ := by
  let W := newtonCountWindow F hV j a r l
  let v (i : ι) := F.expVec (g i)
  let x (i : ι) := ((r : ℂ) ^ k)⁻¹ • newtonSpinProduct k (newton_indicator_amp hV (hg i))
  let b (i : ι) := x i ⊗ₜ[ℂ] W (v i)
  let u := ∑ i, c i • v i
  let t := ∑ i, c i • b i
  let P (s : ℕ × ℕ) := trialAnnularProjection F hV s.1 s.2
  let Pk (s : ℕ × ℕ) := trialAnnularProjection F hV (s.1 + k) s.2
  let χ (s : ℕ × ℕ) := trialAnnularEnergyWindow j a (((s.1 + l : ℕ) : ℝ) / r ^ 2)
  let Q (s : ℕ × ℕ) := windowCountWeight j a r k l s.1
  let M := (Real.sqrt (1 + trialAnnularEnergyBudget j a) ^ k) ^ 2
  have hWindow (s : ℕ × ℕ) (w : H.E) : P s (W w) = (χ s : ℂ) • P s w := by
    dsimp only [P, W, newtonCountWindow]
    rw [trialAnnularProjection_window F hV _ r
      (fun y => trialAnnularEnergyWindow_bound j a (y + (l : ℝ) / r ^ 2))]
    simp only [χ, Nat.cast_add, add_div]
  have hCast : ((r : ℂ) ^ k)⁻¹ = (((r ^ k)⁻¹ : ℝ) : ℂ) := by
    simp only [Complex.ofReal_inv, Complex.ofReal_pow]
  have hX (i i' : ι) : ⟪x i, x i'⟫_ℂ =
      (((r ^ k)⁻¹ : ℝ) : ℂ) ^ 2 * pairAmp (V.indicator (g i)) (V.indicator (g i')) ^ k := by
    simp only [x, hCast, inner_smul_left, inner_smul_right, Complex.conj_ofReal, newtonSpinProduct_inner]
    ring
  have hEntry (i i' : ι) : HasSum (fun s => (Q s : ℂ) * ⟪Pk s (v i), Pk s (v i')⟫_ℂ)
      ⟪b i, b i'⟫_ℂ := by
    rw [show ⟪b i, b i'⟫_ℂ = ⟪x i, x i'⟫_ℂ * ⟪W (v i), W (v i')⟫_ℂ from
      TensorProduct.inner_tmul ℂ _ _ _ _]
    refine ((newton_annular_pair F hV (W (v i)) (W (v i'))).mul_left
      ⟪x i, x i'⟫_ℂ).congr_fun fun s => ?_
    change (Q s : ℂ) * ⟪Pk s (v i), Pk s (v i')⟫_ℂ =
      ⟪x i, x i'⟫_ℂ * ⟪P s (W (v i)), P s (W (v i'))⟫_ℂ
    rw [hX, hWindow, hWindow, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    calc
      _ = (χ s : ℂ) ^ 2 * (((r ^ k)⁻¹ : ℝ) : ℂ) ^ 2 *
          ((((s.1 + k).factorial : ℂ) / s.1.factorial) * ⟪Pk s (v i), Pk s (v i')⟫_ℂ) := by
        change ((windowCountWeight j a r k l s.1 : ℝ) : ℂ) * _ = _
        dsimp only [windowCountWeight, χ]
        push_cast
        ring
      _ = _ := by
        rw [show (((s.1 + k).factorial : ℂ) / s.1.factorial) * ⟪Pk s (v i), Pk s (v i')⟫_ℂ = _ from
          newton_falling_pair F hV s.1 s.2 k (hg i) (hg i')]
        ring
  have hInner : HasSum (fun s => (Q s : ℂ) * ⟪Pk s u, Pk s u⟫_ℂ) ⟪t, t⟫_ℂ := by
    have hSum := hasSum_sum (s := Finset.univ) fun i _ =>
      hasSum_sum (s := Finset.univ) fun i' _ => (hEntry i i').mul_left (conj (c i) * c i')
    change HasSum _ ⟪∑ i, c i • b i, ∑ i, c i • b i⟫_ℂ
    rw [window_weighted_inner c b]
    refine hSum.congr_fun fun s => ?_
    have hPu : Pk s u = ∑ i, c i • Pk s (v i) := by simp only [u, map_sum, map_smul]
    rw [hPu, window_weighted_inner c (fun i => Pk s (v i))]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  have hReal : HasSum (fun s => Q s * ‖Pk s u‖ ^ 2) (‖t‖ ^ 2) := by
    have hRe := Complex.hasSum_re hInner
    rw [show (⟪t, t⟫_ℂ).re = ‖t‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) t] at hRe
    simpa only [Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re] using hRe
  have hUpper : Summable (fun s => M * ‖Pk s u‖ ^ 2) :=
    (trialAnnularProjection_sq_summable F hV k u).mul_left M
  change ‖t‖ ≤ Real.sqrt (1 + trialAnnularEnergyBudget j a) ^ k * ‖u‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, ← hReal.tsum_eq]
  calc
    (∑' s, Q s * ‖Pk s u‖ ^ 2) ≤ ∑' s, M * ‖Pk s u‖ ^ 2 :=
      hReal.summable.tsum_le_tsum (fun s => mul_le_mul_of_nonneg_right
        (windowCountWeight_le j a hr hkl s.1) (sq_nonneg _)) hUpper
    _ = M * ∑' s, ‖Pk s u‖ ^ 2 := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left (trialAnnularProjection_sq_tsum_le F hV k u) (sq_nonneg _)

/-- The same count-window bound holds with arbitrary spectator vectors. -/
theorem newton_window_tensor {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    {V : Set Space3} (hV : MeasurableSet V) (j : ℕ) (a : ℝ) {r : ℝ} (hr : 0 < r)
    {k l : ℕ} (hkl : k ≤ l) {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (g : ι → Amp) (hg : ∀ i, Amplitude (g i)) (z : ι → E) :
    ‖∑ i, z i ⊗ₜ[ℂ] ((((r : ℂ) ^ k)⁻¹ • newtonSpinProduct k (newton_indicator_amp hV (hg i))) ⊗ₜ[ℂ]
      (newtonCountWindow F hV j a r l (F.expVec (g i))))‖ ≤
      Real.sqrt (1 + trialAnnularEnergyBudget j a) ^ k * ‖∑ i, z i ⊗ₜ[ℂ] F.expVec (g i)‖ :=
  newton_tensor_lift _ _ (by positivity) (newton_window_combination F hV j a hr hkl g hg) z

end QG.Scalar.Fields
