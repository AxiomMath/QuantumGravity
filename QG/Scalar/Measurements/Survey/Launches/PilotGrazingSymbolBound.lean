import QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredEnvelope

/-! Uniform bounds for a tempered symbol between the two radian Fourier transforms. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open scoped ContDiff NNReal SchwartzMap
open private complexFourierCLM from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredEnvelope

set_option autoImplicit false
set_option maxHeartbeats 850000

private abbrev ComplexTest := 𝓢(Space3, ℂ)
private abbrev testSeminorm := schwartzSeminormFamily ℝ Space3 ℂ

private theorem grazingSymbol_sup_le (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q)
    (I : Finset (ℕ × ℕ)) {δ : ℝ} (hδ : 0 ≤ δ) (f : ComplexTest)
    (hf : ∀ q, testSeminorm q f ≤ S q * δ) :
    (I.sup testSeminorm) f ≤ (∑ q ∈ I, S q) * δ := by
  apply Seminorm.finset_sup_apply_le (mul_nonneg (Finset.sum_nonneg fun q _ => hS q) hδ)
  intro q hq
  exact (hf q).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => hS i) hq) hδ)

private theorem grazingSymbol_fourier_seminorms (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q) :
    ∃ B : ℕ × ℕ → ℝ, (∀ q, 0 ≤ B q) ∧
      ∀ {δ : ℝ}, 0 ≤ δ → ∀ f : ComplexTest,
        (∀ q, testSeminorm q f ≤ S q * δ) →
        ∀ q, testSeminorm q (faceFlatComplexFourier f) ≤ B q * δ := by
  have hEach (q : ℕ × ℕ) : ∃ I : Finset (ℕ × ℕ), ∃ D : ℝ≥0,
      ∀ f : ComplexTest, testSeminorm q (faceFlatComplexFourier f) ≤ (D : ℝ) * (I.sup testSeminorm) f := by
    let p := (testSeminorm q).comp complexFourierCLM.toLinearMap
    have hp : Continuous p :=
      ((schwartz_withSeminorms ℝ Space3 ℂ).continuous_seminorm q).comp complexFourierCLM.continuous
    obtain ⟨I,D,_,hD⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ Space3 ℂ) p hp
    exact ⟨I,D,hD⟩
  choose I D hD using hEach
  let B (q : ℕ × ℕ) := (D q : ℝ) * ∑ i ∈ I q, S i
  refine ⟨B, fun q => mul_nonneg (D q).coe_nonneg (Finset.sum_nonneg fun i _ => hS i), ?_⟩
  intro δ hδ f hf q
  exact (hD q f).trans ((mul_le_mul_of_nonneg_left
    (grazingSymbol_sup_le S hS (I q) hδ f hf) (D q).coe_nonneg).trans_eq (mul_assoc _ _ _).symm)

private def grazingSymbol_weightedConstant (S : ℕ × ℕ → ℝ) (k n : ℕ) : ℝ :=
  2^k * ∑ q ∈ Finset.Iic (k,n), S q

private theorem grazingSymbol_weightedConstant_nonneg (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q)
    (k n : ℕ) : 0 ≤ grazingSymbol_weightedConstant S k n := by
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => hS q)

private theorem grazingSymbol_weighted_deriv (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q)
    {δ : ℝ} (hδ : 0 ≤ δ) (f : ComplexTest) (hf : ∀ q, testSeminorm q f ≤ S q * δ)
    (k n : ℕ) (z : Space3) :
    (1 + ‖z‖)^k * ‖iteratedFDeriv ℝ n f z‖ ≤ grazingSymbol_weightedConstant S k n * δ := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (k,n)) (k := k) (n := n) le_rfl le_rfl f z
  exact h.trans ((mul_le_mul_of_nonneg_left
    (grazingSymbol_sup_le S hS (Finset.Iic (k,n)) hδ f hf) (by positivity)).trans_eq
      (mul_assoc _ _ _).symm)

private def grazingSymbol_multiplierConstant (S : ℕ × ℕ → ℝ) (m : ℕ → ℕ) (T : ℕ → ℝ)
    (q : ℕ × ℕ) : ℝ :=
  ∑ i ∈ Finset.range (q.2 + 1), (q.2.choose i : ℝ) * T i *
    grazingSymbol_weightedConstant S (q.1 + m i) (q.2 - i)

private theorem grazingSymbol_multiplierConstant_nonneg (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q)
    (m : ℕ → ℕ) (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n) (q : ℕ × ℕ) :
    0 ≤ grazingSymbol_multiplierConstant S m T q :=
  Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hT i))
    (grazingSymbol_weightedConstant_nonneg S hS _ _)

private theorem grazingSymbol_multiplier_seminorm (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q)
    (m : ℕ → ℕ) (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n)
    (f : ComplexTest) (hf : ∀ q, testSeminorm q f ≤ S q)
    {δ : ℝ} (hδ : 0 ≤ δ) (R : Space3 → ℂ) (hR : Function.HasTemperateGrowth R)
    (hDeriv : ∀ n z, ‖iteratedFDeriv ℝ n R z‖ ≤ δ * T n * (1 + ‖z‖)^(m n))
    (k n : ℕ) :
    testSeminorm (k,n) (SchwartzMap.smulLeftCLM ℂ R f) ≤
      grazingSymbol_multiplierConstant S m T (k,n) * δ := by
  apply SchwartzMap.seminorm_le_bound ℝ k n _
    (mul_nonneg (grazingSymbol_multiplierConstant_nonneg S hS m T hT (k,n)) hδ)
  intro z
  rw [SchwartzMap.smulLeftCLM_apply hR]
  refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_smul_le hR.1 (f.smooth ⊤) z
    (by simp : (n : ℕ∞ω) ≤ ∞)) (by positivity)).trans ?_
  rw [Finset.mul_sum, grazingSymbol_multiplierConstant, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hDecay : (1 + ‖z‖)^(k + m i) * ‖iteratedFDeriv ℝ (n-i) f z‖ ≤
      grazingSymbol_weightedConstant S (k + m i) (n-i) := by
    simpa only [mul_one] using grazingSymbol_weighted_deriv S hS (δ := 1) zero_le_one f
      (fun q => by simpa only [mul_one] using hf q) (k + m i) (n-i) z
  have hWeight : ‖z‖^k ≤ (1 + ‖z‖)^k :=
    pow_le_pow_left₀ (norm_nonneg z) (le_add_of_nonneg_left zero_le_one) k
  calc
    _ ≤ (1 + ‖z‖)^k * ((n.choose i : ℝ) *
        (δ * T i * (1 + ‖z‖)^(m i)) * ‖iteratedFDeriv ℝ (n-i) f z‖) := by
      have hTi := hT i
      gcongr
      exact hDeriv i z
    _ = (n.choose i : ℝ) * T i * ((1 + ‖z‖)^(k + m i) * ‖iteratedFDeriv ℝ (n-i) f z‖) * δ := by
      rw [pow_add]
      ring
    _ ≤ _ := by
      have hTi := hT i
      gcongr

/-- Every finite order of output decay is controlled by finitely many input
seminorms and symbol derivative bounds, linearly in the residual size. -/
theorem pilotGrazingSymbol_bound (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q)
    (m : ℕ → ℕ) (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n) (j : ℕ) :
    ∃ K ≥ (0:ℝ), ∀ (g : 𝓢(Space3, ℂ)),
    (∀ q, schwartzSeminormFamily ℝ Space3 ℂ q g ≤ S q) →
    ∀ {δ : ℝ}, 0 ≤ δ → ∀ (R : Space3 → ℂ), Function.HasTemperateGrowth R →
    (∀ n z, ‖iteratedFDeriv ℝ n R z‖ ≤ δ * T n * (1 + ‖z‖)^(m n)) →
    ∀ X : Space3, (1 + ‖X‖)^j * ‖faceFlatComplexFourier
      (SchwartzMap.smulLeftCLM ℂ R (faceFlatComplexFourier g)) (-X)‖ ≤ K * δ := by
  obtain ⟨B,hB,hFourier⟩ := grazingSymbol_fourier_seminorms S hS
  let M := grazingSymbol_multiplierConstant B m T
  have hM := grazingSymbol_multiplierConstant_nonneg B hB m T hT
  obtain ⟨D,hD,hFourier'⟩ := grazingSymbol_fourier_seminorms M hM
  refine ⟨grazingSymbol_weightedConstant D j 0,
    grazingSymbol_weightedConstant_nonneg D hD j 0, ?_⟩
  intro g hg δ hδ R hR hSymbol X
  have hInner (q : ℕ × ℕ) : testSeminorm q (faceFlatComplexFourier g) ≤ B q := by
    simpa only [mul_one] using hFourier (δ := 1) zero_le_one g
      (fun i => by simpa only [mul_one] using hg i) q
  let f := SchwartzMap.smulLeftCLM ℂ R (faceFlatComplexFourier g)
  have hMultiply (q : ℕ × ℕ) : testSeminorm q f ≤ M q * δ :=
    grazingSymbol_multiplier_seminorm B hB m T hT _ hInner hδ R hR hSymbol q.1 q.2
  have h := grazingSymbol_weighted_deriv D hD hδ (faceFlatComplexFourier f)
    (hFourier' hδ f hMultiply) j 0 (-X)
  simpa only [norm_iteratedFDeriv_zero,norm_neg] using h

end QG.Scalar.Measurements.Stations
