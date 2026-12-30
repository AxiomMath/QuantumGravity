import QG.Scalar.Laboratory.Newton.Flow.NewtonSaturationJets
import QG.Scalar.Laboratory.Newton.Flow.NewtonJetComposition
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelComposition

/-! Scalar saturation preserves the small-ball Newton kernel prices. -/

noncomputable section

open scoped ContDiff Polynomial

namespace QG.Scalar.Laboratory

open Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private abbrev E := ↥freeSpace

/-- The value, strong gradient and weak Hessian retain their respective
powers of the radius under saturation. At each fixed higher order the jet
prices are uniform in the polynomial, approximation interval and radius. -/
theorem newton_saturated_kernel {K : ℝ} (hK : 0 < K) :
    ∃ K' > (0 : ℝ), ∀ (k : ℕ) {D : ℝ}, 0 < D → ∃ D' > (0 : ℝ),
      ∀ {S t : ℝ}, 0 < S → S ≤ 1 → 0 < t → t ≤ 1 → K * t^7 ≤ S →
      ∀ (p : ℝ[X]), p.eval 0 = 0 →
      ∀ {j : ℕ}, k + 2 ≤ j →
      (∀ n ≤ j, ∀ y ∈ Set.Icc (-S) S,
        |iteratedDeriv n p.eval y - iteratedDeriv n id y| ≤ Real.exp (-8 * (j : ℝ)^4) * S) →
      ∀ {x : E} {f : E → ℝ},
        NewtonKernelJets 0 x f (K * t^7) (K * t^6) (K * t^5) →
        NewtonKernelJets k x f D D D →
        NewtonKernelJets 0 x (p.eval ∘ f) (K' * t^7) (K' * t^6) (K' * t^5) ∧
          NewtonKernelJets k x (p.eval ∘ f) D' D' D' := by
  let K' := 2 * K + 2 * K^2
  have hK' : 0 < K' := by dsimp only [K']; positivity
  have hKK : 2 * K ≤ K' := le_add_of_nonneg_right (by positivity)
  refine ⟨K', hK', ?_⟩
  intro k D hD
  let M := (k.factorial : ℝ) * 2 * (max 1 D)^k
  let B := (2 : ℝ)^k * M * D
  let C := (2 : ℝ)^k * (M * D + (2 : ℝ)^k * M * D * D)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let D' := 1 + M + B + C
  have hD' : 0 < D' := by dsimp only [D']; linarith only [hM, hB, hC]
  refine ⟨D', hD', ?_⟩
  intro S t _ hS ht ht₁ hKS p hp₀ j hj hp x f hf₀ hf
  have hy : f x ∈ Set.Icc (-S) S :=
    abs_le.mp ((Real.norm_eq_abs (f x)).symm.trans_le (hf₀.value.value.trans hKS))
  have outer {m l : ℕ} (hml : l + m ≤ j) :
      NewtonJets l (f x) (iteratedDeriv m p.eval) 2 :=
    newton_saturation_outer_jets hS hml hp hy
  have h0 : NewtonJets k x (p.eval ∘ f) M := by
    simpa only [M, iteratedDeriv_zero] using (outer (m := 0) (l := k) (by omega)).comp hf.value
  have h1 : NewtonJets k x (deriv p.eval ∘ f) M := by
    simpa only [M, iteratedDeriv_one] using (outer (m := 1) (l := k) (by omega)).comp hf.value
  have h2 : NewtonJets k x (deriv (deriv p.eval) ∘ f) M := by
    rw [← iteratedDeriv_one (f := p.eval), ← iteratedDeriv_succ]
    exact (outer (m := 2) (l := k) hj).comp hf.value
  have hSmooth : ContDiff ℝ ∞ p.eval := by
    simpa only [iteratedDeriv_zero] using (outer (m := 0) (l := k) (by omega)).smooth
  refine ⟨?_, (hf.comp hSmooth h0 h1 h2).mono ?_ ?_ ?_⟩
  · have h0small : NewtonJets 0 x (p.eval ∘ f) (2 * (K * t^7)) := by
      refine ⟨h0.smooth, fun i hi => ?_⟩
      rw [Nat.eq_zero_of_le_zero hi, norm_iteratedFDeriv_zero, Function.comp_apply]
      exact (newton_saturation_value_bound hS (by omega) hp₀ hp hy).trans
        (mul_le_mul_of_nonneg_left hf₀.value.value (by norm_num))
    have h1small : NewtonJets 0 x (deriv p.eval ∘ f) 2 := by
      simpa only [iteratedDeriv_one, Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, mul_one]
        using (outer (m := 1) (l := 0) (by omega)).comp hf₀.value
    have h2small : NewtonJets 0 x (deriv (deriv p.eval) ∘ f) 2 := by
      rw [← iteratedDeriv_one (f := p.eval), ← iteratedDeriv_succ]
      simpa only [Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, mul_one]
        using (outer (m := 2) (l := 0) (by omega)).comp hf₀.value
    have hsmall := hf₀.comp hSmooth h0small h1small h2small
    simp only [pow_zero, one_mul] at hsmall
    refine hsmall.mono ?_ ?_ ?_
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hKK (pow_nonneg ht.le _)
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hKK (pow_nonneg ht.le _)
    · have hpow : t^12 ≤ t^5 := pow_le_pow_of_le_one ht.le ht₁ (by decide)
      calc
        _ = (2 * K) * t^5 + (2 * K^2) * t^12 := by ring
        _ ≤ (2 * K) * t^5 + (2 * K^2) * t^5 := by
          exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hpow (by positivity))
        _ = _ := by unfold K'; ring
  · dsimp only [D']
    linarith only [hB, hC]
  · change B ≤ D'
    dsimp only [D']
    linarith only [hM, hC]
  · change C ≤ D'
    dsimp only [D']
    linarith only [hM, hB]

end QG.Scalar.Laboratory
