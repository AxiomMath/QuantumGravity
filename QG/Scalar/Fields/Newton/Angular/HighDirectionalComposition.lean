import QG.Scalar.Fields.Newton.Angular.HighDirectionalJets
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelComposition
import QG.Scalar.Laboratory.Newton.Flow.NewtonSaturationJets

/-! Scalar composition on directional strong jets and their two weak slots. -/

noncomputable section

open Set
open scoped ContDiff Polynomial

namespace QG.Scalar.Fields

open QG.Scalar.Laboratory
open Geometry.Dirichlet (freeSpace)
open private composition_first composition_second from QG.Scalar.Laboratory.Newton.Flow.NewtonKernelComposition

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Apply the scalar chain rule before measuring strong derivatives on the
given parameter space. The scalar factors are measured on that space. -/
theorem HighDirectionalJets.comp {k : ℕ} {u : P} {T : P →L[ℝ] ↥freeSpace} {d B D₀ D₁ D₂ : ℝ}
    {f : ↥freeSpace → ℝ} (h : HighDirectionalJets k u T d f B) {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (h₀ : NewtonJets k u (p ∘ f ∘ T) D₀)
    (h₁ : NewtonJets k u (deriv p ∘ f ∘ T) D₁)
    (h₂ : NewtonJets k u (deriv (deriv p) ∘ f ∘ T) D₂) :
    HighDirectionalJets k u T d (p ∘ f)
      (max D₀ ((2 : ℝ)^k * D₁ * B + (2 : ℝ)^k * D₂ * ((2 : ℝ)^k * B * B))) := by
  have hpd := hp.differentiable (by simp)
  have hfd := h.smooth.differentiable (by simp)
  refine ⟨hp.comp h.smooth, h₀.mono (le_max_left _ _), ?_, ?_⟩
  · intro v hv
    change NewtonJets k u ((fun z => fderiv ℝ (p ∘ f) z v) ∘ T) _
    rw [composition_first hpd hfd v]
    have hExtra : 0 ≤ (2 : ℝ)^k * D₂ * ((2 : ℝ)^k * B * B) := by
      have hB := h.value.nonneg
      have hD₂ := h₂.nonneg
      positivity
    exact (h₁.mul (h.first v hv)).mono
      ((le_add_of_nonneg_right hExtra).trans (le_max_right _ _))
  · intro v w hv hw
    change NewtonJets k u ((fun z => fderiv ℝ (fderiv ℝ (p ∘ f)) z v w) ∘ T) _
    rw [composition_second hp h.smooth v w]
    exact ((h₁.mul (h.second v w hv hw)).add
      (h₂.mul ((h.first v hv).mul (h.first w hw)))).mono (le_max_right _ _)

private theorem small_composition_value {k : ℕ} {u : P} {g : P → ℝ} {p : ℝ → ℝ} {B M : ℝ}
    (hg : NewtonJets k u g B) (hp : ContDiff ℝ ∞ p)
    (hDeriv : NewtonJets k u (deriv p ∘ g) M) (hValue : ‖p (g u)‖ ≤ M * B) :
    NewtonJets k u (p ∘ g) ((2 : ℝ)^k * M * B) := by
  have hMB : 0 ≤ M * B := mul_nonneg hDeriv.nonneg hg.nonneg
  have hF : fderiv ℝ (p ∘ g) = fun z => deriv p (g z) • fderiv ℝ g z := by
    funext z
    exact (((hp.differentiable (by simp)) (g z)).hasDerivAt.comp_hasFDerivAt z
      ((hg.smooth.differentiable (by simp)) z).hasFDerivAt).fderiv
  refine ⟨hp.comp hg.smooth, fun i hi => ?_⟩
  cases i with
  | zero =>
      rw [norm_iteratedFDeriv_zero, Function.comp_apply]
      exact hValue.trans (by
        rw [mul_assoc]
        exact le_mul_of_one_le_left hMB (one_le_pow₀ (by norm_num)))
  | succ i =>
      have hOuter : NewtonJets i u (deriv p ∘ g) M :=
        ⟨hDeriv.smooth, fun j hj => hDeriv.bound j (by omega)⟩
      have hInner : NewtonJets i u (fderiv ℝ g) B := by
        refine ⟨hg.smooth.fderiv_right (by simp), fun j hj => ?_⟩
        rw [norm_iteratedFDeriv_fderiv]
        exact hg.bound (j + 1) (by omega)
      rw [← norm_iteratedFDeriv_fderiv, hF]
      exact ((hOuter.smul hInner).bound i le_rfl).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
            hDeriv.nonneg) hg.nonneg)

/-- Saturation of a scalar preserves a small common price for all three
directional jet bounds. The constant depends only on the jet order. -/
theorem high_directional_saturation (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ {S : ℝ}, 0 < S → S ≤ 1 →
      ∀ (p : ℝ[X]), p.eval 0 = 0 → ∀ {j : ℕ}, k + 2 ≤ j →
      (∀ n ≤ j, ∀ y ∈ Icc (-S) S,
        |iteratedDeriv n p.eval y - iteratedDeriv n id y| ≤ Real.exp (-8 * (j : ℝ)^4) * S) →
      ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
        {u : P} {T : P →L[ℝ] ↥freeSpace} {d B : ℝ} {f : ↥freeSpace → ℝ},
        HighDirectionalJets k u T d f B → B ≤ 1 → |f (T u)| ≤ S →
        HighDirectionalJets k u T d (p.eval ∘ f) (C * B) := by
  let M := (k.factorial : ℝ) * 2
  let Q := (2 : ℝ)^k * M
  have hM : 2 ≤ M := by
    have hFac : (1 : ℝ) ≤ k.factorial := by exact_mod_cast (Nat.factorial_pos k)
    simpa only [M, one_mul] using mul_le_mul_of_nonneg_right hFac (by norm_num : 0 ≤ (2 : ℝ))
  have hM₀ : 0 ≤ M := zero_le_two.trans hM
  have hQ : 0 < Q := by dsimp [Q]; positivity
  refine ⟨Q + (2 : ℝ)^k * Q, by positivity, ?_⟩
  intro S _ hS p hp₀ j hj hp X _ _ u T d B f h hB hy
  have hB₀ := h.value.nonneg
  have hInside := abs_le.mp hy
  have outer {m : ℕ} (hm : k + m ≤ j) :
      NewtonJets k (f (T u)) (iteratedDeriv m p.eval) 2 :=
    newton_saturation_outer_jets hS hm hp hInside
  have hSmooth : ContDiff ℝ ∞ p.eval := by
    simpa only [iteratedDeriv_zero] using (outer (m := 0) (by omega)).smooth
  have h₁ : NewtonJets k u (deriv p.eval ∘ f ∘ T) M := by
    simpa only [M, iteratedDeriv_one, max_eq_left hB, one_pow, mul_one] using
      NewtonJets.comp (x := u) (f := f ∘ T) (outer (m := 1) (by omega)) h.value
  have h₂ : NewtonJets k u (deriv (deriv p.eval) ∘ f ∘ T) M := by
    rw [← iteratedDeriv_one (f := p.eval), ← iteratedDeriv_succ]
    simpa only [M, max_eq_left hB, one_pow, mul_one] using
      NewtonJets.comp (x := u) (f := f ∘ T) (outer (m := 2) hj) h.value
  have hValue : ‖p.eval (f (T u))‖ ≤ M * B :=
    (newton_saturation_value_bound hS (by omega) hp₀ hp hInside).trans
      ((mul_le_mul_of_nonneg_left h.value.value (by norm_num)).trans
        (mul_le_mul_of_nonneg_right hM hB₀))
  have h₀ : NewtonJets k u (p.eval ∘ f ∘ T) (Q * B) :=
    small_composition_value h.value hSmooth h₁ hValue
  apply (h.comp hSmooth h₀ h₁ h₂).mono
  apply max_le
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hB₀
  · have hBB : B * B ≤ B := mul_le_of_le_one_right hB₀ hB
    calc
      _ = Q * B + ((2 : ℝ)^k * Q) * (B * B) := by dsimp [Q]; ring
      _ ≤ Q * B + ((2 : ℝ)^k * Q) * B :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hBB (mul_nonneg (by positivity : 0 ≤ (2 : ℝ)^k) hQ.le))
      _ = _ := by ring

end QG.Scalar.Fields
