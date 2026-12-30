import QG.Scalar.Laboratory.Newton.Flow.NewtonHessianIncrements
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelJets
import QG.Scalar.Laboratory.Newton.Densities.NewtonUniformJets

/-! Uniform strong and weak estimates from the three lower-edge prices.
All constants precede the choice of the window, the bias and the degree. -/

noncomputable section

namespace QG.Scalar.Laboratory

open Scattering Geometry.Dirichlet
open private weakNorm weakHilbert weakNorm_nonneg weakPair_abs
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 900000

private abbrev E := ↥freeSpace

/-- Only a scalar, a strong gradient and a weak Hessian are needed
on the larger ball. -/
def NewtonKernelPrice (x : E) (f : E → ℝ) (A B C : ℝ) : Prop :=
  |f x| ≤ A ∧ (∃ g, HasFDerivAt f (trialWeakPhasePair g) x ∧ ‖g‖ ≤ B) ∧
    ∀ v w, |fderiv ℝ (fderiv ℝ f) x v w| ≤ C * weakNorm v * weakNorm w

private def testCost : ℝ := 1 + 2 * ‖weakHilbert‖

private theorem testCost_one : 1 ≤ testCost :=
  le_add_of_nonneg_right (by positivity)

private theorem price_first {x : E} {f : E → ℝ} {A B C : ℝ}
    (h : NewtonKernelPrice x f A B C) (v : E) :
    ‖fderiv ℝ f x v‖ ≤ testCost * B * weakNorm v := by
  obtain ⟨g,hg,hB⟩ := h.2.1
  have hB₀ := (norm_nonneg g).trans hB
  have hw := weakNorm_nonneg v
  rw [hg.fderiv, Real.norm_eq_abs]
  refine (weakPair_abs g v).trans ?_
  have hu : weakNorm g ≤ ‖weakHilbert‖ * B := (weakHilbert.le_opNorm g).trans
    (mul_le_mul_of_nonneg_left hB (norm_nonneg _))
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hw
  unfold testCost
  linarith only [hu,hB₀]

private theorem price_gradient {x : E} {f : E → ℝ} {A B C : ℝ}
    (h : NewtonKernelPrice x f A B C) :
    HasFDerivAt f (trialWeakPhasePair (newtonGradient f x)) x ∧ ‖newtonGradient f x‖ ≤ B := by
  obtain ⟨g,hg,hB⟩ := h.2.1
  rw [newton_gradient_eq hg]
  exact ⟨hg,hB⟩

/-- The initial degree six covers both the biased Taylor integral and
the two removal Grams. The Hessian estimate retains both weak slots
after an arbitrary fixed number of strong differentiations. -/
theorem newton_kernel_estimate {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ∃ M > (0:ℝ), ∀ {A B C : ℝ}, 0 ≤ A → 0 ≤ B → 0 ≤ C →
      ∀ {f : ℕ → E → ℝ}, NewtonIncrements 6 f →
      (∀ n x, ‖x‖ ≤ r → NewtonKernelPrice x (f n) A B C) →
      ∀ n x, ‖x‖ ≤ r/12 → NewtonKernelJets k x (f n) (M*A) (M*B) (M*C) := by
  obtain ⟨J,hJ,scalar⟩ := newton_continuous_jets (E := E) (F := ℝ) hr k
  obtain ⟨D,hD,first⟩ := newton_uniform_jets (E := E) (F := ℝ) hr k
  obtain ⟨G,hG,gradient⟩ := newton_uniform_jets (E := E) (F := E) hr k
  let M := max J (max G (D * testCost))
  have hJM : J ≤ M := le_max_left _ _
  have hGM : G ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hDM : D * testCost ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM := hJ.trans_le hJM
  refine ⟨M,hM,?_⟩
  intro A B C hA hB hC f h hf n x hx
  have h₀ := hf n x (hx.trans (by linarith only [hr]))
  refine ⟨(price_gradient h₀).1, ?_, ?_, ?_, ?_, mul_nonneg hM.le hC⟩
  · exact (scalar hA h (fun n z hz => (Real.norm_eq_abs _).trans_le (hf n z hz).1) n x hx).mono
      (mul_le_mul_of_nonneg_right hJM hA)
  · let T := LinearMap.leftInverse (K := ℝ) (V := E) (V' := E →L[ℝ] ℝ)
      trialWeakPhasePair.toLinearMap
    exact (gradient hB (fun n => newtonGradient (f n)) (h.lift (d := 5) T)
      (fun n z hz => (price_gradient (hf n z hz)).2) n x hx).mono
        (mul_le_mul_of_nonneg_right hGM hB)
  · intro v
    let T := (ContinuousLinearMap.apply ℝ ℝ v).toLinearMap
    have hv := weakNorm_nonneg v
    have ht := zero_le_one.trans testCost_one
    refine (first (by positivity : 0 ≤ testCost*B*weakNorm v)
      (fun n z => fderiv ℝ (f n) z v) (h.lift (d := 5) T)
      (fun n z hz => price_first (hf n z hz) v) n x hx).mono ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDM hB) hv
  · intro v w
    have hv := weakNorm_nonneg v
    have hw := weakNorm_nonneg w
    refine (scalar (by positivity : 0 ≤ C*weakNorm v*weakNorm w) (h.hessian (d := 4) v w)
      (fun n z hz => (Real.norm_eq_abs _).trans_le ((hf n z hz).2.2 v w)) n x hx).mono ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJM hC) hv) hw

/-- At order zero one may use the actual small-ball prices, without a
derivative loss depending on the radius of that ball. -/
theorem newton_kernel_zero :
    ∃ K > (0:ℝ), ∀ {k : ℕ} {x : E} {f : E → ℝ} {A' B' C' A B C : ℝ},
      NewtonKernelJets k x f A' B' C' → NewtonKernelPrice x f A B C → 0 ≤ C →
      NewtonKernelJets 0 x f A (K*B) C := by
  refine ⟨testCost,zero_lt_one.trans_le testCost_one,?_⟩
  intro k x f A' B' C' A B C h p hC
  have hB := (norm_nonneg _).trans (price_gradient p).2
  refine ⟨h.derivative, ⟨h.value.smooth, ?_⟩, ⟨h.gradient.smooth, ?_⟩,
    fun v => ⟨(h.first v).smooth, ?_⟩, fun v w => ⟨(h.second v w).smooth, ?_⟩,hC⟩
  · rintro _ hi
    rw [Nat.eq_zero_of_le_zero hi,norm_iteratedFDeriv_zero,Real.norm_eq_abs]
    exact p.1
  · rintro _ hi
    rw [Nat.eq_zero_of_le_zero hi,norm_iteratedFDeriv_zero]
    exact (price_gradient p).2.trans (le_mul_of_one_le_left hB testCost_one)
  · rintro _ hi
    rw [Nat.eq_zero_of_le_zero hi,norm_iteratedFDeriv_zero]
    exact price_first p v
  · rintro _ hi
    rw [Nat.eq_zero_of_le_zero hi,norm_iteratedFDeriv_zero,Real.norm_eq_abs]
    exact p.2.2 v w

end QG.Scalar.Laboratory
