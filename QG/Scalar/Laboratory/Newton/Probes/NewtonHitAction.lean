import QG.Scalar.Laboratory.Newton.Probes.NewtonHitAlgebra
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitSquare

/-! Changes of one-particle variables on a bounded number square.
A star ring equivalence allows the physical antiunitary as well as
spatial translations, rotations and the two free phases. -/

noncomputable section

open Set Filter MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The same change of a single mode works at every auxiliary count. -/
structure NewtonHitAction (V : Set Space3)
    (Φ : Op completedHilbert ≃⋆+* Op completedHilbert) : Prop where
  continuous : Continuous Φ
  scalar : ∀ z : ℂ, ∃ w : ℂ, Φ (z • 1) = w • 1
  count : ∀ n, Φ (newtonHitQ n) = newtonHitQ n
  lower : ∀ {f : Amp} (hf : Amplitude f), (∀ᵐ k ∂volume, k ∉ V → f k = 0) →
    ∃ (g : Amp) (hg : Amplitude g), (∀ᵐ k ∂volume, k ∉ V → g k = 0) ∧
      ∀ n, Φ (newtonHitLower n hf) = newtonHitLower n hg

variable {V : Set Space3} {Φ : Op completedHilbert ≃⋆+* Op completedHilbert}

theorem NewtonHitAction.unitary (U : Unitary completedHilbert completedHilbert)
    (hQ : ∀ n v, U (newtonHitQ n v) = newtonHitQ n (U v))
    (hA : ∀ {f : Amp} (hf : Amplitude f), (∀ᵐ k ∂volume, k ∉ V → f k = 0) →
      ∃ (g : Amp) (hg : Amplitude g), (∀ᵐ k ∂volume, k ∉ V → g k = 0) ∧
        ∀ n, U.conjStarAlgEquiv (newtonHitLower n hf) = newtonHitLower n hg) :
    NewtonHitAction V U.conjStarAlgEquiv.toStarRingEquiv := by
  refine ⟨U.toContinuousLinearEquiv.conjContinuousAlgEquiv.continuous, ?_, ?_, hA⟩
  · intro z
    exact ⟨z, show U.conjStarAlgEquiv (z • 1) = z • 1 by rw [map_smul,map_one]⟩
  · intro n
    ext v
    change U (newtonHitQ n (U.symm v)) = _
    rw [hQ,U.apply_symm_apply]

theorem NewtonHitAction.algebra (h : NewtonHitAction V Φ)
    {A : ℕ → Op completedHilbert} (hA : A ∈ newtonHitAlgebra V) :
    (fun m => Φ (A m)) ∈ newtonHitAlgebra V := by
  unfold newtonHitAlgebra at hA
  induction hA using Algebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨f,hf,hV,hA⟩ := hA
    obtain ⟨g,hg,hgV,hEq⟩ := h.lower hf hV
    rcases hA with rfl|rfl
    · simp only [hEq]
      exact newtonHitAlgebra_lower hg hgV
    · have ha (m : ℕ) : Φ (newtonHitLower m hf).adjoint = (newtonHitLower m hg).adjoint := by
        rw [← ContinuousLinearMap.star_eq_adjoint,map_star,hEq,ContinuousLinearMap.star_eq_adjoint]
      simp only [ha]
      exact newtonHitAlgebra_raise hg hgV
  | algebraMap z =>
    obtain ⟨w,hw⟩ := h.scalar z
    simp only [Algebra.algebraMap_eq_smul_one, Pi.smul_apply, Pi.one_apply, hw]
    exact (newtonHitAlgebra V).toSubmodule.smul_mem w (newtonHitAlgebra V).one_mem
  | add A B _ _ ha hb =>
    simp only [Pi.add_apply,map_add]
    exact (newtonHitAlgebra V).add_mem ha hb
  | mul A B _ _ ha hb =>
    simp only [Pi.mul_apply,map_mul]
    exact (newtonHitAlgebra V).mul_mem ha hb

theorem NewtonHitAction.space (h : NewtonHitAction V Φ)
    {n : ℕ} {X : Op completedHilbert} (hX : X ∈ newtonHitSpace V n) :
    Φ X ∈ newtonHitSpace V n := by
  refine newtonHitSpace_map Φ h.continuous ?_ hX
  rintro Y ⟨A,hA,hY⟩
  refine newtonHitSpace_mem (h.algebra hA) ?_
  filter_upwards [hY] with m hm
  rw [← hm, map_mul, map_mul, h.count]

end QG.Scalar.Laboratory
