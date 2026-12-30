import QG.Scalar.Geometry.Flow.DirectionalCalculus
import Mathlib.LinearAlgebra.Basis.Prod

/-! Joint differentiability from spatial directional derivatives and a time derivative. -/

noncomputable section
open Set
open scoped ContDiff

namespace QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2200000

/-- Spatial directions and the time direction supply the derivatives along
a product basis. Their `C^n` regularity gives `C^(n+1)` jointly. -/
theorem contDiffOn_prod_of_directions {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {O : Set (E × ℝ)} {f : E × ℝ → V} {n : ℕ} (ho : IsOpen O)
    (hs : ∀ w : E, ∃ g : E × ℝ → V, ContDiffOn ℝ n g O ∧
      ∀ x ∈ O, HasDerivAt (fun h : ℝ => f (x.1 + h • w, x.2)) (g x) 0)
    (ht : ∃ g : E × ℝ → V, ContDiffOn ℝ n g O ∧
      ∀ x ∈ O, HasDerivAt (fun t => f (x.1, t)) (g x) x.2) :
    ContDiffOn ℝ (↑(n + 1) : ℕ∞ω) f O := by
  classical
  let b := Module.finBasis ℝ E
  let bt := Module.Basis.singleton Unit ℝ
  let B := b.prod bt
  choose gs hgs using hs
  obtain ⟨gt, hgt, hdt⟩ := ht
  let g : Fin (Module.finrank ℝ E) ⊕ Unit → E × ℝ → V := Sum.elim (fun i => gs (b i)) (fun _ => gt)
  have hgc (i : Fin (Module.finrank ℝ E) ⊕ Unit) : ContDiffOn ℝ n (g i) O := by
    cases i with
    | inl i => exact (hgs (b i)).1
    | inr i => exact hgt
  have hgd (i : Fin (Module.finrank ℝ E) ⊕ Unit) (x : E × ℝ) (hx : x ∈ O) :
      HasDerivAt (fun h : ℝ => f (x + h • B i)) (g i x) 0 := by
    cases i with
    | inl i =>
      have he : B (Sum.inl i) = (b i, 0) :=
        Prod.ext (b.prod_apply_inl_fst bt i) (b.prod_apply_inl_snd bt i)
      rcases x with ⟨e, t⟩
      simpa only [he, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, g, Sum.elim_inl] using
        (hgs (b i)).2 (e, t) hx
    | inr i =>
      have he : B (Sum.inr i) = (0, 1) :=
        Prod.ext (b.prod_apply_inr_fst bt i) ((b.prod_apply_inr_snd bt i).trans (Module.Basis.singleton_apply _ _ _))
      have hline : HasDerivAt (fun h : ℝ => x.2 + h) 1 0 := (hasDerivAt_id' 0).const_add x.2
      have hcomp := (hdt x hx).scomp_of_eq (0 : ℝ) hline (add_zero x.2).symm
      rcases x with ⟨e, t⟩
      simpa only [he, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, smul_eq_mul, mul_one,
        one_smul, g, Sum.elim_inr, Function.comp_def] using hcomp
  let A (x : E × ℝ) := (B.constr ℝ (fun i => g i x)).toContinuousLinearMap
  have hA (x : E × ℝ) (hx : x ∈ O) : HasFDerivAt f (A x) x :=
    hasFDerivAt_of_basis_directions B ho (fun i => (hgc i).continuousOn) hgd hx
  have hAc : ContDiffOn ℝ n A O := by
    apply contDiffOn_clm_apply.mpr
    intro y
    have he (x : E × ℝ) : A x y = (B.repr y).sum (fun i a => a • g i x) := B.constr_apply ℝ _ _
    simp_rw [he, Finsupp.sum]
    exact ContDiffOn.sum fun i _ => contDiffOn_const.smul (hgc i)
  rw [show (↑(n + 1) : ℕ∞ω) = (↑n : ℕ∞ω) + 1 by norm_cast, contDiffOn_succ_iff_fderiv_of_isOpen ho]
  refine ⟨fun x hx => (hA x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact hAc.congr fun x hx => (hA x hx).fderiv

end QG.Scalar.Geometry.Dirichlet
