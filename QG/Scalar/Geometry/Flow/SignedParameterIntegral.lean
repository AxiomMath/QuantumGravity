import QG.Scalar.Geometry.Flow.ParameterIntegral
import QG.Scalar.Geometry.Flow.JointCalculus

/-! Finite-dimensional calculus for moving endpoints. -/

noncomputable section
open Set
open scoped ContDiff Interval

namespace QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048

/-- A signed integral between two moving endpoints in an open interval
preserves finite parameter regularity. The endpoints may cross. -/
theorem contDiffOn_signedParameterIntegral {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {n : ℕ} {O : Set P} {J : Set ℝ} {f : P × ℝ → V} {s t : P → ℝ}
    (hO : IsOpen O) (hJ : IsOpen J) (hord : OrdConnected J)
    (hf : ContDiffOn ℝ n f (O ×ˢ J)) (hs : ContDiffOn ℝ n s O) (ht : ContDiffOn ℝ n t O)
    (hsJ : MapsTo s O J) (htJ : MapsTo t O J) :
    ContDiffOn ℝ n (fun p => ∫ u in s p..t p, f (p,u)) O := by
  let g (q : P × ℝ) := (q.1, s q.1 + (t q.1 - s q.1) * q.2)
  let U := (O ×ˢ univ) ∩ g ⁻¹' (O ×ˢ J)
  have hfst : MapsTo (Prod.fst : P × ℝ → P) (O ×ˢ univ) O := fun _ h => h.1
  have hg : ContDiffOn ℝ n g (O ×ˢ univ) := by
    have hS := hs.comp contDiffOn_fst hfst
    have hT := ht.comp contDiffOn_fst hfst
    exact contDiffOn_fst.prodMk (hS.add ((hT.sub hS).mul contDiffOn_snd))
  have ho : IsOpen (O ×ˢ (univ : Set ℝ)) := hO.prod isOpen_univ
  have hU : IsOpen U := hg.continuousOn.isOpen_inter_preimage ho (hO.prod hJ)
  have hsub : O ×ˢ Icc (0 : ℝ) 1 ⊆ U := by
    rintro ⟨p,u⟩ ⟨hp,hu⟩
    refine ⟨⟨hp, mem_univ _⟩, hp, hord.uIcc_subset (hsJ hp) (htJ hp) ?_⟩
    have hA : s p + (t p - s p) * u = (1-u) * s p + u * t p := by ring
    change s p + (t p - s p) * u ∈ uIcc (s p) (t p)
    rw [hA]
    exact (convex_uIcc (s p) (t p)) (left_mem_uIcc) (right_mem_uIcc)
      (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
  have hG : ContDiffOn ℝ n (f ∘ g) U :=
    hf.comp (hg.mono inter_subset_left) (fun _ h => h.2)
  have hI := contDiffOn_unitIntegral hO hU hsub hG
  apply ((ht.sub hs).smul hI).congr
  intro p _
  have h := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1)
    (fun u => f (p,u)) (t p-s p) (s p)
  change (∫ u in s p..t p, f (p,u)) = (t p - s p) • ∫ u in (0 : ℝ)..1,
    f (p, s p + (t p - s p) * u)
  simpa only [mul_zero, add_zero, mul_one, add_sub_cancel] using h.symm

/-- Derivatives along a finite basis with order n imply joint
differentiability of order n+1. -/
theorem contDiffOn_of_basis_directions {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {ι : Type} [Fintype ι] (B : Module.Basis ι ℝ E)
    {O : Set E} {f : E → V} {n : ℕ} (ho : IsOpen O)
    (hs : ∀ i, ∃ g : E → V, ContDiffOn ℝ n g O ∧
      ∀ p ∈ O, HasDerivAt (fun h : ℝ => f (p + h • B i)) (g p) 0) :
    ContDiffOn ℝ (↑(n + 1) : ℕ∞ω) f O := by
  classical
  choose g hg hd using hs
  let A (p : E) := (B.constr ℝ (fun i => g i p)).toContinuousLinearMap
  have hA (p : E) (hp : p ∈ O) : HasFDerivAt f (A p) p :=
    hasFDerivAt_of_basis_directions B ho (fun i => (hg i).continuousOn) hd hp
  have hAc : ContDiffOn ℝ n A O := by
    apply contDiffOn_clm_apply.mpr
    intro y
    have he (p : E) : A p y = (B.repr y).sum (fun i a => a • g i p) := B.constr_apply ℝ _ _
    simp_rw [he, Finsupp.sum]
    exact ContDiffOn.sum fun i _ => contDiffOn_const.smul (hg i)
  rw [show (↑(n + 1) : ℕ∞ω) = (↑n : ℕ∞ω) + 1 by norm_cast, contDiffOn_succ_iff_fderiv_of_isOpen ho]
  exact ⟨fun p hp => (hA p hp).differentiableAt.differentiableWithinAt, by simp,
    hAc.congr fun p hp => (hA p hp).fderiv⟩

end QG.Scalar.Geometry.Dirichlet
