import QG.Canonical.Scattering
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! Slotwise linearity from scaling and differentiability. -/

noncomputable section

namespace QG.Scalar.Scattering

/-- A differentiable map with the product scaling law is linear in each slot. -/
theorem multilinear_of_scaling
    {ι V W : Type} [Fintype ι] [dec : DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : (ι → V) → W) (hf : Differentiable ℝ f)
    (h : ∀ (u : ι → V) (d : ι → ℝ), (∀ i, d i ≠ 0) →
      f (fun i => d i • u i) = (∏ i, d i) • f u) :
    ∃ L : MultilinearMap ℝ (fun _ : ι => V) W, ∀ u, f u = L u := by
  have hscale_ne (u : ι → V) (i : ι) (v : V) (t : ℝ) (ht : t ≠ 0) :
      f (Function.update u i (t • v)) = t • f (Function.update u i v) := by
    let d := Function.update (fun _ : ι => (1 : ℝ)) i t
    have hd (j : ι) : d j ≠ 0 := by
      by_cases hj : j = i
      · subst j
        simpa [d] using ht
      · simp [d, Function.update_of_ne hj]
    have hslots : (fun j => d j • Function.update u i v j) =
        Function.update u i (t • v) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [d]
      · simp [d, Function.update_of_ne hj]
    have hprod : ∏ j, d j = t := by
      dsimp only [d]
      rw [Finset.prod_update_of_mem (Finset.mem_univ i)]
      simp
    rw [← hslots, h _ _ hd, hprod]
  have hscale (u : ι → V) (i : ι) (v : V) (t : ℝ) :
      f (Function.update u i (t • v)) = t • f (Function.update u i v) := by
    by_cases ht : t = 0
    · have htwo := hscale_ne u i 0 2 (by norm_num)
      rw [smul_zero, two_smul] at htwo
      have hz : f (Function.update u i 0) = 0 := by
        exact add_left_cancel (by simpa only [add_zero] using htwo.symm)
      simpa [ht] using hz
    · exact hscale_ne u i v t ht
  have hlinear (u : ι → V) (i : ι) :
      ∃ D : V →L[ℝ] W, ∀ v, f (Function.update u i v) = D v := by
    let insert : V →L[ℝ] (ι → V) := ContinuousLinearMap.single ℝ (fun _ : ι => V) i
    let base := Function.update u i (0 : V)
    refine ⟨(fderiv ℝ f base).comp insert, fun v => ?_⟩
    have hpath : (fun t : ℝ => f (base + t • insert v)) =
        fun t => t • f (Function.update u i v) := by
      funext t
      have heq : base + t • insert v = Function.update u i (t • v) := by
        funext j
        change Function.update u i 0 j + t • (Pi.single i v : ι → V) j =
          Function.update u i (t • v) j
        by_cases hj : j = i
        · subst j
          simp
        · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
      rw [heq, hscale]
    have hd := (hf base).hasFDerivAt.hasLineDerivAt (insert v)
    change HasDerivAt (fun t : ℝ => f (base + t • insert v))
      (fderiv ℝ f base (insert v)) 0 at hd
    rw [hpath] at hd
    have hlin : HasDerivAt (fun t : ℝ => t • f (Function.update u i v))
        (f (Function.update u i v)) 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (f (Function.update u i v))
    exact hlin.unique hd
  refine ⟨{toFun := f, map_update_add' := ?_, map_update_smul' := ?_}, fun _ => rfl⟩
  · intro inst u i v w
    have : inst = dec := Subsingleton.elim _ _
    subst inst
    obtain ⟨D, hD⟩ := hlinear u i
    simp only [hD, map_add]
  · intro inst u i c v
    have : inst = dec := Subsingleton.elim _ _
    subst inst
    exact hscale u i v c

/-- Expanding a weighted finite sum in each slot gives a sum over all slot choices. -/
theorem multilinear_sum_expansion
    {ι V W α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    [AddCommMonoid V] [Module ℝ V] [AddCommMonoid W] [Module ℝ W]
    (L : MultilinearMap ℝ (fun _ : ι => V) W) (g : ι → α → V) (w : ι → α → ℝ) :
    L (fun i => ∑ a, w i a • g i a) =
      ∑ j : ι → α, (∏ i, w i (j i)) • L (fun i => g i (j i)) := by
  rw [L.map_sum (α := fun _ => α) (fun i a => w i a • g i a)]
  exact Finset.sum_congr rfl fun j _ =>
    L.map_smul_univ (fun i => w i (j i)) (fun i => g i (j i))

end QG.Scalar.Scattering
