import QG.Scalar.Scattering.Trees.Vertices.Coefficients
import QG.Scalar.Scattering.Trees.Vertices.CoeffLinear

/-! The square-free mixed coefficient obeys the subset Leibniz rule. -/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace QG.Scalar.Scattering
open ScalarModel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A fresh coordinate can be differentiated before all coordinates in the original set. -/
theorem coefficient_insert {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : Finset ι) (i : ι) (hi : i ∉ A) {f : (ι → ℝ) → V}
    (hf : ContDiffAt ℝ ∞ f 0) :
    coefficient (insert i A) f = coefficient A (fun t => fderiv ℝ f t (Pi.single i 1)) := by
  have hp : (insert i A).toList.Perm (A.toList ++ [i]) :=
    (Finset.toList_insert hi).trans (List.perm_append_comm (l₁ := [i]) (l₂ := A.toList))
  calc
    coefficient (insert i A) f = (A.toList ++ [i]).foldr coordinateDerivative f 0 :=
      foldr_coordinateDerivative_perm hp (hf.of_le (by simp))
    _ = coefficient A (fun t => fderiv ℝ f t (Pi.single i 1)) := by
      rw [List.foldr_append]
      rfl

theorem coefficient_mul (A : Finset ι) {f g : (ι → ℝ) → ℂ}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    coefficient A (fun t => f t * g t) =
      ∑ B ∈ A.powerset, coefficient B f * coefficient (A \ B) g := by
  induction A using Finset.induction_on generalizing f g with
  | empty => simp [coefficient]
  | @insert i A hi ih =>
    let f' := coordinateDerivative i f
    let g' := coordinateDerivative i g
    have hf' : ContDiffAt ℝ ∞ f' 0 :=
      (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have hg' : ContDiffAt ℝ ∞ g' 0 :=
      (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have hdiff : coordinateDerivative i (fun t => f t * g t) =ᶠ[𝓝 0]
        fun t => f t * g' t + f' t * g t := by
      have hf₁ : ContDiffAt ℝ 1 f 0 := hf.of_le (by simp)
      have hg₁ : ContDiffAt ℝ 1 g 0 := hg.of_le (by simp)
      filter_upwards [hf₁.eventually (by simp), hg₁.eventually (by simp)] with t hft hgt
      change fderiv ℝ (fun u => f u * g u) t (Pi.single i 1) =
        f t * g' t + f' t * g t
      rw [fderiv_fun_mul (hft.differentiableAt (by simp)) (hgt.differentiableAt (by simp))]
      simp only [add_apply, smul_apply, smul_eq_mul,
        f', g', coordinateDerivative, mul_comm (g t)]
    have hnot (B : Finset ι) (hB : B ∈ A.powerset) : i ∉ B :=
      Finset.notMem_of_mem_powerset_of_notMem hB hi
    have hdisj : Disjoint A.powerset (A.powerset.image (insert i)) := by
      refine Finset.disjoint_left.mpr fun B hB hmem => ?_
      obtain ⟨D, _, rfl⟩ := Finset.mem_image.mp hmem
      exact hnot (insert i D) hB (Finset.mem_insert_self i D)
    have hinj : Set.InjOn (insert i) (↑A.powerset : Set (Finset ι)) := by
      intro B hB D hD h
      have he := congrArg (fun S : Finset ι => S.erase i) h
      simpa only [Finset.erase_insert (hnot B hB), Finset.erase_insert (hnot D hD)] using he
    rw [coefficient_insert A i hi (hf.mul hg)]
    change coefficient A (coordinateDerivative i (fun t => f t * g t)) = _
    rw [coefficient_congr A hdiff,
      coefficient_add A (hf.mul hg') (hf'.mul hg), ih hf hg', ih hf' hg,
      Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_)
    · intro B hB
      rw [Finset.insert_sdiff_of_notMem A (hnot B hB),
        coefficient_insert (A \ B) i (fun h => hi (Finset.mem_sdiff.mp h).1) hg]
      rfl
    · intro B hB
      rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem hi,
        coefficient_insert B i (hnot B hB) hf]
      rfl

end QG.Scalar.Scattering
