import QG.Scalar.Geometry.MassVariation.UniformFrechetBounds
import QG.Scalar.Geometry.MassVariation.MassRayBoundedComposition

/-! Uniform derivatives of finite-dimensional composition in the spatial supremum norm. -/

noncomputable section
open Set Metric ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction
namespace QG.Scalar.Geometry.Dirichlet

universe u

variable {A : Type*} {E F : Type u} [TopologicalSpace A] [Nonempty A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Point evaluation identifies the derivatives of composition on bounded fields
with the finite-dimensional derivatives, evaluated on the same directions. -/
theorem boundedComposition_iteratedFDeriv_eval {f : E → F}
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (k : ℕ) (u : A →ᵇ E)
    (v : Fin k → A →ᵇ E) (x : A) :
    iteratedFDeriv ℝ k (boundedComposition f (hf 0).continuous) u v x =
      iteratedFDeriv ℝ k f (u x) (fun j => v j x) := by
  let L := BoundedContinuousFunction.evalCLM ℝ (β := F) x
  let P := BoundedContinuousFunction.evalCLM ℝ (β := E) x
  let C := boundedComposition (A := A) f (hf 0).continuous
  have hC : ContDiff ℝ k C := boundedComposition_contDiff hf k
  have he : L ∘ C = f ∘ P := rfl
  have hleft := L.iteratedFDeriv_comp_left hC.contDiffAt (x := u) (i := k) (by simp)
  have hright := P.iteratedFDeriv_comp_right (hf k) u (i := k) (by simp)
  rw [he, hright] at hleft
  exact (DFunLike.congr_fun hleft v).symm

/-- One bound for all derivatives through `n` on a fixed supremum-norm
ball. The constant comes from compact balls in the value space. -/
theorem boundedComposition_iteratedFDeriv_bound {f : E → F}
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (n : ℕ) (R : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ u : A →ᵇ E, ‖u‖ ≤ R → ∀ k ≤ n,
      ‖iteratedFDeriv ℝ k (boundedComposition f (hf 0).continuous) u‖ ≤ C := by
  have hcompact := isCompact_closedBall (0 : E) R
  choose B hB using fun k => hcompact.exists_bound_of_continuousOn
    ((hf k).continuous_iteratedFDeriv'.continuousOn)
  let C := ∑ k ∈ Finset.range (n + 1), max 0 (B k)
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => le_max_left _ _
  refine ⟨C, hC, fun u hu k hk => ?_⟩
  refine ContinuousMultilinearMap.opNorm_le_bound
    (f := iteratedFDeriv ℝ k (boundedComposition f (hf 0).continuous) u) hC fun v => ?_
  have hprod : 0 ≤ ∏ i, ‖v i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hC hprod)).mpr fun x => ?_
  rw [boundedComposition_iteratedFDeriv_eval hf]
  have hx : u x ∈ closedBall (0 : E) R := by
    rw [mem_closedBall, dist_zero_right]
    exact (u.norm_coe_le_norm x).trans hu
  have hbound : ‖iteratedFDeriv ℝ k f (u x)‖ ≤ C :=
    (hB k (u x) hx).trans ((le_max_right _ _).trans
      (Finset.single_le_sum (fun _ _ => le_max_left _ _) (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk))))
  exact ((iteratedFDeriv ℝ k f (u x)).le_opNorm _).trans
    (mul_le_mul hbound (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => (v i).norm_coe_le_norm x)) (by positivity) hC)

variable {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U : Set X} {n : ℕ}

/-- A family of uniformly bounded fields admits uniform derivative bounds
after the same smooth finite-dimensional coefficient is applied pointwise. -/
theorem UniformFrechetBounds.boundedComposition {g : ι → X → A →ᵇ E}
    (hg : UniformFrechetBounds n U g) (hU : UniqueDiffOn ℝ U)
    {f : E → F} (hf : ∀ n : ℕ, ContDiff ℝ n f) :
    UniformFrechetBounds n U (fun t z => boundedComposition f (hf 0).continuous (g t z)) := by
  obtain ⟨R, _, hR⟩ := hg.bounds
  obtain ⟨C, hC, h⟩ := boundedComposition_iteratedFDeriv_bound (A := A) hf n R
  apply hg.comp (V := Set.univ) (boundedComposition_contDiff hf n).contDiffOn hU uniqueDiffOn_univ
    (fun _ => mapsTo_univ _ _) hC
  intro t z hz k hk
  rw [iteratedFDerivWithin_univ]
  apply h _ _ k hk
  simpa only [norm_iteratedFDerivWithin_zero] using hR t z hz 0 (Nat.zero_le n)

end QG.Scalar.Geometry.Dirichlet
