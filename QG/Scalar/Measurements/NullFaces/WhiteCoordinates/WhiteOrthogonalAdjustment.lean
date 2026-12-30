import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! A finite orthogonal adjustment is built from reflections. Its difference
from the identity has range in the span of the old and new frames. -/

noncomputable section

open Set Submodule
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem reflectionCorrection {K : Submodule ℝ E} {d : E} (hd : d ∈ K) (x : E) :
    (ℝ ∙ d)ᗮ.reflection x - x ∈ K := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  have h := K.neg_mem (K.nsmul_mem (K.smul_mem (⟪d, x⟫_ℝ / ‖d‖ ^ 2) hd) 2)
  convert h using 1
  abel

/-- Match two finite orthonormal families by an orthogonal adjustment
whose correction lies in any common subspace containing both families. -/
theorem orthogonalAdjustment {ι : Type*} (e f : ι → E) (he : Orthonormal ℝ e)
    (hf : Orthonormal ℝ f) (I : Finset ι) (K : Submodule ℝ E)
    (heK : ∀ i ∈ I, e i ∈ K) (hfK : ∀ i ∈ I, f i ∈ K) :
    ∃ U : E ≃ₗᵢ[ℝ] E, (∀ i ∈ I, U (e i) = f i) ∧ ∀ x, U x - x ∈ K := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      exact ⟨LinearIsometryEquiv.refl ℝ E, by simp, fun x => by simp⟩
  | @insert i I hi ih =>
      obtain ⟨U, hmatch, hU⟩ := ih (fun j hj => heK j (Finset.mem_insert_of_mem hj))
        (fun j hj => hfK j (Finset.mem_insert_of_mem hj))
      let d := U (e i) - f i
      let R := (ℝ ∙ d)ᗮ.reflection
      have hd : d ∈ K := by
        have he' : U (e i) ∈ K := (sub_add_cancel (U (e i)) (e i)) ▸
          K.add_mem (hU (e i)) (heK i (Finset.mem_insert_self i I))
        exact K.sub_mem he' (hfK i (Finset.mem_insert_self i I))
      refine ⟨U.trans R, ?_, ?_⟩
      · intro j hj
        rw [LinearIsometryEquiv.trans_apply]
        rcases Finset.mem_insert.mp hj with rfl | hjI
        · exact Submodule.reflection_sub (by rw [U.norm_map, he.1, hf.1])
        · rw [hmatch j hjI]
          apply Submodule.reflection_mem_subspace_eq_self
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
          rw [real_inner_comm]
          change ⟪U (e i) - f i, f j⟫_ℝ = 0
          have hij : i ≠ j := fun h => hi (h.symm ▸ hjI)
          calc
            _ = ⟪U (e i), U (e j)⟫_ℝ - ⟪f i, f j⟫_ℝ := by
              rw [inner_sub_left, hmatch j hjI]
            _ = _ := by rw [U.inner_map_map, he.2 hij, hf.2 hij, sub_zero]
      · intro x
        have h := K.add_mem (reflectionCorrection hd (U x)) (hU x)
        change R (U x) - x ∈ K
        convert h using 1
        abel

end QG.Scalar.Laboratory
