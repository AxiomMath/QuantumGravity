import QG.Scalar.Scattering.Radial.OccupationRadialAdjoint
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! Strong adjoint convergence on the ordinary scalar L² columns
controls all bounded test functionals on the screened product. -/

noncomputable section

open Filter ContinuousLinearMap
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering

private theorem screenedColumns_dual_tendsto {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : Submodule ℂ (ι → E)) (l : Filter ℝ)
    (B : ℝ → S →L[ℂ] S) (D : ℝ → E →L[ℂ] E)
    (hB : ∀ t (u : S) i, (B t u).val i = D t (u.val i))
    (hD : ∀ v, Tendsto (fun t => (D t).adjoint v) l (𝓝 0))
    (F : StrongDual ℂ S) :
    Tendsto (fun t => ‖F.comp (B t)‖) l (𝓝 0) := by
  classical
  obtain ⟨G, hG, _⟩ := exists_extension_norm_eq S F
  let g (i : ι) := G.comp (ContinuousLinearMap.single (R := ℂ) (φ := fun _ : ι => E) i)
  let y (i : ι) := (InnerProductSpace.toDual ℂ E).symm (g i)
  have hg (u : ι → E) : G u = ∑ i, ⟪y i, u i⟫_ℂ := by
    calc
      _ = G (∑ i, Pi.single i (u i)) := by rw [Finset.univ_sum_single]
      _ = _ := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => (InnerProductSpace.toDual_symm_apply
          (y := g i) (x := u i)).symm
  let b (t : ℝ) := ∑ i, ‖(D t).adjoint (y i)‖
  have hb (t : ℝ) : 0 ≤ b t := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hb0 : Tendsto b l (𝓝 0) := by
    simpa only [b, norm_zero, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => (hD (y i)).norm)
  refine squeeze_zero (fun t => (F.comp (B t)).opNorm_nonneg) (fun t => opNorm_le_bound _ (hb t) fun u => ?_) hb0
  change ‖F (B t u)‖ ≤ _
  rw [← hG (B t u), hg]
  simp_rw [hB, ← adjoint_inner_left]
  calc
    _ ≤ ∑ i, ‖⟪(D t).adjoint (y i), u.val i⟫_ℂ‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖(D t).adjoint (y i)‖ * ‖u‖ := Finset.sum_le_sum fun i _ =>
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (norm_le_pi_norm (f := u.val) i) (norm_nonneg _))
    _ = _ := (Finset.sum_mul _ _ _).symm

end QG.Scalar.Scattering
