import QG.Scalar.BlackHoles.Records.Outgoing.PaidPulseColumns
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Reflections implementing exact reversible column permutations. -/

noncomputable section

open Set
open scoped InnerProductSpace ComplexOrder

namespace QG.Scalar.Records

open ScalarModel

variable {H : Hilbert} {ι : Type*}

/-- Reflect through the orthogonal complement of the closed difference
space. This also fixes every spectator orthogonal to the tested columns. -/
def columnInvolutionUnitary (v : ι → H.E) (σ : ι → ι) : Unitary H H :=
  (Submodule.span ℂ (range fun j => v j - v (σ j)))ᗮ.reflection

theorem columnInvolutionUnitary_apply (v : ι → H.E) (σ : ι → ι)
    (hσ : Function.Involutive σ)
    (hg : ∀ i j, ⟪v (σ i), v (σ j)⟫_ℂ = ⟪v i, v j⟫_ℂ) (i : ι) :
    columnInvolutionUnitary v σ (v i) = v (σ i) := by
  let D := Submodule.span ℂ (range fun j => v j - v (σ j))
  let U := columnInvolutionUnitary v σ
  have hp : v i + v (σ i) ∈ Dᗮ := by
    rw [Submodule.mem_orthogonal']
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨j, rfl⟩
      have h := hg i (σ j)
      rw [hσ j] at h
      simp only [inner_sub_right, inner_add_left, hg, h]
      abel
    · exact inner_zero_right _
    · intro x y _ _ hx hy
      rw [inner_add_right, hx, hy, add_zero]
    · intro c x _ hx
      rw [inner_smul_right, hx, mul_zero]
  have hm : v i - v (σ i) ∈ D := Submodule.subset_span (mem_range_self i)
  have ha : U (v i + v (σ i)) = v i + v (σ i) :=
    Dᗮ.reflection_mem_subspace_eq_self hp
  have hb : U (v i - v (σ i)) = -(v i - v (σ i)) :=
    Dᗮ.reflection_mem_subspace_orthogonalComplement_eq_neg (D.le_orthogonal_orthogonal hm)
  rw [map_add] at ha
  rw [map_sub] at hb
  have hc : U (v i) + U (v i) = v (σ i) + v (σ i) := by
    calc
      _ = (U (v i) + U (v (σ i))) + (U (v i) - U (v (σ i))) := by abel
      _ = v (σ i) + v (σ i) := by rw [ha, hb]; abel
  exact (smul_right_injective H.E (two_ne_zero : (2 : ℂ) ≠ 0)) (by simpa only [two_smul] using hc)

theorem columnInvolutionUnitary_fixed (v : ι → H.E) (σ : ι → ι) (u : H.E)
    (hu : ∀ j, ⟪v j, u⟫_ℂ = 0) : columnInvolutionUnitary v σ u = u := by
  let D := Submodule.span ℂ (range fun j => v j - v (σ j))
  apply Dᗮ.reflection_mem_subspace_eq_self
  rw [Submodule.mem_orthogonal]
  intro z hz
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨j, rfl⟩
    rw [inner_sub_left, hu, hu, sub_zero]
  · exact inner_zero_left _
  · intro x y _ _ hx hy
    rw [inner_add_left, hx, hy, add_zero]
  · intro c x _ hx
    rw [inner_smul_left, hx, mul_zero]

end QG.Scalar.Records
