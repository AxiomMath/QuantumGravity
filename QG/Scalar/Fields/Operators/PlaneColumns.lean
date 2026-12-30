import QG.Scalar.Fields.Operators.PlaneCopy
import QG.ScalarModel.Canonical

/-! The simultaneous occupation decomposition. Every column is an isometric
copy of the entire multiplicity space of the finite Weyl action. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate Topology
namespace QG.Scalar.Fields.PlaneAction
open ScalarModel Approximation Oscillator Recognition

variable {H K : Hilbert} {g s : ℕ} (A : PlaneAction H (g+s))
  (B : Resolution g s) (U : K.E ≃ₗᵢ[ℂ] Osc (g+s)) (ht : Total (ket one_pos B U))
include ht

theorem copy_add (v u : A.spectator.E) :
    A.copy B U (v + u) = A.copy B U v + A.copy B U u := by
  apply onTotal ht
  intro z
  simp only [add_apply, A.copy_ket B U ht, orbit, map_add]

theorem copy_smul (r : ℂ) (v : A.spectator.E) :
    A.copy B U (r • v) = r • A.copy B U v := by
  apply onTotal ht
  intro z
  simp only [smul_apply, A.copy_ket B U ht, orbit, map_smul]

def column (m : Occupation (g+s)) : Iso A.spectator H where
  toFun v := A.copy B U v (occupationBasis one_pos U m)
  map_add' v u := by rw [A.copy_add B U ht, add_apply]
  map_smul' r v := by rw [A.copy_smul B U ht, smul_apply, RingHom.id_apply]
  norm_map' v := by
    change ‖A.copy B U v (occupationBasis one_pos U m)‖ = ‖v‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), A.copy_inner B U ht, inner_self_eq_norm_sq_to_K,
      (occupationBasis one_pos U).orthonormal.1, RCLike.ofReal_one, one_pow, one_mul,
      ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

theorem column_orthogonal (m l : Occupation (g+s)) (h : m ≠ l) (v u : A.spectator.E) :
    ⟪A.column B U ht m v,A.column B U ht l u⟫_ℂ = 0 := by
  change ⟪A.copy B U v _, A.copy B U u _⟫_ℂ = 0
  rw [A.copy_inner B U ht, (occupationBasis one_pos U).orthonormal.2 h, zero_mul]

theorem column_total : Dense (Submodule.span ℂ (⋃ m, Set.range (A.column B U ht m)) : Set H.E) := by
  let M := Submodule.span ℂ (⋃ m, Set.range (A.column B U ht m))
  have hmem (v : A.spectator.E) (y : K.E) : A.copy B U v y ∈ M.topologicalClosure := by
    let L := M.topologicalClosure.comap (A.copy B U v).toLinearMap
    have hle : Submodule.span ℂ (Set.range (occupationBasis one_pos U)) ≤ L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨m, rfl⟩
      exact M.le_topologicalClosure (Submodule.subset_span (Set.mem_iUnion.mpr ⟨m,v,rfl⟩))
    have hc := Submodule.topologicalClosure_minimal _ hle
      (M.isClosed_topologicalClosure.preimage (A.copy B U v).continuous)
    rw [(occupationBasis one_pos U).dense_span] at hc
    exact hc (Submodule.mem_top : y ∈ (⊤ : Submodule ℂ K.E))
  apply Dense.of_closure
  refine (A.orbit_total_labels B).mono (show _ ≤ M.topologicalClosure from ?_)
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨z,v⟩,rfl⟩
  change A.orbit B v z ∈ M.topologicalClosure
  rw [← A.copy_ket B U ht]
  exact hmem v _

def columns : ScalarModel.Columns H (Occupation (g+s)) where
  rem := A.spectator
  V := A.column B U ht
  orthogonal := A.column_orthogonal B U ht
  total := A.column_total B U ht

theorem column_apply (m : Occupation (g+s)) (v : A.spectator.E) :
    (A.columns B U ht).V m v = A.copy B U v (occupationBasis one_pos U m) := rfl

end QG.Scalar.Fields.PlaneAction
