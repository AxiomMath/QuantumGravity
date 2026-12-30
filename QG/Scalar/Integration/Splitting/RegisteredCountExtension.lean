import QG.Scalar.Scattering.Collision.Generators.LiftCoreOperator
import QG.Scalar.Scattering.Collision.Generators.CountAnalytic

/-! Bounded extension of symmetric rows on the physical count filtration. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Recognition Scattering

set_option autoImplicit false

/-- Cross-count symmetry identifies the rows on overlaps, and a uniform
bound extends them to a self-adjoint operator on the completed space. -/
theorem extend_count_rows {c : Constants} {x : Realized c} (F : ℕ → Op x.H)
    {B : ℝ} (hB : 0 ≤ B)
    (hsym : ∀ n m (u v : x.H.E), finiteCount x n u → finiteCount x m v →
      ⟪F n u, v⟫_ℂ = ⟪u, F m v⟫_ℂ)
    (hNorm : ∀ n (v : x.H.E), finiteCount x n v → ‖F n v‖ ≤ B * ‖v‖) :
    ∃ L : Op x.H, IsSelfAdjoint L ∧ ‖L‖ ≤ B ∧
      ∀ n (v : x.H.E), finiteCount x n v → L v = F n v := by
  let core := collisionCoreSubmodule x
  have hd : DenseRange (core.subtype : core → x.H.E) := (dense_collisionCore x).denseRange_val
  let count (u : core) := u.property.choose
  have hc (u : core) : finiteCount x (count u) u := u.property.choose_spec.choose_spec.2
  have hsame (u : x.H.E) {n m : ℕ} (hn : finiteCount x n u) (hm : finiteCount x m u) :
      F n u = F m u := by
    apply (dense_collisionCore x).eq_of_inner_left ℂ
    rintro v ⟨k, _, _, hv⟩
    exact (hsym n k u v hn hv).trans (hsym m k u v hm hv).symm
  let value (u : core) := F (count u) u
  have hvalue (u : core) {n : ℕ} (h : finiteCount x n u) : value u = F n u :=
    hsame u (hc u) h
  let K : core →ₗ[ℂ] x.H.E := {
    toFun := value
    map_add' := by
      intro u v
      let n := max (count u) (count v)
      have hu : finiteCount x n u := finiteCount_mono (le_max_left _ _) (hc u)
      have hv : finiteCount x n v := finiteCount_mono (le_max_right _ _) (hc v)
      have huv : finiteCount x n (u + v : core) := by
        unfold finiteCount at hu hv ⊢
        rw [Submodule.coe_add, map_add, hu, hv]
      change value (u + v) = value u + value v
      rw [hvalue _ huv, hvalue _ hu, hvalue _ hv, Submodule.coe_add, map_add]
    map_smul' := by
      intro a u
      have hau : finiteCount x (count u) (a • u : core) := by
        have hu := hc u
        unfold finiteCount at hu ⊢
        rw [Submodule.coe_smul, map_smul, hu]
      change value (a • u) = a • value u
      rw [hvalue _ hau, hvalue _ (hc u), Submodule.coe_smul, map_smul] }
  have hK (u : core) : ‖K u‖ ≤ B * ‖core.subtype u‖ := hNorm (count u) u (hc u)
  let L : Op x.H := K.extendOfNorm core.subtype
  have hL (u : core) : L u = value u := LinearMap.extendOfNorm_eq hd ⟨B, hK⟩ u
  have hSym (u v : x.H.E) : ⟪L u, v⟫_ℂ = ⟪u, L v⟫_ℂ := by
    refine hd.induction_on₂ (p := fun u v => ⟪L u, v⟫_ℂ = ⟪u, L v⟫_ℂ)
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun u v => ?_) u v
    change ⟪L (u : x.H.E), (v : x.H.E)⟫_ℂ = ⟪(u : x.H.E), L (v : x.H.E)⟫_ℂ
    rw [hL u, hL v]
    exact hsym (count u) (count v) u v (hc u) (hc v)
  refine ⟨L, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hSym,
    LinearMap.opNorm_extendOfNorm_le hd hB hK, ?_⟩
  intro n u hu
  apply (dense_collisionCore x).eq_of_inner_left ℂ
  intro v hv
  let w : core := ⟨v, hv⟩
  rw [hSym u v, show L v = value w from hL w]
  exact (hsym n (count w) u v hu (hc w)).symm

end QG.Scalar.Integration.RegisteredSplitting
