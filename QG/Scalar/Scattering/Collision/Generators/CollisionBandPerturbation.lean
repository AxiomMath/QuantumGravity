import QG.Scalar.Scattering.Collision.Generators.CollisionLocalClosure
import QG.Scalar.Scattering.Collision.Generators.LiftCoreClosure
import Mathlib.Analysis.Normed.Operator.Extend

/-! Uniform band bounds produce bounded self-adjoint collision perturbations. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition Spectral

variable {c : Constants} {x : Realized c} {p : Packets x} {M : BlockLaw}

private theorem dense_core_inclusion :
    DenseRange ((collisionCoreSubmodule x).subtype : collisionCoreSubmodule x → x.H.E) :=
  (dense_collisionCore x).denseRange_val

/-- The norm bound on the form holds for arbitrary finite counts in a
fixed lab-energy band. -/
def CollisionLiftBandBound (p : Packets x) (M : BlockLaw) (D C : ℝ) : Prop :=
  ∀ u v : collisionCoreSubmodule x, boundedEnergy x D u → boundedEnergy x D v →
    ‖collisionCoreElement p M u v‖ ≤ C * ‖u‖ * ‖v‖

theorem collisionLiftCoreOperator_cut_commute (hs : SymmetricBlocks M)
    (hi : CollisionLiftIntegrable p M) (hb : CollisionLiftCountBound p M)
    (D : ℝ) (u : collisionCoreSubmodule x) :
    collisionLiftCoreOperator hs hi hb (energyCutCore D u) =
      x.F.energy.P (Iic D) (collisionLiftCoreOperator hs hi hb u) := by
  apply (dense_core_inclusion (x := x)).eq_of_inner_right ℂ
  intro v
  calc
    _ = collisionCoreElement p M (energyCutCore D u) v :=
      collisionLiftCoreOperator_inner hs hi hb _ _
    _ = collisionCoreElement p M u (energyCutCore D v) :=
      collisionCoreElement_energyCut p M D u v
    _ = ⟪(energyCutCore D v : x.H.E), collisionLiftCoreOperator hs hi hb u⟫_ℂ :=
      (collisionLiftCoreOperator_inner hs hi hb _ _).symm
    _ = _ := by
      rw [energyCutCore_coe, ← ContinuousLinearMap.adjoint_inner_right,
        (x.F.energy.symm _ measurableSet_Iic).adjoint_eq]
      rfl

theorem collisionCoreCut_norm_le (D : ℝ) (v : collisionCoreSubmodule x) :
    ‖energyCutCore D v‖ ≤ ‖v‖ := by
  change ‖(energyCutCore D v : x.H.E)‖ ≤ ‖(v : x.H.E)‖
  rw [energyCutCore_coe]
  exact (Recognition.fromSpectral x.F.energy).toEvents.contract measurableSet_Iic v

private def energyCutLinear (D : ℝ) : collisionCoreSubmodule x →ₗ[ℂ] collisionCoreSubmodule x where
  toFun := energyCutCore D
  map_add' := fun u v => Subtype.ext (by
    simp only [energyCutCore_coe, Submodule.coe_add, map_add])
  map_smul' := fun a u => Subtype.ext (by
    simp only [energyCutCore_coe, Submodule.coe_smul, map_smul, RingHom.id_apply])

private def collisionBandLinear (hs : SymmetricBlocks M)
    (hi : CollisionLiftIntegrable p M) (hb : CollisionLiftCountBound p M) (D : ℝ) :
    collisionCoreSubmodule x →ₗ[ℂ] x.H.E :=
  (collisionLiftCoreOperator hs hi hb).toFun.comp (energyCutLinear D)

private theorem collisionBandLinear_apply (hs : SymmetricBlocks M)
    (hi : CollisionLiftIntegrable p M) (hb : CollisionLiftCountBound p M) (D : ℝ)
    (u : collisionCoreSubmodule x) :
    collisionBandLinear hs hi hb D u = collisionLiftCoreOperator hs hi hb (energyCutCore D u) := rfl

private theorem collisionBandLinear_bound (hs : SymmetricBlocks M)
    (hi : CollisionLiftIntegrable p M) (hb : CollisionLiftCountBound p M)
    {D C : ℝ} (hC : 0 ≤ C) (h : CollisionLiftBandBound p M D C) (u : collisionCoreSubmodule x) :
    ‖collisionBandLinear hs hi hb D u‖ ≤ C * ‖(u : x.H.E)‖ := by
  rw [collisionBandLinear_apply]
  apply rieszCoreOperator_norm_le dense_core_inclusion _ _ _ _ (mul_nonneg hC (norm_nonneg _))
  intro v
  change ‖collisionCoreElement p M (energyCutCore D u) v‖ ≤ C * ‖u‖ * ‖v‖
  have hfix : energyCutCore D (energyCutCore D u) = energyCutCore D u :=
    Subtype.ext ((energyCutCore_coe D _).trans (energyCutCore_mem D u))
  have he := collisionCoreElement_energyCut p M D (energyCutCore D u) v
  rw [hfix] at he
  rw [he]
  calc
    _ ≤ C * ‖energyCutCore D u‖ * ‖energyCutCore D v‖ :=
      h _ _ (energyCutCore_mem D u) (energyCutCore_mem D v)
    _ ≤ _ := by gcongr <;> exact collisionCoreCut_norm_le D _

/-- Bounded extension of the ordinary lift after the energy cut. -/
def collisionBandOperator (hs : SymmetricBlocks M)
    (hi : CollisionLiftIntegrable p M) (hb : CollisionLiftCountBound p M) (D : ℝ) : Op x.H :=
  (collisionBandLinear hs hi hb D).extendOfNorm (collisionCoreSubmodule x).subtype

theorem collisionBandOperator_apply_core (hs : SymmetricBlocks M)
    (hi : CollisionLiftIntegrable p M) (hb : CollisionLiftCountBound p M) {D C : ℝ}
    (hC : 0 ≤ C) (h : CollisionLiftBandBound p M D C) (u : collisionCoreSubmodule x) :
    collisionBandOperator hs hi hb D u = collisionLiftCoreOperator hs hi hb (energyCutCore D u) :=
  (LinearMap.extendOfNorm_eq dense_core_inclusion
    ⟨C, collisionBandLinear_bound hs hi hb hC h⟩ u).trans (collisionBandLinear_apply hs hi hb D u)

theorem collisionBandOperator_selfAdjoint (hs : SymmetricBlocks M)
    (hi : CollisionLiftIntegrable p M) (hb : CollisionLiftCountBound p M) {D C : ℝ}
    (hC : 0 ≤ C) (h : CollisionLiftBandBound p M D C) :
    IsSelfAdjoint (collisionBandOperator hs hi hb D) := by
  let B := collisionBandOperator hs hi hb D
  let T := collisionLiftCoreOperator hs hi hb
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  change B.adjoint = B
  apply DFunLike.coe_injective
  apply Continuous.ext_on (dense_collisionCore x) B.adjoint.continuous B.continuous
  intro u hu
  apply (dense_core_inclusion (x := x)).eq_of_inner_right ℂ
  intro v
  let u' : collisionCoreSubmodule x := ⟨u, hu⟩
  change ⟪(v : x.H.E), B.adjoint u'⟫_ℂ = ⟪(v : x.H.E), B u'⟫_ℂ
  rw [B.adjoint_inner_right, collisionBandOperator_apply_core hs hi hb hC h v,
    collisionBandOperator_apply_core hs hi hb hC h u']
  calc
    ⟪T (energyCutCore D v), (u' : x.H.E)⟫_ℂ =
        ⟪(energyCutCore D v : x.H.E), T u'⟫_ℂ :=
      collisionLiftCoreOperator_symmetric hs hi hb _ _
    _ = ⟪(v : x.H.E), T (energyCutCore D u')⟫_ℂ := by
      rw [energyCutCore_coe, collisionLiftCoreOperator_cut_commute,
        ← ContinuousLinearMap.adjoint_inner_right, (x.F.energy.symm _ measurableSet_Iic).adjoint_eq]

end QG.Scalar.Scattering
