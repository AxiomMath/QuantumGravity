import QG.Scalar.Integration.Experiments.RegisteredFieldTail

/-! The marked field tail on the original placed clock blocks. -/

noncomputable section

namespace QG.Scalar.Integration

open Scattering.RadialRegistration (base FieldTail)
open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Scattering Fields
open RegisteredEmission (PolygonCopies)

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

namespace RegisteredClockBlocks

/-- A cut action fixing the active puts supplies the cut action of the
transported level sum, together with the placement displacement. -/
theorem headAction {c : Constants}
    (Z : RegisteredClockBlocks) (V : Unitary completedHilbert completedHilbert)
    (place : FieldCutAction (base c) (unitaryOp (H := (base c).H) V - 1))
    (R : Op (base c).H) (action : FieldCutAction (base c) R)
    (puts : ∀ j ≥ Z.s.floor, ∀ v, R (Z.put j v) = Z.put j v) :
    FieldCutAction (base c) (fieldCutLevelSum (Z.Q V)) := by
  let K := (R - 1).ker
  let : CompleteSpace K := (R - 1).isClosed_ker.completeSpace_coe
  have hFix : R * K.starProjection = K.starProjection := by
    apply ContinuousLinearMap.ext
    intro v
    have h := K.starProjection_apply_mem v
    change R (K.starProjection v) - K.starProjection v = 0 at h
    exact sub_eq_zero.mp h
  have hK : FieldCutAction (base c) K.starProjection := hFix ▸ action.mul K.starProjection
  refine FieldCutAction.levelSum_of_unitary_range (x := base c)
    (Z.Q V) (Z.project V) (Z.apart V) V K hK place ?_
  intro j v
  refine Z.on_Q V (p := fun w : completedHilbert.E => V w ∈ K)
    (by rw [map_zero]; exact K.zero_mem) ?_ v
  intro hj u
  change V (V.symm (Z.put j (Z.cut j u))) ∈ K
  rw [V.apply_symm_apply]
  let z : (base c).H.E := Z.put j (Z.cut j u)
  change R z - z = 0
  exact sub_eq_zero.mpr (puts j hj (Z.cut j u))


end RegisteredClockBlocks

namespace Marked.Opening

variable {c : Constants} {N : ℕ} {τ : ℝ}
    {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table S N} {O : RegisteredReserveInputs (.marked T)}
    (L : Opening O) (H : L.Bounds) (P : PrincipalFactors c)

set_option backward.isDefEq.respectTransparency false in
/-- The actual block puts, placement and polygon grid supply the marked
field tail on the elementary carrier. -/
theorem fieldTail_of_blocks (Z : RegisteredClockBlocks) (hs : ScalarModel.BH.mesh Z.s)
    (place : FieldCutAction (base c) (unitaryOp (H := (base c).H) P.placement.map - 1))
    (R : Op (base c).H) (action : FieldCutAction (base c) R)
    (puts : ∀ j ≥ Z.s.floor, ∀ v, R (Z.put j v) = Z.put j v)
    (count : ∀ v, finiteCount (base c) 2 v → P.placement.map v = v)
    (head : O.Q = Z.Q P.placement.map)
    {C₀ : ℝ} (copies : PolygonCopies L.generators C₀ N)
    (one : Function.Injective copies.s)
    (grid : ∀ q, let u := copies.s q
      u.2.2 ≤ 1/16 ∧ (∃ n : ℤ, u.2.1 = n * weight Z.s u.1) ∧ ∃ m : ℕ, u.2.2 = m * Z.s.ζ u.1)
    (frames : ∀ q, uniformFrames (copies.μ q))
    (poles : ∀ q, (copies.chart q).pole = QG.Scalar.Microscopic.PhysicalPolygonPoles.pole)
    (Q : FactorMap (elementaryBoundary c))
    (low : ∀ v, Q.map (particleCut completedSectors 4 v) = particleCut completedSectors 4 v)
    (free : Canonical.CellFrame.decaysOnFree (base c)
      (unitaryOp (H := (base c).H) Q.map - 1))
    (split : ∀ out, FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c))
      (unitaryOp (H := (base c).H) Q.map)) :
    FieldTail Q P.placement (QG.Scalar.Binding.PrivateBinding.bind T) (L.rotation H P) O.occupied (L.emission H) := by
  have hHead : FieldCutAction (base c) (fieldCutLevelSum O.Q) := by
    rw [head]
    exact Z.headAction P.placement.map place R action puts
  have displacements := L.fieldCutDisplacements H P hHead
  have inverse := L.inverseClockAction H P hHead
  have admitted := copies.onGrid Z.s hs one grid frames poles
  have emission := RegisteredEmission.factorCut_of_admitted L.bank admitted
  refine ⟨L.cover H P, count, RegisteredSplitting.outer_fixes_one Q low, ?_, free, split⟩
  have h₁ := FieldCutEscape.of_displacement emission
  have h₂ := FieldCutEscape.of_displacement displacements.2
  have h₃ := FieldCutEscape.of_displacement inverse
  have h₄ := FieldCutEscape.of_displacement displacements.1
  have h₅ := FieldCutEscape.of_displacement place
  exact (((h₁.trans h₂).trans h₃).trans h₄).trans h₅


end Marked.Opening
end QG.Scalar.Integration
