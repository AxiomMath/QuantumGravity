import QG.Scalar.Geometry.Radial.Regularity.RadialStrongAuxiliaryRotation
import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixImplicit
import QG.Scalar.Geometry.MassVariation.MassRayEntrancePhysicalGerm

/-! Local physical uniqueness for rotated order-six stationary endpoints. -/

noncomputable section

open Filter Metric Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow
open QG.ScalarModel.BH (units)

local notation "Rotation" => (Space3 ≃ₗᵢ[ℝ] Space3)
local notation "StrongAux" => (AuxiliarySlot → ScalarCompletion 6)

set_option synthInstance.maxSize 2048

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem stationary_weak_zero {y : Amp} {b : Aux}
    (hb : Energy.Stationary units y 0 b) (hy : SmoothEnergy y) :
    ∀ v, QG.ScalarModel.variation v → weakVariation units y b v = 0 := by
  intro v hv
  obtain ⟨w, rfl⟩ := exists_testAux hv
  exact stationary_compact_weak_zero hb hy w hv

/-- One strong neighborhood at a physical entrance works for every smooth
scalar input and stationary endpoint in the phase graph. Any continuous
family of rotations through the identity fixes such an endpoint locally
if each rotation fixes the scalar data. -/
theorem continuationCentre_phaseSix_nearby_rotations_fix
    (A : Canonical.BH.Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C) :
    ∃ d > (0 : ℝ), ∀ {y : Amp} {b : Aux} {p : Phase} {v : StrongAux},
      (p, v) ∈ ball (0 : StrongPhaseSixParameter) d →
      SmoothEnergy y → ScalarOnly y → coordinates 6 (A.y t) + p = coordinates 6 y →
      phaseSixAuxiliary (A.a t) (p, v) = b → Energy.Stationary units y 0 b →
      ∀ {α : Type} [TopologicalSpace α] {r₀ : α} (U : α → Rotation),
        (∀ i : Axis, Continuous (fun r => U r (axis i))) →
        U r₀ = LinearIsometryEquiv.refl ℝ Space3 →
        (∀ r x, position y sc ((U r).symm x) = position y sc x) →
        (∀ r x, velocity y sc ((U r).symm x) = velocity y sc x) →
        ∀ᶠ r in 𝓝 r₀, rotatedAux (U r) b = b := by
  obtain ⟨Z, _, _, hZ⟩ := continuationCentre_phaseSixStationaryGraph A t hC 1 one_ne_zero
  obtain ⟨d, hd, hGraph⟩ := Metric.eventually_nhds_iff.mp hZ
  obtain ⟨u, hu⟩ := continuation_centre_auxiliary_dirichletValue A t
  refine ⟨d, hd, fun {y b p v} hnear hy hScalar hCoord hb hStat
    {α} _ {r₀} U hU hU₀ hPosition hVelocity => ?_⟩
  have hBase : Z p = v := by
    apply (hGraph hnear y hy hCoord).mpr
    rw [hb]
    exact stationary_weak_zero hStat hy
  have hv (q : AuxiliarySlot) (x : Space3) :
      dirichletValue 4 ((u + v) q) x = auxiliarySlot b q x := by
    rw [← hb, phaseSixAuxiliary_slot, nativeAuxiliaryIncrement_slot]
    simp only [Pi.add_apply, map_add, BoundedContinuousFunction.add_apply, hu]
  let w (r : α) : StrongAux := strongAuxiliaryRotate (U r) (u + v) - u
  have hw : Continuous w :=
    (continuous_strongAuxiliaryRotate U hU _ continuous_const).sub continuous_const
  have hw₀ : w r₀ = v := by
    simp [w, hU₀, add_sub_cancel_left]
  have hStay : ∀ᶠ r in 𝓝 r₀, (p, w r) ∈ ball (0 : StrongPhaseSixParameter) d := by
    have hCont : Continuous (fun r => (p, w r)) := continuous_const.prodMk hw
    apply hCont.continuousAt.eventually
    have hMem : ∀ᶠ z in 𝓝 (p, v), z ∈ ball (0 : StrongPhaseSixParameter) d :=
      isOpen_ball.mem_nhds hnear
    simpa only [hw₀] using hMem
  filter_upwards [hStay] with r hr
  have hrRep : phaseSixAuxiliary (A.a t) (p, w r) = rotatedAux (U r) b :=
    phaseSixAuxiliary_rotate (U r) p hu hv
  have hrStat : Energy.Stationary units y 0 (rotatedAux (U r) b) :=
    stationary_rotated_aux (U r) hScalar hy (hPosition r) (hVelocity r) hStat
  have hrUnique : Z p = w r := by
    apply (hGraph hr y hy hCoord).mpr
    rw [hrRep]
    exact stationary_weak_zero hrStat hy
  rw [← hrRep, ← hrUnique, hBase, hb]

end QG.Scalar.Geometry.Dirichlet
