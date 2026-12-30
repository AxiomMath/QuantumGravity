import QG.Scalar.Fields.Slices.ADMFramePrincipal

/-! Exact lower-order correction when changing the spatial derivative frame. -/

noncomputable section

open Matrix Set
open scoped Matrix ContDiff

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.Gauge (d4_mul d4_sum)

/-- Framing is linear on every fiber. -/
def admFrameMap (R : Mat3) : ADMFirstOrderState →ₗ[ℝ] ADMWaveSlot → ℝ where
  toFun := admFrameState R
  map_add' U Z := by
    funext j
    rcases j with _ | (_ | j)
    · rfl
    · rfl
    · exact congrFun (mulVec_add R U.2.1 Z.2.1) j
  map_smul' r U := by
    funext j
    rcases j with _ | (_ | j)
    · rfl
    · rfl
    · exact congrFun (mulVec_smul R r U.2.1) j

@[simp]
theorem admFrameMap_apply (R : Mat3) (U : ADMFirstOrderState) :
    admFrameMap R U = admFrameState R U := rfl

def admFrameStateD (R : Four → Mat3) (U : Four → ADMFirstOrderState) (i : Index) (p : Four) :
    ADMWaveSlot → ℝ :=
  fun j => d4 (fun q => admFrameState (R q) (U q) j) i p

/-- Coefficient derivative acting on the original gradient, with zero value and normal slots. -/
def admFrameDerivative (R : Four → Mat3) (i : Index) (p : Four) (U : ADMFirstOrderState) :
    ADMWaveSlot → ℝ
  | some (some j) => ∑ k, d4 (fun q => R q j k) i p * U.2.1 k
  | _ => 0

theorem admFrameStateD_eq {R : Four → Mat3} {U : Four → ADMFirstOrderState} {p : Four}
    (hR : ∀ j k, DifferentiableAt ℝ (fun q => R q j k) p)
    (hU : ∀ j, DifferentiableAt ℝ (fun q => (U q).2.1 j) p) (i : Index) :
    admFrameStateD R U i p =
      admFrameState (R p) (admWaveStateD U i p) + admFrameDerivative R i p (U p) := by
  funext j
  rcases j with _ | (_ | j)
  · simp [admFrameStateD, admFrameState, admWaveStateD, admFrameDerivative]
  · simp [admFrameStateD, admFrameState, admWaveStateD, admFrameDerivative]
  · change d4 (fun q => ∑ k, R q j k * (U q).2.1 k) i p =
      (∑ k, R p j k * d4 (fun q => (U q).2.1 k) i p) +
        ∑ k, d4 (fun q => R q j k) i p * (U p).2.1 k
    rw [d4_sum (f := fun k q => R q j k * (U q).2.1 k) _
      (fun k _ => (hR j k).mul (hU k)) i]
    have hd (k : Axis) := d4_mul (hR j k) (hU k) i
    simp_rw [hd]
    rw [Finset.sum_add_distrib, add_comm]

/-- The original first-order equation in the real symmetric coordinates.
All additional terms multiply the state by derivatives of the frame. -/
theorem admFrameState_equation {h : Mat3} {R : Four → Mat3} {U : Four → ADMFirstOrderState}
    {p : Four} (hR : (R p)ᵀ * R p = h⁻¹)
    (hRd : ∀ j k, DifferentiableAt ℝ (fun q => R q j k) p)
    (hU : ∀ j, DifferentiableAt ℝ (fun q => (U q).2.1 j) p)
    (N : ℝ) (V : Axis → ℝ) (B : ADMFirstOrderState)
    (hEq : admWaveStateD U 0 p + ∑ k : Axis, admWaveSymbol h N V (fun j => axis k j)
      (admWaveStateD U k.succ p) = B) :
    let A := fun k : Axis => admFramePrincipal (R p) N V (fun j => axis k j)
    admFrameStateD R U 0 p + (∑ k : Axis, A k *ᵥ admFrameStateD R U k.succ p) =
      admFrameState (R p) B + admFrameDerivative R 0 p (U p) +
        ∑ k : Axis, A k *ᵥ admFrameDerivative R k.succ p (U p) := by
  intro A
  have hA (k : Axis) (Z : ADMFirstOrderState) :=
    admFramePrincipal_intertwines hR N V (fun j => axis k j) Z
  have hEq' := congrArg (admFrameMap (R p)) hEq
  rw [map_add, map_sum] at hEq'
  simp only [admFrameMap_apply] at hEq'
  simp_rw [admFrameStateD_eq hRd hU, mulVec_add]
  simp only [Finset.sum_add_distrib]
  have h' : (∑ k : Axis, A k *ᵥ admFrameState (R p) (admWaveStateD U k.succ p)) =
    ∑ k : Axis, admFrameState (R p)
      (admWaveSymbol h N V (fun j => axis k j) (admWaveStateD U k.succ p)) :=
    Finset.sum_congr rfl fun k _ => hA k _
  rw [h']
  rw [← hEq']
  abel

/-- An invertible spatial frame recovers the original normal and gradient state. -/
def admUnframeState (R : Mat3) (z : ADMWaveSlot → ℝ) : ADMFirstOrderState :=
  (z (some none), R⁻¹ *ᵥ fun j => z (some (some j)), z none)

theorem admUnframeState_frame {R : Mat3} (hR : IsUnit R.det) (U : ADMFirstOrderState) :
    admUnframeState R (admFrameState R U) = U := by
  simp [admUnframeState, admFrameState, mulVec_mulVec, Matrix.nonsing_inv_mul _ hR]

theorem admFrameState_unframe {R : Mat3} (hR : IsUnit R.det) (z : ADMWaveSlot → ℝ) :
    admFrameState R (admUnframeState R z) = z := by
  funext j
  rcases j with _ | (_ | j)
  · rfl
  · rfl
  · simp [admUnframeState, admFrameState, mulVec_mulVec, Matrix.mul_nonsing_inv _ hR]


/-- If the framed equation holds, unframing recovers the complete original first-order equation. -/
theorem admFrameState_equation_iff {h : Mat3} {R : Four → Mat3} {U : Four → ADMFirstOrderState}
    {p : Four} (hR : (R p)ᵀ * R p = h⁻¹) (hu : IsUnit (R p).det)
    (hRd : ∀ j k, DifferentiableAt ℝ (fun q => R q j k) p)
    (hU : ∀ j, DifferentiableAt ℝ (fun q => (U q).2.1 j) p)
    (N : ℝ) (V : Axis → ℝ) (B : ADMFirstOrderState) :
    let A := fun k : Axis => admFramePrincipal (R p) N V (fun j => axis k j)
    (admFrameStateD R U 0 p + (∑ k : Axis, A k *ᵥ admFrameStateD R U k.succ p) =
      admFrameState (R p) B + admFrameDerivative R 0 p (U p) +
        ∑ k : Axis, A k *ᵥ admFrameDerivative R k.succ p (U p)) ↔
    admWaveStateD U 0 p + ∑ k : Axis, admWaveSymbol h N V (fun j => axis k j)
      (admWaveStateD U k.succ p) = B := by
  intro A
  refine ⟨?_, admFrameState_equation hR hRd hU N V B⟩
  intro hFrame
  let lhs := admWaveStateD U 0 p + ∑ k : Axis, admWaveSymbol h N V (fun j => axis k j)
    (admWaveStateD U k.succ p)
  have he := admFrameState_equation hR hRd hU N V lhs rfl
  dsimp only at he
  have hCancel : admFrameState (R p) lhs = admFrameState (R p) B :=
    add_right_cancel (add_right_cancel (he.symm.trans hFrame))
  simpa only [admUnframeState_frame hu] using congrArg (admUnframeState (R p)) hCancel

end QG.Scalar.Fields
