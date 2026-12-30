import QG.Scalar.Geometry.Radial.Evolution.RadialDirichletRotation
import QG.Scalar.Geometry.Radial.Evolution.RadialStationaryRotation
import QG.Scalar.Geometry.MassVariation.MassRaySelectedLift
import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixStrongRates

/-! Physical rotation in the eight completed order-six auxiliary slots. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry QG.Canonical
open private pureRotation rotation_point from QG.Scalar.Geometry.Radial.Evolution.RadialEquivariance
open private rotation_axis_entry_bound from QG.Scalar.Geometry.Radial.Evolution.RadialDirichletRotation

local notation "Rotation" => (Space3 ≃ₗᵢ[ℝ] Space3)
local notation "StrongAux" => (AuxiliarySlot → ScalarCompletion 6)

/-- Pull back the two scalar slots and apply the forward rotation matrix to
each of the two pulled-back spatial vectors. -/
def strongAuxiliaryRotate (U : Rotation) : StrongAux →L[ℝ] StrongAux :=
  ContinuousLinearMap.pi fun
    | (b, none) => dirichletRotate U 6 ∘L ContinuousLinearMap.proj (b, none)
    | (b, some i) => ∑ j : Axis, (U (axis j)) i •
        (dirichletRotate U 6 ∘L ContinuousLinearMap.proj (b, some j))

@[simp] theorem strongAuxiliaryRotate_scalar (U : Rotation) (u : StrongAux) (b : Bool) :
    strongAuxiliaryRotate U u (b, none) = dirichletRotate U 6 (u (b, none)) := rfl

@[simp] theorem strongAuxiliaryRotate_vector (U : Rotation) (u : StrongAux) (b : Bool) (i : Axis) :
    strongAuxiliaryRotate U u (b, some i) =
      ∑ j : Axis, (U (axis j)) i • dirichletRotate U 6 (u (b, some j)) := by
  change (∑ j : Axis, (U (axis j)) i •
    (dirichletRotate U 6 ∘L ContinuousLinearMap.proj (b, some j))) u = _
  simp

/-- One operator bound holds for all eight strong slots and every orthogonal map. -/
theorem strongAuxiliaryRotate_uniform_opNorm :
    ∃ C ≥ (0 : ℝ), ∀ U : Rotation, ‖strongAuxiliaryRotate U‖ ≤ C := by
  obtain ⟨C, hC, hBound⟩ := dirichletRotate_uniform_opNorm 6
  refine ⟨3 * C, by positivity, fun U => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have hPull (q : AuxiliarySlot) : ‖dirichletRotate U 6 (u q)‖ ≤ C * ‖u‖ :=
    ((dirichletRotate U 6).le_opNorm (u q)).trans
      ((mul_le_mul_of_nonneg_right (hBound U) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm u q) hC))
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
  rintro ⟨b, _ | i⟩
  · rw [strongAuxiliaryRotate_scalar]
    exact (hPull (b, none)).trans (by linarith [mul_nonneg hC (norm_nonneg u)])
  · rw [strongAuxiliaryRotate_vector]
    calc
      _ ≤ ∑ _ : Axis, C * ‖u‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (rotation_axis_entry_bound U j i)).trans
          (hPull (b, some j))
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- The completed action realizes the same physical rotation as the
stationary action. -/
theorem representsStrongAuxiliary_rotate (U : Rotation) {u : StrongAux} {a : Aux}
    (hu : RepresentsStrongAuxiliary u a) :
    RepresentsStrongAuxiliary (strongAuxiliaryRotate U u) (rotatedAux U a) := by
  have hs (b : Bool) (x : Space3) :
      auxiliarySlot (rotatedAux U a) (b, none) x =
        auxiliarySlot a (b, none) (U.symm x) := by
    cases b <;> exact congrArg _ (rotation_point U x)
  have hv (b : Bool) (i : Axis) (x : Space3) :
      auxiliarySlot (rotatedAux U a) (b, some i) x =
        ∑ j : Axis, (U (axis j)) i * auxiliarySlot a (b, some j) (U.symm x) := by
    cases b
    · change (∑ j : Axis, (U (axis j)) i *
        auxiliarySlot a (false, some j) ((pureRotation U).point x)) = _
      rw [rotation_point]
    · change (∑ j : Axis, (U (axis j)) i *
        auxiliarySlot a (true, some j) ((pureRotation U).point x)) = _
      rw [rotation_point]
  rintro ⟨b, _ | i⟩ x
  · rw [strongAuxiliaryRotate_scalar, dirichletValue_rotate, hu, hs]
  · simp only [strongAuxiliaryRotate_vector, map_sum, map_smul, BoundedContinuousFunction.sum_apply,
      BoundedContinuousFunction.smul_apply, smul_eq_mul, dirichletValue_rotate, hv]
    exact Finset.sum_congr rfl fun j _ => congrArg ((U (axis j)) i * ·) (hu (b, some j) (U.symm x))

/-- Strong continuity in the finite product norm, also for varying inputs. -/
theorem continuous_strongAuxiliaryRotate {α : Type*} [TopologicalSpace α]
    (U : α → Rotation) (hU : ∀ i : Axis, Continuous (fun t => U t (axis i)))
    (u : α → StrongAux) (hu : Continuous u) :
    Continuous (fun t => strongAuxiliaryRotate (U t) (u t)) := by
  have hPull (q : AuxiliarySlot) :
      Continuous (fun t => dirichletRotate (U t) 6 (u t q)) :=
    continuous_dirichletRotate 6 U hU _ ((continuous_apply q).comp hu)
  apply continuous_pi
  rintro ⟨b, _ | i⟩
  · simpa only [strongAuxiliaryRotate_scalar] using hPull (b, none)
  · simp only [strongAuxiliaryRotate_vector]
    exact continuous_finsetSum _ fun j _ =>
      ((PiLp.continuous_apply 2 (fun _ : Axis => ℝ) i).comp (hU j)).smul (hPull (b, some j))

@[simp] theorem strongAuxiliaryRotate_refl (u : StrongAux) :
    strongAuxiliaryRotate (LinearIsometryEquiv.refl ℝ Space3) u = u := by
  funext q
  rcases q with ⟨b, _ | i⟩
  · simp
  · rw [strongAuxiliaryRotate_vector]
    simp only [dirichletRotate_refl]
    change (∑ j : Axis, (axis j) i • u (b, some j)) = _
    classical
    have h (j : Axis) : (axis j) i = if j = i then 1 else 0 := by
      by_cases hij : j = i
      · subst j
        simp [axis]
      · simp [axis, hij, Ne.symm hij]
    simp [h, ite_smul]

/-- The rotated representative minus its original representative tends
to zero in the strong order-six auxiliary norm of the phase graph. -/
theorem tendsto_strongAuxiliaryRotate_increment {α : Type*} [TopologicalSpace α] {t₀ : α}
    (U : α → Rotation) (hU : ∀ i : Axis, Continuous (fun t => U t (axis i)))
    (hU₀ : U t₀ = LinearIsometryEquiv.refl ℝ Space3)
    (u : α → StrongAux) (hu : Continuous u) :
    Tendsto (fun t => strongAuxiliaryRotate (U t) (u t) - u t₀) (𝓝 t₀) (𝓝 (0 : StrongAux)) := by
  have hc := (continuous_strongAuxiliaryRotate U hU u hu).sub
    (continuous_const (y := u t₀))
  have ht : ContinuousAt (fun t => strongAuxiliaryRotate (U t) (u t) - u t₀) t₀ :=
    hc.continuousAt
  simpa only [hU₀, strongAuxiliaryRotate_refl, sub_self] using ht.tendsto

/-- The rotated field is the literal affine auxiliary of the strong phase
graph when the increment is measured relative to its entrance lift. -/
theorem phaseSixAuxiliary_rotate (U : Rotation) (p : BH.RegularFlow.Phase)
    {a b : Aux} {u v : StrongAux}
    (hu : RepresentsStrongAuxiliary u a) (hv : RepresentsStrongAuxiliary v b) :
    phaseSixAuxiliary a (p, strongAuxiliaryRotate U v - u) = rotatedAux U b := by
  have hrot := representsStrongAuxiliary_rotate U hv
  have he (q : AuxiliarySlot) :
      auxiliarySlot (phaseSixAuxiliary a (p, strongAuxiliaryRotate U v - u)) q =
        auxiliarySlot (rotatedAux U b) q := by
    funext x
    rw [phaseSixAuxiliary_slot, nativeAuxiliaryIncrement_slot]
    simp only [Pi.add_apply, Pi.sub_apply, map_sub, BoundedContinuousFunction.sub_apply]
    rw [hrot q x, hu q x]
    abel
  exact Prod.ext (Prod.ext (he (false, none)) (funext fun i => he (false, some i)))
    (Prod.ext (he (true, none)) (funext fun i => he (true, some i)))

end QG.Scalar.Geometry.Dirichlet
