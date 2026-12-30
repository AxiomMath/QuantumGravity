import QG.Scalar.Scattering.Delay.FieldDelayStar
import QG.Scalar.Scattering.LowerClock.FieldCompression

/-! Transport of the masked quartic on a single occupation before the piece cut. -/

noncomputable section
open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical RadialDelay LogMass

open private fieldDelayColumn fieldDelayColumns fieldDelayColumn_apply
  fieldDelayColumn_forward fieldDelayColumn_dual from QG.Scalar.Scattering.Delay.FieldDelayStarColumns
open private originalActiveCutQuartic originalPairWeightedMarginals originalActiveCutQuartic_raw
  from QG.Scalar.Scattering.Delay.DelayStarForms
open private activeCutQuartic_apply from QG.Scalar.Scattering.Delay.DelayStarQuartic
open private lowerClock_cutKernel lowerClock_pairSlot_bound
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotBounds
open private LowerClockSlotAbsoluteBound lowerClock_slotBound_of_absolute lowerClock_slotForm
  lowerClock_slotForm_apply from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm
open private delaySlot_integral from QG.Scalar.Scattering.Delay.FieldDelayStar
open private delay_selected_count from QG.Scalar.Scattering.Delay.DelayQuarticEntry

variable {c : Constants} {x : Realized c}
set_option autoImplicit false
set_option maxHeartbeats 850000

private theorem fieldForm_delayRawQuartic (p : Packets x) (A : CollisionData)
    (ϑ : Cutoff) (W : Windows) (D : ℝ) (n : ℕ) (out : Bool) :
    FieldForm x out (fun u v => originalActiveCutQuartic p A D n
      (fieldDelayColumns ϑ W n false u) (fieldDelayColumns ϑ W n false v)) := by
  let K := pairKernel A c false
  let hK := measurable_pairKernel A c false
  let hW := originalPairWeightedMarginals p A D
  let C (i j : Spins 2) := Real.sqrt ((hW i j).choose) * Real.sqrt ((hW i j).choose_spec.choose)
  have hC (i j : Spins 2) :
      LowerClockSlotAbsoluteBound p (m := 0) (l := 0) (lowerClock_cutKernel D K) n i j (C i j) :=
    lowerClock_pairSlot_bound p K hK D n i j (hW i j).choose_spec.choose_spec
  let Q (i j : Spins 2) :=
    lowerClock_slotForm p (m := 0) (l := 0) (lowerClock_cutKernel D K) n i j
      (lowerClock_slotBound_of_absolute p (m := 0) (l := 0) _ n i j (hC i j))
  let R := fun b i => fieldDelayColumn x ϑ W (n := n) b i false
  have h : FieldForm x out (fun u v => ∑ b : Spins n, ∑ i : Spins 2, ∑ j : Spins 2,
      Q i j (R b i u) (R b j v)) := by
    apply FieldForm.sum
    intro b _
    apply FieldForm.sum
    intro i _
    apply FieldForm.sum
    intro j _
    exact fieldForm_slot p (m := 0) (l := 0) (n := n) _ i j (hC i j)
      (fieldDelayColumn_forward x ϑ W b i false out) (fieldDelayColumn_dual x ϑ W b j false out)
  refine (FieldForm.mul (RadialForms.coefficient 2 2 n : ℂ) h).congr fun u v => ?_
  rw [originalActiveCutQuartic, activeCutQuartic_apply]
  congr 1
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only [Q, R]
  rw [lowerClock_slotForm_apply, delaySlot_integral, fieldDelayColumn_apply, fieldDelayColumn_apply]

private def delayOccupation (x : Realized c) (n : ℕ) : Op x.H :=
  x.F.number.P {((n : ℕ) : ℝ)}

private theorem delayOccupation_adjoint (x : Realized c) (n : ℕ) :
    (delayOccupation x n).adjoint = delayOccupation x n :=
  x.F.number.symm _ (measurableSet_singleton _)

private theorem delayOccupation_idempotent (x : Realized c) (n : ℕ) (v : x.H.E) :
    delayOccupation x n (delayOccupation x n v) = delayOccupation x n v := by
  rw [delayOccupation, ← mul_apply_eq_comp,
    ← x.F.number.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _), inter_self]

private theorem fieldDelayOccupation (x : Realized c) (n : ℕ) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (delayOccupation x n) := by
  classical
  apply fieldFamilies_diagonal
  intro m
  refine ⟨fun _ => if m = n then 1 else 0, fun v => ?_⟩
  filter_upwards [x.F.count {((n : ℕ) : ℝ)} (measurableSet_singleton _) m v] with q hq
  change x.F.wave m (x.F.number.P {((n : ℕ) : ℝ)} v) q = _
  rw [hq]
  by_cases h : m = n
  · subst m
    simp
  · have he : (m : ℝ) ≠ n := by exact_mod_cast h
    simp [h, he]

private theorem delayCompression_hasOccupation (D : ℝ) (n : ℕ) (v : x.H.E) :
    delayOccupation x n (collisionCompressionCut x D n (delayOccupation x n v)) =
      collisionCompressionCut x D n (delayOccupation x n v) := by
  let u := collisionCompressionCut x D n (delayOccupation x n v)
  apply wave_extensionality x.F
  intro m
  have h := x.F.count {((n : ℕ) : ℝ)} (measurableSet_singleton _) m u
  by_cases hm : m = n
  · subst m
    filter_upwards [h] with z hz
    change x.F.wave n (x.F.number.P {(n : ℝ)} u) z = x.F.wave n u z
    simpa only [mem_singleton_iff, ite_true] using hz
  · have hne : (m : ℝ) ≠ n := by exact_mod_cast hm
    filter_upwards [h, delay_selected_count D _ (delayOccupation_idempotent x n v) m hm]
      with z hz hv
    change x.F.wave m (x.F.number.P {(n : ℝ)} u) z = x.F.wave m u z
    rw [hz]
    simpa only [mem_singleton_iff, hne, ite_false, Pi.zero_apply] using hv.symm

private theorem delayCompression_idempotent (D : ℝ) (n : ℕ) (v : x.H.E) :
    collisionCompressionCut x D n (collisionCompressionCut x D n v) =
      collisionCompressionCut x D n v :=
  collisionCompressionCut_fixed (compressionInput_energy D n v) (compressionInput_count D n v)

private theorem fieldDelayFixedQuartic (p : Packets x) (A : CollisionData)
    (ϑ : Cutoff) (W : Windows) (D : ℝ) (n : ℕ) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (delayOccupation x (2+n) * delayMaskedQuartic p A W (2+n) D * delayOccupation x (2+n)) := by
  let N := delayOccupation x (2+n)
  let C := collisionCompressionCut x D (2+n)
  let J := C * N
  have hJ : FieldAction out (fieldFamilies x) (fieldFamilies x) J :=
    (fieldFamilies_compression x D (2+n) out).mul (fieldDelayOccupation x (2+n) out)
  have hJa : FieldAction out (fieldFamilies x) (fieldFamilies x) J.adjoint := by
    dsimp only [J]
    rw [show (C * N).adjoint = N.adjoint * C.adjoint from adjoint_comp _ _,
      show N.adjoint = N from delayOccupation_adjoint x (2+n),
      show C.adjoint = C from (collisionCompressionCut_selfAdjoint x D (2+n)).adjoint_eq]
    exact (fieldDelayOccupation x (2+n) out).mul (fieldFamilies_compression x D (2+n) out)
  refine ((fieldForm_delayRawQuartic p A ϑ W D n out).cut hJ hJa).action fun u v => ?_
  let K := delayMaskedQuartic p A W (2+n) D
  have hu : boundedEnergy x D (J u) := compressionInput_energy D (2+n) (N u)
  have hNu : delayOccupation x (2+n) (J u) = J u := delayCompression_hasOccupation D (2+n) u
  have he : ⟪N v, K (N u)⟫_ℂ = ⟪J v, K (J u)⟫_ℂ := by
    dsimp only [K]
    rw [delayMaskedQuartic_inner, delayMaskedQuartic_inner]
    change liftElement p _ _ (C (N u)) (C (N v)) = liftElement p _ _ (C (C (N u))) (C (C (N v)))
    rw [delayCompression_idempotent, delayCompression_idempotent]
  change ⟪v, (N * K * N) u⟫_ℂ = _
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ← N.adjoint_inner_left,
    show N.adjoint = N from delayOccupation_adjoint x (2+n), he]
  rw [show K = delayMaskedQuartic p A W (2+n) D from rfl,
    (delayMaskedQuartic_entry p A W n D (J u) (J v) (Or.inl ⟨hu, hNu⟩)).2]
  exact (originalActiveCutQuartic_raw p A W n (J u) (J v) hu).symm

end QG.Scalar.Scattering
