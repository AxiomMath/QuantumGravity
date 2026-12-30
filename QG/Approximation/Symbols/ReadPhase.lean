import QG.Approximation.Symbols.LeadingTests
import QG.Approximation.Symbols.Common

/-! Ordered phase coordinates on a shaped resolution. Both canonical slots use the same
real frame. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry

variable {g s a b : ℕ} (P : WeightedAxes)

abbrev WeightedAxes.frameAt (P : WeightedAxes) (g s : ℕ) (θ : Box a b) :=
  P.frame g s (boxParameters θ)

def WeightedAxes.slot (P : WeightedAxes) (θ : Box a b) (i : Slot g s) :=
  i.read P.direction (modeColumns g s P.modes) θ

theorem Slot.fixed (D : Direction) (p : Columns g s) (i : Slot g s) :
    Continuous (fun θ : Box a b => i.read D p θ) := by
  have h := (Slot.read_continuous (a := a) (b := b) D i).comp
    ((continuous_const (y := p)).prodMk continuous_id')
  simp only [Function.comp_def] at h
  exact h

theorem WeightedAxes.slot_continuous (i : Slot g s) :
    Continuous (fun θ : Box a b => P.slot θ i) :=
  i.fixed P.direction (modeColumns g s P.modes)

theorem lift_phase_q (B : Resolution g s) (i : Fin (g+s)) :
    liftLinear B (phaseBasis (.inl i)) = (B.frame i,0) := by
  change liftLabel B _ = _
  simp [liftLabel,phaseBasis,ite_smul]

theorem lift_phase_p (B : Resolution g s) (i : Fin (g+s)) :
    liftLinear B (phaseBasis (.inr i)) = (0,B.frame i) := by
  change liftLabel B _ = _
  simp [liftLabel,phaseBasis,ite_smul]

theorem WeightedAxes.slot_eq (θ : Box a b) (i : Slot g s) :
    liftLinear (P.frameAt g s θ) (phaseBasis i.coord) = P.slot θ i := by
  cases i <;>
    simp only [Slot.coord,lift_phase_q,lift_phase_p,frameAt,frame,ShapeAction.frame_eq,splitFrame,
      Fin.append_left,Fin.append_right,slot,Slot.read,Slot.source,modeColumns,map_zero]

theorem WeightedAxes.phase_sum (θ : Box a b) (x : Phase (g+s)) :
    ∑ i : Slot g s, phaseCoord x i.coord • P.slot θ i = liftLabel (P.frameAt g s θ) x := by
  have h := congrArg (liftLinear (P.frameAt g s θ)) (QG.Geometry.phase_sum x)
  rw [map_sum] at h
  simp only [map_smul] at h
  rw [← Fintype.sum_equiv (Slot.coordinates g s)
    (fun i => phaseCoord x i.coord • P.slot θ i) _ (fun i => by
      change _ = phaseCoord x i.coord • liftLinear (P.frameAt g s θ) (phaseBasis i.coord)
      rw [P.slot_eq])] at h
  exact h

theorem WeightedAxes.part_sum (θ : Box a b) (f : ℂ → ℝ) (z : Variable (g+s) → ℂ) :
    ∑ i : Slot g s, f (z i.coord) • P.slot θ i = part (P.frameAt g s θ) f z := by
  have he (i : Variable (g+s)) : phaseCoord (phasePart f z) i = f (z i) := by cases i <;> rfl
  change _ = liftLabel (P.frameAt g s θ) (phasePart f z)
  simpa only [he] using P.phase_sum θ (phasePart f z)

theorem WeightedAxes.continuous_lift (x : Phase (g+s)) :
    Continuous (fun θ : Box a b => liftLabel (P.frameAt g s θ) x) := by
  simp_rw [← P.phase_sum]
  exact continuous_finsetSum _ fun i _ =>
    (continuous_const (y := phaseCoord x i.coord)).smul (P.slot_continuous (a := a) (b := b) i)

theorem WeightedAxes.act_slot (e : Parity) (θ : Box a b) (i : Slot g s) :
    e.act (P.slot θ i) = e.sign i.field • P.slot θ i := by
  cases i <;> cases e <;>
    simp [slot,Slot.read,Slot.source,ShapeAction.change_tensor,ShapeAction.change_scalar,
      Parity.act,Parity.sign,Parity.changes,Slot.field] <;>
    simp [tensorSlot,scalarSlot,neg_one_smul ℝ]
  exact (neg_one_smul ℝ _).symm

def sameShape (q : Bool) (θ η : Box a b) : Prop :=
  if q then θ.2 = η.2 else θ.1 = η.1

theorem WeightedAxes.same_slot {θ η : Box a b} (i : Slot g s)
    (h : sameShape (scalarField i.field) θ η) :
    P.slot θ i = P.slot η i := by
  cases i <;>
    simp only [slot,Slot.read,Slot.source,ShapeAction.change_tensor,ShapeAction.change_scalar,
      boxParameters,map_zero] <;>
    simp [sameShape,Slot.field,scalarField] at h <;> rw [h]

end QG.Approximation
