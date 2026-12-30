import QG.Scalar.Scattering.Products.FieldClockForm

/-! Transport by a full spectator lift, with either a raw column on each
side or the two principal-value insertions of the lower counterterm. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Canonical Recognition LogMass

open private lowerClock_rawColumn lowerClock_conjugateColumn
  from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lowerClock_rawColumn_ae lowerClock_pvColumn_ae
  from QG.Scalar.Scattering.LowerClock.LowerClockColumnFree
open private LowerClockSlotAbsoluteBound lowerClock_slotBound_of_absolute
  lowerClock_slotForm lowerClock_slotMeasure from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm
open private lowerClock_cutKernel from QG.Scalar.Scattering.LowerClock.LowerClockSlotBounds
open private lowerClock_cutSlotForm_entry lowerClock_cut_raw_left_zero lowerClock_cut_raw_right_zero
  lowerClock_cut_adjoint from QG.Scalar.Scattering.LowerClock.LowerClockSlotEntry

variable {c : Constants} {x : Realized c} {m l : ℕ}

theorem fieldForm_bare (p : Packets x) (ϑ : Cutoff) (K : KernelRS (2+m) (2+l)) (n : ℕ)
    (D : ℝ) (C : Spins (2+m) → Spins (2+l) → ℝ)
    (hC : ∀ i j, LowerClockSlotAbsoluteBound p (lowerClock_cutKernel D K) n i j (C i j))
    (P : Op x.H) (out : Bool) (hP : FieldAction out (fieldFamilies x) (fieldFamilies x) P)
    (hP' : P.adjoint = P)
    (hz : ∀ u (a : Spins n), ∀ᵐ z ∂lowerClock_slotMeasure p m l n, D < (total z.2.1).1 →
      spectator x (P u) z.1 a z.2.1 = (0 : Spins (2+m) → ℂ)) :
    FieldForm x out (fun u v => RadialForms.lifted x (RadialForms.entry p K) n (P u) (P v)) := by
  unfold RadialForms.lifted
  apply FieldForm.mul
  apply FieldForm.sum
  intro a _
  let H := fun i j => lowerClock_slotBound_of_absolute p _ _ i j (hC i j)
  let Q := fun i j => lowerClock_slotForm p (lowerClock_cutKernel D K) n i j (H i j)
  let U := fun i => lowerClock_rawColumn (x := x) ϑ m n a i
  let V := fun j => lowerClock_rawColumn (x := x) ϑ l n a j
  have h : FieldForm x out (fun u v => ∑ i, ∑ j, Q i j (U i u) (V j v)) := by
    apply FieldForm.sum
    intro i _
    apply FieldForm.sum
    exact fun j _ => fieldForm_slot p _ i j (hC i j) (fieldRawForward x ϑ a i out)
      (fieldRawDual x ϑ a j out)
  refine (h.cut hP (by rwa [hP'])).congr fun u v => ?_
  exact (lowerClock_cutSlotForm_entry p K D
    (fun k => spectator x (P u) k a) (fun k => spectator x (P v) k a)
    (fun i => U i (P u)) (fun j => V j (P v)) C H
    (fun i => lowerClock_rawColumn_ae ϑ m n a i _)
    (fun j => lowerClock_rawColumn_ae ϑ l n a j _)
    ((hz u a).mono fun _ h hD => Or.inl (h hD))).2

set_option maxHeartbeats 900000 in
theorem fieldForm_active (p : Packets x) (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w))
    (K : KernelRS (2+m) (2+l)) (B : ℝ) (n N : ℕ)
    (C : Spins (2+m) → Spins (2+l) → ℝ)
    (hC : ∀ i j, LowerClockSlotAbsoluteBound p
      (lowerClock_cutKernel (gateActiveCap c B n) K) n i j (C i j)) (out : Bool) :
    FieldForm x out (fun u v => RadialForms.lifted x (RadialForms.active p ϑ (some w) K) n
      (LowerClock.cut x B N u) (LowerClock.cut x B N v)) := by
  unfold RadialForms.lifted
  apply FieldForm.mul
  apply FieldForm.sum
  intro a _
  let P := LowerClock.cut x B N
  let D := gateActiveCap c B n
  let H := fun i j => lowerClock_slotBound_of_absolute p _ _ i j (hC i j)
  let Q := fun i j => lowerClock_slotForm p (lowerClock_cutKernel D K) n i j (H i j)
  let U := fun i => lowerClock_rawColumn (x := x) ϑ m n a i
  let V := fun j => lowerClock_rawColumn (x := x) ϑ l n a j
  let U' := fun i => lowerClock_conjugateColumn (x := x) ϑ w m n a i 0
  let V' := fun j => lowerClock_conjugateColumn (x := x) ϑ w l n a j 0
  have h₁ : FieldForm x out (fun u v => ∑ i, ∑ j, Q i j (U i u) (V' j v)) := by
    apply FieldForm.sum
    intro i _
    apply FieldForm.sum
    exact fun j _ => fieldForm_slot p _ i j (hC i j) (fieldRawForward x ϑ a i out)
      (fieldPVDual x ϑ hw a j out)
  have h₂ : FieldForm x out (fun u v => ∑ i, ∑ j, Q i j (U' i u) (V j v)) := by
    apply FieldForm.sum
    intro i _
    apply FieldForm.sum
    exact fun j _ => fieldForm_slot p _ i j (hC i j) (fieldPVForward x ϑ hw a i out)
      (fieldRawDual x ϑ a j out)
  have hP := fieldFamilies_cut x B N out
  refine ((FieldForm.mul (1/4) (h₁.sub h₂)).cut hP
    (by rwa [lowerClock_cut_adjoint])).congr fun u v => ?_
  have hL := lowerClock_cutSlotForm_entry p K D
    (fun k => spectator x (P u) k a) (fun k => transform ϑ (some w) (spectator x (P v) k a))
    (fun i => U i (P u)) (fun j => V' j (P v)) C H
    (fun i => lowerClock_rawColumn_ae ϑ m n a i _)
    (fun j => lowerClock_pvColumn_ae ϑ hw l n a j _)
    ((lowerClock_cut_raw_left_zero p m l n N B u a).mono fun _ h hD => Or.inl (h hD))
  have hR := lowerClock_cutSlotForm_entry p K D
    (fun k => transform ϑ (some w) (spectator x (P u) k a)) (fun k => spectator x (P v) k a)
    (fun i => U' i (P u)) (fun j => V j (P v)) C H
    (fun i => lowerClock_pvColumn_ae ϑ hw m n a i _)
    (fun j => lowerClock_rawColumn_ae ϑ l n a j _)
    ((lowerClock_cut_raw_right_zero p m l n N B v a).mono fun _ h hD => Or.inr (h hD))
  let := conservation_sigmaFinite (p.coarea (2+m) (2+l) (by omega) (by omega))
  dsimp only [Q, P, RadialForms.active]
  rw [hL.2, hR.2, integral_div]
  simp only [RadialForms.entry]
  rw [integral_sub hL.1.integral_prod_left hR.1.integral_prod_left]
  ring

end QG.Scalar.Scattering
