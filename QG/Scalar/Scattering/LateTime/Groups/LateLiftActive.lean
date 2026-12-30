import QG.Scalar.Scattering.LowerClock.LowerClockSlotEntry

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical Canonical.LogMass

open private LowerClockSlotBound lowerClock_slotForm from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm
open private lowerClock_cutKernel from QG.Scalar.Scattering.LowerClock.LowerClockSlotBounds
open private lowerClock_rawColumn lowerClock_conjugateColumn
  from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lowerClock_rawColumn_ae lowerClock_pvColumn_ae lowerClock_free_zero
  from QG.Scalar.Scattering.LowerClock.LowerClockColumnFree
open private lowerClock_slotGenerator lowerClock_slotGenerator_free_inner
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotLimit
open private lowerClock_cutSlotForm_entry lowerClock_cut_raw_left_zero lowerClock_cut_raw_right_zero
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotEntry

set_option maxHeartbeats 1500000 in
theorem late_lift_active {c : Constants} {x : Realized c} (p : Packets x) {m l : ℕ}
    (K : KernelRS (2+m) (2+l)) (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w))
    (B : ℝ) (n L : ℕ) {C : ℝ}
    (hK : ∀ i j, LowerClockSlotBound p (lowerClock_cutKernel (gateActiveCap c B n) K) n i j C)
    (u v : x.H.E) :
    let P := LowerClock.cut x B L
    let M := lowerClock_cutKernel (gateActiveCap c B n) K
    (RadialForms.coefficient (2+m) (2+l) n : ℂ) *
      (∑ a : Spins n, ∑ i, ∑ j, ⟪P v,lowerClock_slotGenerator p M ϑ w a i j (hK i j) (P u)⟫_ℂ) =
      RadialForms.lifted x (RadialForms.active p ϑ (some w) K) n (P u) (P v) := by
  intro P M
  rw [RadialForms.lifted]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hslot (i j) :
      ⟪P v,lowerClock_slotGenerator p M ϑ w a i j (hK i j) (P u)⟫_ℂ =
      (lowerClock_slotForm p M n i j (hK i j)
        (lowerClock_rawColumn ϑ m n a i (P u)) (lowerClock_conjugateColumn ϑ w l n a j 0 (P v)) -
       lowerClock_slotForm p M n i j (hK i j)
        (lowerClock_conjugateColumn ϑ w m n a i 0 (P u)) (lowerClock_rawColumn ϑ l n a j (P v))) / 4 := by
    simpa only [delayFreeConjugate_apply, neg_zero, lowerClock_free_zero, one_apply_eq_self] using
      lowerClock_slotGenerator_free_inner p M ϑ hw a i j (hK i j) 0 (P u) (P v)
  simp only [hslot, ← Finset.sum_div, Finset.sum_sub_distrib, RadialForms.active]
  let D := gateActiveCap c B n
  have hleft := lowerClock_cutSlotForm_entry p K D
    (fun k => spectator x (P u) k a) (fun k => transform ϑ (some w) (spectator x (P v) k a))
    (fun i => lowerClock_rawColumn ϑ m n a i (P u))
    (fun j => lowerClock_conjugateColumn ϑ w l n a j 0 (P v)) (fun _ _ => C) hK
    (fun i => lowerClock_rawColumn_ae ϑ m n a i (P u))
    (fun j => lowerClock_pvColumn_ae ϑ hw l n a j (P v))
    ((lowerClock_cut_raw_left_zero p m l n L B u a).mono fun _ h hD => Or.inl (h hD))
  have hright := lowerClock_cutSlotForm_entry p K D
    (fun k => transform ϑ (some w) (spectator x (P u) k a)) (fun k => spectator x (P v) k a)
    (fun i => lowerClock_conjugateColumn ϑ w m n a i 0 (P u))
    (fun j => lowerClock_rawColumn ϑ l n a j (P v)) (fun _ _ => C) hK
    (fun i => lowerClock_pvColumn_ae ϑ hw m n a i (P u))
    (fun j => lowerClock_rawColumn_ae ϑ l n a j (P v))
    ((lowerClock_cut_raw_right_zero p m l n L B v a).mono fun _ h hD => Or.inr (h hD))
  let := conservation_sigmaFinite (p.coarea (2+m) (2+l) (by omega) (by omega))
  rw [hleft.2, hright.2, integral_div]
  simp only [RadialForms.entry]
  rw [integral_sub hleft.1.integral_prod_left hright.1.integral_prod_left]

end QG.Scalar.Scattering
