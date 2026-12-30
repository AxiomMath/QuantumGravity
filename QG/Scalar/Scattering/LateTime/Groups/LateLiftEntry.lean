import QG.Scalar.Scattering.LateTime.Groups.LateConservingSlot
import QG.Scalar.Scattering.LowerClock.LowerClockSlotEntry

/-! The conserving slot multiplier returns to the canonical lifted form on the cut. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

open private LowerClockSlotBound lowerClock_slotMeasure lowerClock_slotTerm
  lowerClock_slotLeft lowerClock_slotRight lowerClock_slot_coords_quasi
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm
open private lowerClock_cutKernel from QG.Scalar.Scattering.LowerClock.LowerClockSlotBounds
open private lowerClock_rawColumn from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lowerClock_rawColumn_ae from QG.Scalar.Scattering.LowerClock.LowerClockColumnFree
open private lowerClock_cut_raw_left_zero from QG.Scalar.Scattering.LowerClock.LowerClockSlotEntry
open private invariant_cartesian_of_massShell from QG.Scalar.Scattering.Delay.ActiveRadialPairing

/-- Summing the exact conserving slot entries gives the lifted late kernel on the
energy and degree cut. -/
theorem late_lift_entry {c : Constants} {x : Realized c} (p : Packets x) {m l : ℕ}
    (K : KernelRS (2+m) (2+l)) (ϑ : Cutoff) (w t B : ℝ) (n L : ℕ) {C : ℝ}
    (hK : ∀ i j, LowerClockSlotBound p (lowerClock_cutKernel (gateActiveCap c B n) K) n i j C)
    (u v : x.H.E) :
    let P := LowerClock.cut x B L
    let M := lowerClock_cutKernel (gateActiveCap c B n) K
    (RadialForms.coefficient (2+m) (2+l) n : ℂ) *
      (∑ a : Spins n, ∑ i, ∑ j, ⟪P v,lateSlot p M ϑ w a i j (hK i j) t (P u)⟫_ℂ) =
      RadialForms.lifted x (RadialForms.entry p (lateKernel c ϑ w t K)) n (P u) (P v) := by
  intro P M
  rw [RadialForms.lifted]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  let μ := lowerClock_slotMeasure p m l n
  let F (k : Shell n) : Sector (2+m) := spectator x (P u) k a
  let G (k : Shell n) : Sector (2+l) := spectator x (P v) k a
  let U (i : Spins (2+m)) := lowerClock_rawColumn ϑ m n a i (P u)
  let V (j : Spins (2+l)) := lowerClock_rawColumn ϑ l n a j (P v)
  let q (i : Spins (2+m)) (j : Spins (2+l)) :=
    lowerClock_slotTerm c (lateKernel c ϑ w t M) i j (U i) (V j)
  have hslot (i : Spins (2+m)) (j : Spins (2+l)) :
      Integrable (q i j) μ ∧
        ⟪P v,lateSlot p M ϑ w a i j (hK i j) t (P u)⟫_ℂ = ∫ z, q i j z ∂μ :=
    lateSlot_entry p M ϑ w a i j (hK i j) t (P u) (P v)
  have hsum : Integrable (fun z => ∑ i, ∑ j, q i j z) μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hslot i j).1
  have hμ := p.coarea (2+m) (2+l) (by omega) (by omega)
  let := conservation_sigmaFinite hμ
  have hc := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Shell n)))
    (ν := p.measure (2+m) (2+l))).ae hμ.1
  obtain ⟨hL, hR⟩ := lowerClock_slot_coords_quasi p m l n
  have he : (fun z => ∑ i, ∑ j, q i j z) =ᵐ[μ]
      fun z => contraction (lateKernel c ϑ w t K) (F z.1) (G z.1) z.2 := by
    filter_upwards [hc, lowerClock_cut_raw_left_zero p m l n L B u a,
      ae_all_iff.mpr (fun i => hL.ae (lowerClock_rawColumn_ae ϑ m n a i (P u))),
      ae_all_iff.mpr (fun j => hR.ae (lowerClock_rawColumn_ae ϑ l n a j (P v)))]
      with z hz hzero hu hv
    unfold contraction
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hleft := congrFun (invariant_cartesian_of_massShell (c := c) (F z.1) hz.1) i
    have hright := congrFun (invariant_cartesian_of_massShell (c := c) (G z.1) hz.2.1) j
    dsimp only [q, lowerClock_slotTerm]
    rw [hu i, hv j]
    unfold invariant at hleft hright
    unfold lowerClock_slotLeft lowerClock_slotRight
    rw [hleft, hright]
    by_cases hD : (total z.2.1).1 ≤ gateActiveCap c B n
    · simp only [lateKernel, M, lowerClock_cutKernel, hD, ite_true]
    · have hf : F z.1 z.2.1 = 0 := hzero (lt_of_not_ge hD)
      simp [hf]
  simp only [fun i j => (hslot i j).2]
  change (∑ i, ∑ j, ∫ z, q i j z ∂μ) = ∫ k, RadialForms.entry p
    (lateKernel c ϑ w t K) (F k) (G k)
  simp_rw [← integral_finsetSum _ (fun j _ => (hslot _ j).1)]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hslot i j).1)),
    integral_congr_ae he]
  exact integral_prod _ (hsum.congr he)

end QG.Scalar.Scattering
