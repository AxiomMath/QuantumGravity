import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionComplementInput
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularLabelledFree
import QG.Scalar.Scattering.Shifts.HardShiftSpectatorPhase

/-! The exact free-flight phase of the three physical occupation lists. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Recognition
open private complementPatternEvent collisionComplementAppend collisionComplementAppend_preserving
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionComplementInput
open private forward_energy_add from QG.Scalar.Scattering.Shifts.HardShiftSpectatorPhase

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)

private theorem collisionComplementInput_free_ae {p q : ℕ} {W : Set Space3}
    (I : Finset (Fin q)) (t : ℝ) (v : x.H.E) :
    ∀ᵐ z ∂(trialAnnularMeasure V p q).restrict (complementPatternEvent (p := p) W I), ∀ e,
      movingOrderedWait_collisionComplementInput x.F hV (W := W) I (x.F.free t v) z e =
        forward c.hbar t (freeTotal c.hbar (Fin.append z.1 z.2)).1 *
          movingOrderedWait_collisionComplementInput x.F hV (W := W) I v z e := by
  let A := trialAnnularFockLabelledInput x.F hV p q
  let S := complementPatternEvent (p := p) W I
  let R := LpToLpRestrictCLM _ (EuclideanSpace ℂ (Spins p × Spins q)) ℂ (trialAnnularMeasure V p q) 2 S
  let α : ℂ := Real.sqrt (q.choose I.card : ℝ)
  have hf := (trialAnnularFockLabelledInput_free_ae x hV p q t v).filter_mono
    (ae_mono (Measure.restrict_le_self (s := S)))
  change ∀ᵐ z ∂(trialAnnularMeasure V p q).restrict S, ∀ e,
    (α • R (A (x.F.free t v)) : Lp _ 2 _) z e =
      forward c.hbar t (freeTotal c.hbar (Fin.append z.1 z.2)).1 * (α • R (A v) : Lp _ 2 _) z e
  filter_upwards [Lp.coeFn_smul α (R (A (x.F.free t v))), Lp.coeFn_smul α (R (A v)),
    LpToLpRestrictCLM_coeFn ℂ S (A (x.F.free t v)), LpToLpRestrictCLM_coeFn ℂ S (A v), hf]
    with z ht hv hRt hRv hz e
  rw [ht, hv]
  change (α • R (A (x.F.free t v)) z) e =
    forward c.hbar t (freeTotal c.hbar (Fin.append z.1 z.2)).1 * (α • R (A v) z) e
  have hRt' : R (A (x.F.free t v)) z = A (x.F.free t v) z := hRt
  have hRv' : R (A v) z = A v z := hRv
  rw [hRt', hRv']
  change α * A (x.F.free t v) z e =
    forward c.hbar t (freeTotal c.hbar (Fin.append z.1 z.2)).1 * (α * A v z e)
  have he : A (x.F.free t v) z e =
      forward c.hbar t (freeTotal c.hbar (Fin.append z.1 z.2)).1 * A v z e := hz e
  rw [he, mul_left_comm]

private theorem collisionEnergy_append {p q : ℕ} (k : Shell p) (l : Shell q) :
    (freeTotal c.hbar (Fin.append k l)).1 = (freeTotal c.hbar k).1 + (freeTotal c.hbar l).1 := by
  simp only [freeTotal_time, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- On the original three-list measure the free orbit of the normalized
column multiplies by the three original free factors. -/
theorem movingOrderedWait_collisionCartesianInput_free_ae {h r : ℝ}
    (hSoft : V ⊆ movingOrderedWait_softBand h r) (p b d : ℕ) (t : ℝ) (v : x.H.E) :
    ∀ᵐ z ∂movingOrderedWait_collisionCartesianMeasure V h r p b d, ∀ e,
      movingOrderedWait_collisionCartesianInput x.F hV h r hSoft p b d (x.F.free t v) z e =
        (forward c.hbar t (freeTotal c.hbar z.1).1 *
          (forward c.hbar t (freeTotal c.hbar z.2.1).1 * forward c.hbar t (freeTotal c.hbar z.2.2).1)) *
            movingOrderedWait_collisionCartesianInput x.F hV h r hSoft p b d v z e := by
  let C := collisionComplementAppend p b d
  let hm := collisionComplementAppend_preserving hV h r hSoft p b d
  let A := movingOrderedWait_collisionComplementInput x.F hV
    (W := (movingOrderedWait_softBand h r)ᶜ) (p := p) (trialAnnularPattern b d)
  have hf := hm.quasiMeasurePreserving.ae
    (collisionComplementInput_free_ae x hV (p := p) (W := (movingOrderedWait_softBand h r)ᶜ)
      (trialAnnularPattern b d) t v)
  filter_upwards [Lp.coeFn_compMeasurePreserving (A (x.F.free t v)) hm,
    Lp.coeFn_compMeasurePreserving (A v) hm, hf] with z ht hv he e
  change (Lp.compMeasurePreserving C hm (A (x.F.free t v))) z e =
    _ * (Lp.compMeasurePreserving C hm (A v)) z e
  rw [ht, hv]
  change A (x.F.free t v) (C z) e = _ * A v (C z) e
  rw [he e]
  change forward c.hbar t (freeTotal c.hbar (Fin.append z.1 (trialAnnularAppend b d z.2))).1 * _ = _
  rw [trialAnnularAppend_apply, collisionEnergy_append, collisionEnergy_append,
    forward_energy_add, forward_energy_add]

end QG.Scalar.Fields
