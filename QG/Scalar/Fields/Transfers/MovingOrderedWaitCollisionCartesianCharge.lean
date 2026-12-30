import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionCartesianFree

/-! The original joint-charge cuts in the measured three-list column. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Recognition
open private complementPatternEvent collisionComplementAppend collisionComplementAppend_preserving
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionComplementInput
open private ae_trialAnnularAppend trialAnnularInput_ae_all
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularFockInput

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)

private theorem collisionAnnularLabelled_charge_ae (p q : ℕ) {D : Set Four}
    (hD : MeasurableSet D) (v : x.H.E) :
    ∀ᵐ z ∂trialAnnularMeasure V p q,
      trialAnnularFockLabelledInput x.F hV p q (x.F.charge.P D v) z =
        if freeTotal c.hbar (Fin.append z.1 z.2) ∈ D then
          trialAnnularFockLabelledInput x.F hV p q v z else 0 := by
  let Q := x.F.charge.P D
  have hAE := ae_trialAnnularAppend hV p q (x.F.particles D hD (p+q) v)
  simp only [trialAnnularFockLabelledInput_apply]
  filter_upwards [trialAnnularInput_ae_all (V := V) x.F p q (Q v),
    trialAnnularInput_ae_all (V := V) x.F p q v, hAE] with z h₁ h₂ hz
  ext e
  change x.F.wave (p+q) (Q v) (Fin.append z.1 z.2) = _ at hz
  by_cases h : freeTotal c.hbar (Fin.append z.1 z.2) ∈ D
  · rw [ite_eq_left h, h₁ e, h₂ e]
    simp [trialAnnularRestrict, hz, h]
  · rw [ite_eq_right h, h₁ e]
    simp [trialAnnularRestrict, hz, h]

private theorem collisionComplementInput_charge_ae {p q : ℕ} {W : Set Space3}
    (I : Finset (Fin q)) {D : Set Four} (hD : MeasurableSet D) (v : x.H.E) :
    ∀ᵐ z ∂(trialAnnularMeasure V p q).restrict (complementPatternEvent (p := p) W I),
      movingOrderedWait_collisionComplementInput x.F hV (W := W) I (x.F.charge.P D v) z =
        if freeTotal c.hbar (Fin.append z.1 z.2) ∈ D then
          movingOrderedWait_collisionComplementInput x.F hV (W := W) I v z else 0 := by
  let A := trialAnnularFockLabelledInput x.F hV p q
  let S := complementPatternEvent (p := p) W I
  let R := LpToLpRestrictCLM _ (EuclideanSpace ℂ (Spins p × Spins q)) ℂ (trialAnnularMeasure V p q) 2 S
  let α : ℂ := Real.sqrt (q.choose I.card : ℝ)
  let v' := x.F.charge.P D v
  have hf := (collisionAnnularLabelled_charge_ae x hV p q hD v).filter_mono
    (ae_mono (Measure.restrict_le_self (s := S)))
  change ∀ᵐ z ∂(trialAnnularMeasure V p q).restrict S,
    (α • R (A v') : Lp _ 2 _) z =
      if freeTotal c.hbar (Fin.append z.1 z.2) ∈ D then (α • R (A v) : Lp _ 2 _) z else 0
  filter_upwards [Lp.coeFn_smul α (R (A v')), Lp.coeFn_smul α (R (A v)),
    LpToLpRestrictCLM_coeFn ℂ S (A v'), LpToLpRestrictCLM_coeFn ℂ S (A v), hf]
    with z ht hv hRt hRv hz
  rw [ht, hv, Pi.smul_apply, Pi.smul_apply]
  change R (A v') z = A v' z at hRt
  change R (A v) z = A v z at hRv
  rw [hRt, hRv, hz]
  split_ifs <;> first | rfl | exact smul_zero _

/-- The physical charge expressed on the three original momentum lists. -/
private def collisionCartesianCharge (c : Constants) {p b d : ℕ}
    (z : Shell p × (Shell b × Shell d)) : Four :=
  freeTotal c.hbar (Fin.append z.1 (Fin.append z.2.1 z.2.2))

private theorem collisionCartesianInput_charge_ae {h r : ℝ}
    (hSoft : V ⊆ movingOrderedWait_softBand h r) (p b d : ℕ) {D : Set Four}
    (hD : MeasurableSet D) (v : x.H.E) :
    ∀ᵐ z ∂movingOrderedWait_collisionCartesianMeasure V h r p b d,
      movingOrderedWait_collisionCartesianInput x.F hV h r hSoft p b d (x.F.charge.P D v) z =
        if collisionCartesianCharge c z ∈ D then
          movingOrderedWait_collisionCartesianInput x.F hV h r hSoft p b d v z else 0 := by
  let C := collisionComplementAppend p b d
  let hm := collisionComplementAppend_preserving hV h r hSoft p b d
  let A := movingOrderedWait_collisionComplementInput x.F hV
    (W := (movingOrderedWait_softBand h r)ᶜ) (p := p) (trialAnnularPattern b d)
  have hf := hm.quasiMeasurePreserving.ae
    (collisionComplementInput_charge_ae x hV (p := p) (W := (movingOrderedWait_softBand h r)ᶜ)
      (trialAnnularPattern b d) hD v)
  filter_upwards [Lp.coeFn_compMeasurePreserving (A (x.F.charge.P D v)) hm,
    Lp.coeFn_compMeasurePreserving (A v) hm, hf] with z ht hv he
  change (Lp.compMeasurePreserving C hm (A (x.F.charge.P D v))) z = _
  rw [ht]
  change A (x.F.charge.P D v) (C z) =
    if collisionCartesianCharge c z ∈ D then (Lp.compMeasurePreserving C hm (A v)) z else 0
  rw [hv, he]
  change (if freeTotal c.hbar (Fin.append z.1 (trialAnnularAppend b d z.2)) ∈ D then
    A v (C z) else 0) = if collisionCartesianCharge c z ∈ D then A v (C z) else 0
  rw [trialAnnularAppend_apply]
  rfl

end QG.Scalar.Fields
