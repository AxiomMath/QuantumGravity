import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionEnergyCharts

/-! The sharp free-energy projection in the original three-list column. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Recognition
open private complementPatternEvent collisionComplementAppend collisionComplementAppend_preserving
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionComplementInput
open private collisionEnergy_append from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionCartesianFree
open private collisionEnergySupported collisionCartesianEnergy collisionActiveEnergy
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionEnergyCharts
open private ae_trialAnnularAppend trialAnnularInput_ae_all
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularFockInput

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)

private theorem collisionAnnularLabelled_energy_ae (p q : ℕ) (D : ℝ) (v : x.H.E) :
    ∀ᵐ z ∂trialAnnularMeasure V p q,
      trialAnnularFockLabelledInput x.F hV p q (x.F.energy.P (Iic D) v) z =
        if (freeTotal c.hbar (Fin.append z.1 z.2)).1 ≤ D then
          trialAnnularFockLabelledInput x.F hV p q v z else 0 := by
  let Q := x.F.energy.P (Iic D)
  have he := fock_energy_bounded_wave x.F (indBB (measurableSet_Iic (a := D))) (p+q) v
  rw [boundedInd _ measurableSet_Iic] at he
  have hAE := ae_trialAnnularAppend hV p q he
  simp only [trialAnnularFockLabelledInput_apply]
  filter_upwards [trialAnnularInput_ae_all (V := V) x.F p q (Q v),
    trialAnnularInput_ae_all (V := V) x.F p q v, hAE] with z h₁ h₂ hz
  ext e
  change x.F.wave (p+q) (Q v) (Fin.append z.1 z.2) =
    ind (Iic D) (freeTotal c.hbar (Fin.append z.1 z.2)).1 •
      x.F.wave (p+q) v (Fin.append z.1 z.2) at hz
  by_cases hD : (freeTotal c.hbar (Fin.append z.1 z.2)).1 ≤ D
  · rw [ite_eq_left hD, h₁ e, h₂ e]
    simp [trialAnnularRestrict, hz, ind, indicator_of_mem (show (freeTotal c.hbar (Fin.append z.1 z.2)).1 ∈ Iic D from hD)]
  · rw [ite_eq_right hD, h₁ e]
    simp [trialAnnularRestrict, hz, ind, indicator_of_notMem (show (freeTotal c.hbar (Fin.append z.1 z.2)).1 ∉ Iic D from hD)]

private theorem collisionComplementInput_energy_ae {p q : ℕ} {W : Set Space3}
    (I : Finset (Fin q)) (D : ℝ) (v : x.H.E) :
    ∀ᵐ z ∂(trialAnnularMeasure V p q).restrict (complementPatternEvent (p := p) W I),
      movingOrderedWait_collisionComplementInput x.F hV (W := W) I (x.F.energy.P (Iic D) v) z =
        if (freeTotal c.hbar (Fin.append z.1 z.2)).1 ≤ D then
          movingOrderedWait_collisionComplementInput x.F hV (W := W) I v z else 0 := by
  let A := trialAnnularFockLabelledInput x.F hV p q
  let S := complementPatternEvent (p := p) W I
  let R := LpToLpRestrictCLM _ (EuclideanSpace ℂ (Spins p × Spins q)) ℂ (trialAnnularMeasure V p q) 2 S
  let α : ℂ := Real.sqrt (q.choose I.card : ℝ)
  let v' := x.F.energy.P (Iic D) v
  have hf := (collisionAnnularLabelled_energy_ae x hV p q D v).filter_mono
    (ae_mono (Measure.restrict_le_self (s := S)))
  change ∀ᵐ z ∂(trialAnnularMeasure V p q).restrict S,
    (α • R (A v') : Lp _ 2 _) z =
      if (freeTotal c.hbar (Fin.append z.1 z.2)).1 ≤ D then (α • R (A v) : Lp _ 2 _) z else 0
  filter_upwards [Lp.coeFn_smul α (R (A v')), Lp.coeFn_smul α (R (A v)),
    LpToLpRestrictCLM_coeFn ℂ S (A v'), LpToLpRestrictCLM_coeFn ℂ S (A v), hf]
    with z ht hv hRt hRv hz
  rw [ht, hv, Pi.smul_apply, Pi.smul_apply]
  change R (A v') z = A v' z at hRt
  change R (A v) z = A v z at hRv
  rw [hRt, hRv, hz]
  split_ifs <;> first | rfl | exact smul_zero _

private theorem collisionCartesianInput_energy_ae {h r : ℝ}
    (hSoft : V ⊆ movingOrderedWait_softBand h r) (p b d : ℕ) (D : ℝ) (v : x.H.E) :
    ∀ᵐ z ∂movingOrderedWait_collisionCartesianMeasure V h r p b d,
      movingOrderedWait_collisionCartesianInput x.F hV h r hSoft p b d (x.F.energy.P (Iic D) v) z =
        if collisionCartesianEnergy c z ≤ D then
          movingOrderedWait_collisionCartesianInput x.F hV h r hSoft p b d v z else 0 := by
  let C := collisionComplementAppend p b d
  let hm := collisionComplementAppend_preserving hV h r hSoft p b d
  let A := movingOrderedWait_collisionComplementInput x.F hV
    (W := (movingOrderedWait_softBand h r)ᶜ) (p := p) (trialAnnularPattern b d)
  have hf := hm.quasiMeasurePreserving.ae
    (collisionComplementInput_energy_ae x hV (p := p) (W := (movingOrderedWait_softBand h r)ᶜ)
      (trialAnnularPattern b d) D v)
  filter_upwards [Lp.coeFn_compMeasurePreserving (A (x.F.energy.P (Iic D) v)) hm,
    Lp.coeFn_compMeasurePreserving (A v) hm, hf] with z ht hv he
  change (Lp.compMeasurePreserving C hm (A (x.F.energy.P (Iic D) v))) z = _
  rw [ht]
  change A (x.F.energy.P (Iic D) v) (C z) =
    if collisionCartesianEnergy c z ≤ D then (Lp.compMeasurePreserving C hm (A v)) z else 0
  rw [hv, he]
  change (if (freeTotal c.hbar (Fin.append z.1 (trialAnnularAppend b d z.2))).1 ≤ D
    then A v (C z) else 0) = _
  rw [trialAnnularAppend_apply, collisionEnergy_append, collisionEnergy_append, ← add_assoc]
  rfl

private theorem collisionCartesianInput_support {h r : ℝ}
    (hSoft : V ⊆ movingOrderedWait_softBand h r) (p b d : ℕ) (D : ℝ) (v : x.H.E) :
    collisionEnergySupported (collisionCartesianEnergy c) D
      (movingOrderedWait_collisionCartesianInput x.F hV h r hSoft p b d (x.F.energy.P (Iic D) v)) := by
  filter_upwards [collisionCartesianInput_energy_ae x hV hSoft p b d D v] with z hz hD
  exact hz.trans (ite_eq_right hD.not_ge)

private theorem collisionCartesianInput_adjoint_support {h r : ℝ}
    (hSoft : V ⊆ movingOrderedWait_softBand h r) (p b d : ℕ) (D : ℝ)
    (u : CollisionCartesianL2 V h r p b d) (hu : collisionEnergySupported (collisionCartesianEnergy c) D u) :
    x.F.energy.P (Iic D) ((movingOrderedWait_collisionCartesianInput x.F hV h r hSoft p b d).adjoint u) =
      (movingOrderedWait_collisionCartesianInput x.F hV h r hSoft p b d).adjoint u := by
  let A := movingOrderedWait_collisionCartesianInput x.F hV h r hSoft p b d
  let Q := x.F.energy.P (Iic D)
  have hQ : Q.adjoint = Q := x.F.energy.symm _ measurableSet_Iic
  apply ext_inner_left ℂ
  intro w
  change ⟪w, Q (A.adjoint u)⟫_ℂ = ⟪w, A.adjoint u⟫_ℂ
  rw [show ⟪w, Q (A.adjoint u)⟫_ℂ = ⟪Q w, A.adjoint u⟫_ℂ from
    by simpa only [hQ] using Q.adjoint_inner_right w (A.adjoint u),
    A.adjoint_inner_right, A.adjoint_inner_right, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [collisionCartesianInput_energy_ae x hV hSoft p b d D w, hu] with z hz hzero
  change A (Q w) z = (if collisionCartesianEnergy c z ≤ D then A w z else 0) at hz
  by_cases hD : collisionCartesianEnergy c z ≤ D
  · rw [hz, ite_eq_left hD]
  · rw [hzero (lt_of_not_ge hD), inner_zero_right, inner_zero_right]

end QG.Scalar.Fields
