import QG.Scalar.Fields.Transfers.MovingDistinguishedTransferEnergy
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockTransfer

/-! Free-energy transfer of the guarded midpoint contraction, before
choosing the upper and intermediate branches of the ordered trial. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition Scattering
open private MovingDistinguishedGuard.prepare_commutes
  from QG.Scalar.Fields.Transfers.MovingDistinguishedTransferEnergy

variable {H : Hilbert} {d e : ℕ} (S : Sectors H) (h : ℝ)
  (G₁ G₂ : MovingDistinguishedGuard)
  (K : ∀ n, MovingDistinguishedKernel d e n)

private theorem movingDistinguished_guardedCut_wave (G : MovingDistinguishedGuard)
    {d n : ℕ} (b : ℝ) (u : H.E) :
    let E := (S.fock h).energy
    ∀ᵐ p ∂(movingDistinguishedActiveMeasure d).prod (volume.prod (dm n)),
      movingDistinguishedDividedWave G.hard G.soft
        (S.wave (1+(d+n)) (G.prepare S (E.P (Iic b) u))) p =
      if movingDistinguishedEndEnergy h p ≤ b then movingDistinguishedDividedWave G.hard G.soft
        (S.wave (1+(d+n)) (G.prepare S u)) p else 0 := by
  intro E
  rw [← boundedInd E measurableSet_Iic, MovingDistinguishedGuard.prepare_commutes G S h (indBB measurableSet_Iic)]
  filter_upwards [movingDistinguished_end_energy_bounded S h (indBB (s := Iic b) measurableSet_Iic)
    G.hard G.soft (G.prepare S u)] with p hp
  by_cases he : movingDistinguishedEndEnergy h p ≤ b
  · rw [ite_eq_left he]
    simpa only [ind, indicator_of_mem (mem_Iic.mpr he), Pi.one_apply, one_mul] using hp
  · rw [ite_eq_right he]
    simpa only [ind, indicator_of_notMem (show movingDistinguishedEndEnergy h p ∉ Iic b from he),
      zero_mul] using hp

set_option maxHeartbeats 950000 in
/-- A kernel supported on the exact energy-transfer set gives the same
transfer bound on the original Fock operator, after both physical
guards and the sum over unchanged spectator occupations. -/
theorem movingDistinguished_physicalTransferUp (T : Op H) {w : ℝ}
    (hT : ∀ u v, ⟪u,T v⟫_ℂ = movingDistinguishedDividedForm S
      (G₁.prepare S u) (G₂.prepare S v) G₁.hard G₂.hard G₁.soft G₂.soft
        (movingDistinguishedPhysicalTransfer 1 1) K)
    (hK : ∀ n, ∀ᵐ z ∂((movingDistinguishedActiveMeasure d).prod (volume.prod (dm n))).prod
      (movingDistinguishedActiveMeasure e), K n z ≠ 0 →
        movingDistinguishedEndEnergy h z.1 ≤ movingDistinguishedEndEnergy h
          (movingDistinguishedIncoming z) + w) :
    TrialTransferUp (S.fock h).energy T w := by
  intro b
  let E := (S.fock h).energy
  let P := E.P (Iic b)
  let Q := E.P (Iic (b+w))
  ext v : 1
  apply ext_inner_left ℂ
  intro u
  change ⟪u, Q (T (P v))⟫_ℂ = ⟪u, T (P v)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left, (E.symm _ measurableSet_Iic).adjoint_eq, hT, hT]
  unfold movingDistinguishedDividedForm
  apply tsum_congr
  intro n
  let μ := movingDistinguishedActiveMeasure d
  let ν := movingDistinguishedActiveMeasure e
  let q := movingDistinguishedPhysicalTransfer (d := d) (e := e) 1 1
  let U (u : H.E) := movingDistinguishedDividedWave G₁.hard G₁.soft (S.wave (1+(d+n)) (G₁.prepare S u))
  let V (v : H.E) := movingDistinguishedDividedWave G₂.hard G₂.soft (S.wave (1+(e+n)) (G₂.prepare S v))
  let Vf (p : MovingDistinguishedActive e × (Space3 × Modes n)) :=
    if movingDistinguishedEndEnergy h p ≤ b then V v p else 0
  have hV : movingDistinguishedTransfer ν q (K n) (V (P v)) =ᵐ[μ.prod (volume.prod (dm n))]
      movingDistinguishedTransfer ν q (K n) Vf :=
    movingDistinguishedTransfer_congr μ ν (dm n) (movingDistinguishedPhysicalTransfer_measurable 1 1)
      (K n) (movingDistinguished_guardedCut_wave S h G₂ b v)
  change (∫ p, conj (U (Q u) p) * movingDistinguishedTransfer ν q (K n) (V (P v)) p
      ∂μ.prod (volume.prod (dm n))) =
    ∫ p, conj (U u p) * movingDistinguishedTransfer ν q (K n) (V (P v)) p
      ∂μ.prod (volume.prod (dm n))
  apply integral_congr_ae
  filter_upwards [movingDistinguished_guardedCut_wave (d := d) (n := n) S h G₁ (b+w) u,
    hV, Measure.ae_ae_of_ae_prod (hK n)] with p hu hv hk
  change U (Q u) p = (if movingDistinguishedEndEnergy h p ≤ b+w then U u p else 0) at hu
  rw [hu, hv]
  by_cases hp : movingDistinguishedEndEnergy h p ≤ b+w
  · rw [ite_eq_left hp]
  · have ht : movingDistinguishedTransfer ν q (K n) Vf p = 0 := by
      unfold movingDistinguishedTransfer
      calc
        _ = ∫ _ : MovingDistinguishedActive e, (0 : ℂ) ∂ν := by
          apply integral_congr_ae
          filter_upwards [hk] with a ha
          by_cases hzero : K n (p,a) = 0
          · rw [hzero, zero_mul]
          · have he : ¬ movingDistinguishedEndEnergy h (movingDistinguishedIncoming (p,a)) ≤ b := by
              intro hIn
              exact hp ((ha hzero).trans (add_le_add_left hIn w))
            change K n (p,a) * Vf (movingDistinguishedIncoming (p,a)) = 0
            simp only [Vf, ite_eq_right he, mul_zero]
        _ = 0 := integral_zero _ _
    rw [ht, mul_zero, mul_zero]

/-- Both physical guards retain the scaled annular transfer width on the
original Fock measure. Bounds on the two soft lists suffice. -/
theorem movingDistinguished_physicalAnnulus_transfer (hh : 0 ≤ h) (T : Op H)
    (hT : ∀ u v, ⟪u,T v⟫_ℂ = movingDistinguishedDividedForm S
      (G₁.prepare S u) (G₂.prepare S v) G₁.hard G₂.hard G₁.soft G₂.soft
        (movingDistinguishedPhysicalTransfer 1 1) K) {A B : ℝ}
    (hK : ∀ n, ∀ᵐ z ∂((movingDistinguishedActiveMeasure d).prod (volume.prod (dm n))).prod
      (movingDistinguishedActiveMeasure e), K n z ≠ 0 →
        movingDistinguishedSoftRadius z.1.1 ≤ A ∧ movingDistinguishedSoftRadius z.2 ≤ B) :
    TrialTransferUp (S.fock h).energy T (2*h*(A+B)) := by
  refine movingDistinguished_physicalTransferUp S h G₁ G₂ K T hT fun n => ?_
  filter_upwards [hK n] with z hz hne
  have hW := movingDistinguished_end_energy_annular hh z (hz hne).1 (hz hne).2
  linarith only [(abs_le.mp hW).2]

end QG.Scalar.Fields
