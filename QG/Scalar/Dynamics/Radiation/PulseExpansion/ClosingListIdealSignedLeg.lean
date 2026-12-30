import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealSignedLegModes
import QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorSymbol

/-! Restoring the four physical jet coordinates of a signed normalized leg. -/

noncomputable section

open scoped Matrix.Norms.Elementwise

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson
open private signedMomentumJet from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorSymbol
open private legJet phaseDirection from QG.Boson.Symbol.PlaneJet

set_option autoImplicit false

/-- Restore the radial powers of the normalized spatial and momentum jet. -/
def pulseJetScale (r : ℝ) (J : CubicJet) : CubicJet :=
  (J.1, (r : ℂ) • J.2.1, ((r : ℂ)^2) • J.2.2.1, (r : ℂ) • J.2.2.2)

/-- Apply the mode sign to the momentum slot of the normalized tensor leg. -/
def pulseSignedLeg (r : ℝ) (k : Space3) (b : Bool) (v : Fibre) : CubicJet :=
  signedMomentumJet (pulseLegSign b : ℂ) (normalizedLeg r k v)

/-- The signed leg is complex-linear in its amplitude fibre. -/
theorem pulseSignedLeg_smul (r : ℝ) (k : Space3) (b : Bool) (a : ℂ) (v : Fibre) :
    pulseSignedLeg r k b (a • v) = a • pulseSignedLeg r k b v := by
  rw [pulseSignedLeg, map_smul, pulseSignedLeg]
  simp only [signedMomentumJet, Prod.smul_fst, Prod.smul_snd]
  exact congrArg (fun p => ((a • (normalizedLeg r k v).1),
    (a • (normalizedLeg r k v).2.1, (a • (normalizedLeg r k v).2.2.1, p))))
    (smul_comm (pulseLegSign b : ℂ) a (normalizedLeg r k v).2.2.2)

/-- On nonzero momenta the signed normalized legs recover the full physical jet. -/
theorem pulseFourierJet_signed (c : Constants) (z : Label) {k : Space3} (hk : k ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    pulseFourierJet z k =
      (pulseLegScale c k : ℂ) • pulseJetScale r
        (∑ b : Bool, pulseSignedLeg r k b (pulseLegMode (amplitude c.hbar z) k b)) := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  apply Prod.ext
  · apply Matrix.ext
    intro i j
    simp only [pulseFourierJet, pulseJetScale, Fintype.sum_bool, pulseSignedLeg, signedMomentumJet,
      normalizedLeg_apply, legJet, Prod.fst_add, Prod.smul_fst, tensorEntries, Matrix.of_apply,
      Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    rw [pulseFourierSlice_signed c z hk (tt i j), Fintype.sum_bool]
  · apply Prod.ext
    · funext d
      apply Matrix.ext
      intro i j
      simp only [pulseFourierJet, pulseJetScale, Fintype.sum_bool, pulseSignedLeg, signedMomentumJet,
        normalizedLeg_apply, legJet, phaseDirection, Prod.snd_add, Prod.fst_add, Prod.smul_fst,
        Prod.smul_snd, Pi.smul_apply, Pi.add_apply, tensorEntries, Matrix.of_apply, Matrix.smul_apply,
        Matrix.add_apply, smul_eq_mul]
      rw [pulseFourierSlice_signed c z hk (tt i j), Fintype.sum_bool]
      field_simp [hr']
    · apply Prod.ext
      · funext e d
        apply Matrix.ext
        intro i j
        simp only [pulseFourierJet, pulseJetScale, Fintype.sum_bool, pulseSignedLeg, signedMomentumJet,
          normalizedLeg_apply, legJet, phaseDirection, Prod.snd_add, Prod.fst_add, Prod.smul_fst,
          Prod.smul_snd, Pi.smul_apply, Pi.add_apply, tensorEntries, Matrix.of_apply, Matrix.smul_apply,
          Matrix.add_apply, smul_eq_mul]
        rw [pulseFourierSlice_signed c z hk (tt i j), Fintype.sum_bool]
        field_simp [hr']
      · apply Matrix.ext
        intro i j
        simp only [pulseFourierJet, pulseJetScale, Fintype.sum_bool, pulseSignedLeg, signedMomentumJet,
          normalizedLeg_apply, legJet, Prod.snd_add, Prod.smul_snd, tensorEntries, Matrix.of_apply,
          Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        rw [pulseMomentumSlice_signed c z hk (tt i j), Fintype.sum_bool]
        field_simp [hr']

private theorem pulseNormalizedLeg_congr (r : ℝ) (k : Space3) {u v : Fibre}
    (h : ∀ i j, u (tt i j) = v (tt i j)) :
    normalizedLeg r k u = normalizedLeg r k v := by
  have ht : tensorEntries u = tensorEntries v := Matrix.ext h
  simp only [normalizedLeg_apply, legJet, ht]

/-- Normalizing the shifted white tensor leg preserves its signed sum. -/
theorem pulseNormalizedWhiteShift_signed (c : Constants) (f : Amp) {k : Space3}
    (hk : k ≠ 0) (r : ℝ) :
    normalizedLeg r k (white c.hbar (shiftAmp f) k) =
      (Complex.I * ‖k‖ * (pulseLegScale c k : ℂ)) •
        (∑ b : Bool, (pulseLegSign b : ℂ) • normalizedLeg r k (pulseLegMode f k b)) := by
  simp_rw [← map_smul (normalizedLeg r k)]
  rw [← map_sum, ← map_smul]
  apply pulseNormalizedLeg_congr r k
  intro i j
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  exact pulseWhiteShift_tt_signed c f hk i j

end QG.Scalar.Dynamics.Radiation
