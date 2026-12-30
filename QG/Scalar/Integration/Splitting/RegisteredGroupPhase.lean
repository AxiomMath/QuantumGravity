import QG.Scalar.Integration.Splitting.RegisteredGroupFlight
import QG.Scalar.Integration.Splitting.RegisteredGroupCoherent

/-! A positive block phase separates on the two labelled factors. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {a b k : ℕ} {c : Constants} {π : SignedPhasePartition k}
    {ρ : SignedPhasePartition a} {e : Fin (a+b) ≃ Fin k}

private theorem groupSpin_separate
    (h : ∀ (q : Shell a) (z : Shell b), signedPhaseEnergy c π (Fin.append q z ∘ e.symm) =
      signedPhaseEnergy c ρ q + ‖(freeTotal c.hbar z).2‖)
    {f : SpinWave k} {u : SpinWave a} {v : SpinWave b}
    (hf : ∀ᵐ z ∂(volume : Measure (Shell a)).prod (volume : Measure (Shell b)),
      f (groupAppend e z) = u z.1 * v z.2) (t : ℝ) :
    ∀ᵐ z ∂(volume : Measure (Shell a)).prod (volume : Measure (Shell b)),
      fieldPacketPhase volume c measurable_id π t f (groupAppend e z) =
      fieldPacketPhase volume c measurable_id ρ t u z.1 *
        fieldPacketPhase volume c measurable_id {(Finset.univ, false)} t v z.2 := by
  let θ : SignedPhasePartition b := {(Finset.univ, false)}
  have he (z : Shell a × Shell b) : signedPhaseFactor c π t (groupAppend e z) =
      signedPhaseFactor c ρ t z.1 * signedPhaseFactor c θ t z.2 := by
    have hθ : signedPhaseEnergy c θ z.2 = ‖(freeTotal c.hbar z.2).2‖ := by
      simp only [θ, signedPhaseEnergy, Finset.sum_singleton, Bool.false_eq_true, ite_false,
        one_mul, freeTotal_space]
    rw [signedPhaseFactor, signedPhaseFactor, signedPhaseFactor, hθ,
      groupAppend_apply, h, mul_add, cis, cis, cis, ← Complex.exp_add,
      Complex.ofReal_add, mul_add]
  filter_upwards [hf, (groupAppend_preserving e).quasiMeasurePreserving.ae
    (fieldPacketPhase_ae volume c measurable_id π t f),
    Measure.quasiMeasurePreserving_fst.ae (fieldPacketPhase_ae volume c measurable_id ρ t u),
    Measure.quasiMeasurePreserving_snd.ae (fieldPacketPhase_ae volume c measurable_id θ t v)]
      with z hz hp hu hv
  rw [hp, hu, hv, id_eq, he, hz]
  exact mul_mul_mul_comm _ _ _ _

theorem groupSpin_phase
    (h : ∀ (q : Shell a) (z : Shell b), signedPhaseEnergy c π (Fin.append q z ∘ e.symm) =
      signedPhaseEnergy c ρ q + ‖(freeTotal c.hbar z).2‖)
    (i : Spins k) {f : SpinWave k} {u : SpinWave a} {v : SpinWave b}
    (hf : ∀ᵐ z ∂(volume : Measure (Shell a)).prod (volume : Measure (Shell b)),
      f (groupAppend e z) = u z.1 * v z.2)
    {r : ℕ} (hr : a ≤ r) (t : ℝ) :
    fieldMultiply completedSectors r b
      ((spinCoord completedSectors a (i ∘ e ∘ Fin.castAdd b)).adjoint
        (fieldPacketPhase volume c measurable_id ρ t u))
      (fieldFlight (base c) t ((spinCoord completedSectors b (i ∘ e ∘ Fin.natAdd a)).adjoint v)) =
    (Real.sqrt ((a+b).choose a) : ℂ) • (spinCoord completedSectors k i).adjoint
      (fieldPacketPhase volume c measurable_id π t f) := by
  rw [← groupSpin_flight]
  exact groupSpin_join completedSectors e i (groupSpin_separate h hf t)
    (orderedLow_mono completedSectors hr (groupSpin_low _ _)) (groupSpin_low _ _)

end QG.Scalar.Integration.RegisteredSplitting
