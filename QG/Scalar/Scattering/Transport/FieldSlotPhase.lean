import QG.Scalar.Scattering.LowerClock.LowerClockSlotForm
import QG.Scalar.Scattering.PhaseSpace.Spectator
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSignedPhaseSector
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorPhase

/-! The signed phase on Cartesian slot columns and its exact cancellation on a conserving row. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Recognition

open private LowerClockCartesianL2 from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private LowerClockCartesian lowerClock_cartesianMeasure
  from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn
open private LowerClockSlotBound lowerClock_slotForm lowerClock_slotForm_apply
  lowerClock_slot_coords_quasi lowerClock_slotTerm lowerClock_slotMeasure lowerClock_slotLeft
  lowerClock_slotRight from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm

private theorem fieldSlotPhase_argument_measurable (c : Constants) {m n : ℕ}
    (π : SignedPhasePartition (2+m+n)) (t : ℝ) :
    Measurable (fun z : LowerClockCartesian m n =>
      -(t / c.hbar) * signedPhaseEnergy c π (Fin.append z.2 z.1)) :=
  measurable_const.mul ((signedPhaseEnergy_continuous c π).measurable.comp
    ((fin_append_volume_preserving (V := Space3) (2+m) n).measurable.comp measurable_swap))

/-- Multiply an active Cartesian column by the signed phase on active
legs followed by its unchanged spectator legs. -/
def fieldSlotPhase (c : Constants) {m n : ℕ} (π : SignedPhasePartition (2+m+n)) (t : ℝ) :
    LowerClockCartesianL2 m n ≃ₗᵢ[ℂ] LowerClockCartesianL2 m n :=
  trialPhaseIsometry (lowerClock_cartesianMeasure m n) (fieldSlotPhase_argument_measurable c π t)

theorem fieldSlotPhase_ae (c : Constants) {m n : ℕ} (π : SignedPhasePartition (2+m+n))
    (t : ℝ) (u : LowerClockCartesianL2 m n) :
    (fieldSlotPhase c (m := m) (n := n) π t u : LowerClockCartesian m n → ℂ)
      =ᵐ[lowerClock_cartesianMeasure m n] fun z =>
        signedPhaseFactor c π t (Fin.append z.2 z.1) * u z :=
  trialPhaseIsometry_ae (lowerClock_cartesianMeasure m n) (fieldSlotPhase_argument_measurable c π t) u

variable {c : Constants} {x : Realized c}

/-- Equal signed energies on the conservation surface make the two phase
multipliers cancel in the Cartesian slot form. -/
theorem fieldSlotForm_phase (p : Packets x) {m l n : ℕ} (K : KernelRS (2+m) (2+l))
    (i : Spins (2+m)) (j : Spins (2+l)) {C : ℝ} (hC : LowerClockSlotBound p K n i j C)
    (π : SignedPhasePartition (2+m+n)) (ρ : SignedPhasePartition (2+l+n))
    (he : ∀ (u : Shell (2+m)) (v : Shell (2+l)) (w : Shell n), total u = total v →
      signedPhaseEnergy c π (Fin.append (c.hbar⁻¹ • u) w) =
        signedPhaseEnergy c ρ (Fin.append (c.hbar⁻¹ • v) w))
    (t : ℝ) (u : LowerClockCartesianL2 m n) (v : LowerClockCartesianL2 l n) :
    lowerClock_slotForm p K n i j hC (fieldSlotPhase c π t u) (fieldSlotPhase c ρ t v) =
      lowerClock_slotForm p K n i j hC u v := by
  let ν : Measure (Shell n) := volume
  let μ := p.measure (2+m) (2+l)
  have hμ := p.coarea (2+m) (2+l) (by omega) (by omega)
  let := conservation_sigmaFinite hμ
  obtain ⟨hL, hR⟩ := lowerClock_slot_coords_quasi p m l n
  have hc := (quasiMeasurePreserving_snd (μ := ν) (ν := μ)).ae hμ.1
  rw [lowerClock_slotForm_apply, lowerClock_slotForm_apply]
  apply integral_congr_ae
  filter_upwards [hc, hL.ae (fieldSlotPhase_ae c π t u), hR.ae (fieldSlotPhase_ae c ρ t v)]
    with z hz hu hv
  unfold lowerClock_slotTerm
  rw [hu, hv]
  have hphase : signedPhaseFactor c π t (Fin.append (c.hbar⁻¹ • z.2.1) z.1) =
      signedPhaseFactor c ρ t (Fin.append (c.hbar⁻¹ • z.2.2) z.1) := by
    unfold signedPhaseFactor
    rw [he z.2.1 z.2.2 z.1 hz.2.2]
  change conj ((jac c z.2.2 : ℂ) *
      (signedPhaseFactor c ρ t (Fin.append (c.hbar⁻¹ • z.2.2) z.1) * v (lowerClock_slotRight c z))) *
    K z.2.1 z.2.2 i j * ((jac c z.2.1 : ℂ) *
      (signedPhaseFactor c π t (Fin.append (c.hbar⁻¹ • z.2.1) z.1) * u (lowerClock_slotLeft c z))) = _
  rw [hphase]
  let η := signedPhaseFactor c ρ t (Fin.append (c.hbar⁻¹ • z.2.2) z.1)
  have hη : conj η * η = 1 := by
    rw [Complex.conj_mul', show ‖η‖ = 1 from signedPhaseFactor_norm c ρ t _]
    norm_num
  simp only [map_mul]
  linear_combination (conj (jac c z.2.2 : ℂ) * conj (v (lowerClock_slotRight c z)) *
    K z.2.1 z.2.2 i j * (jac c z.2.1 : ℂ) * u (lowerClock_slotLeft c z)) * hη

end QG.Scalar.Scattering
