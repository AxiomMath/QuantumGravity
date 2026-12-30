import QG.Scalar.Fields.Transfers.MovingDistinguishedMassGate
import QG.Scalar.Fields.Transfers.MovingDistinguishedGraph

/-! Measured trial gates commute with the actual shifted free powers. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Removal QG.Spectral
open private Sectors.energy_bounded_wave from QG.Boson.JointFlight
open private distinguishedGraphInverseSymbol distinguishedGraphInverseSymbol_borel
  from QG.Scalar.Fields.Transfers.MovingDistinguishedGraph
open private movingDistinguished_energy_commutes
  from QG.Scalar.Fields.Transfers.MovingDistinguishedTransferEnergy

variable {H : Hilbert}

/-- The strong guard and both active-energy guards commute with the
shifted free graphs at every occupation. -/
theorem movingOrderedWait_additive_commutes (S : Sectors H) (h : ℝ)
    {w : Space3 → ℝ} (hw : Measurable w) {g : ℝ → ℂ} (hg : IsBoundedBorel g) (m : ℕ) :
    Commute (((sharpAdditiveObservable w hw).spectral S).bounded g)
      (graphInverse (S.fock h).energy m) := by
  apply ContinuousLinearMap.ext
  intro v
  exact movingDistinguished_energy_commutes S h (distinguishedGraphInverseSymbol_borel m) hw hg v

/-- The gate subtracting the upper leg energy is a joint multiplier.
Its commutator with shifted free powers vanishes on the whole carrier. -/
theorem movingOrderedWait_massGate_commutes (S : Sectors H) (h r σ : ℝ)
    {cut : Space3 → ℝ} (hcut : Measurable cut) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) {M : ℝ} (hM : ∀ t, |f t| ≤ M)
    (hG : ∀ t, g t ∈ Set.Icc (0 : ℝ) 1) (m : ℕ) :
    Commute (movingMassGate S h r σ cut hcut f g) (graphInverse (S.fock h).energy m) := by
  apply ContinuousLinearMap.ext
  intro v
  let E := (S.fock h).energy.bounded (distinguishedGraphInverseSymbol m)
  let D := movingMassGate S h r σ cut hcut f g
  change D (E v) = E (D v)
  apply S.ext
  intro n
  filter_upwards [movingMassGate_wave S h r σ hcut hf hg hM hG n (E v),
    movingMassGate_wave S h r σ hcut hf hg hM hG n v,
    Sectors.energy_bounded_wave S (h := h) (distinguishedGraphInverseSymbol_borel m) n (D v),
    Sectors.energy_bounded_wave S (h := h) (distinguishedGraphInverseSymbol_borel m) n v]
      with k hDV hD hEV hE
  rw [hDV,hEV,hD,hE,smul_smul,smul_smul,mul_comm]

end QG.Scalar.Fields
