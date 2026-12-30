import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionTransfer

/-! The isolated physical-band energy price and the installed signed conversion shell. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Canonical.BodyPlacement
open QG.Scalar.Microscopic.BandFockProduct
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSpeciesBlocks QG.Scalar.Integration.RegisteredSpeciesCompression
open QG.Scalar.Scattering.RadialRegistration (base)
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private mass_mul_length from QG.Scalar.BlackHoles.Records.Outgoing.HousingSoftSector

variable {c : Constants}

private def positionOutsideWeight (c : Constants) (T : ℝ) (k : Space3) : ℝ :=
  if frequency c k ≤ T then c.mass * frequency c k else 0

private theorem positionOutsideWeight_measurable (c : Constants) (T : ℝ) :
    Measurable (positionOutsideWeight c T) := by
  have hf : Measurable (frequency c) := measurable_const.mul continuous_norm.measurable
  exact (measurable_const.mul hf).ite (measurableSet_le hf measurable_const) measurable_const

private theorem positionOutside_spectrum_cut (T : ℝ) {F : Set ℝ} (hF : MeasurableSet F)
    (v : completedHilbert.E) :
    ((positionEnergyObs (positionOutsideWeight c T) (positionOutsideWeight_measurable c T)).spectral
      completedSectors).P F v = (impulseHardOutsideEnergy completedSectors c T).P F v := by
  apply completedSectors.ext
  intro n
  filter_upwards [(positionEnergyObs (positionOutsideWeight c T) (positionOutsideWeight_measurable c T)).event
      completedSectors F hF v n,
    impulseOutside_spectral_event completedSectors c (measurableSet_Ioi (a := T)) hF v n] with k hp hq
  funext σ
  have hValue : (positionEnergyObs (positionOutsideWeight c T)
      (positionOutsideWeight_measurable c T)).value k σ = c.mass * (responseBandSums c (Ioi T) k).1 := by
    change ∑ i, positionOutsideWeight c T (k i) = _
    unfold responseBandSums positionOutsideWeight
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by
      by_cases hi : frequency c (k i) ≤ T <;> simp [hi, mem_Ioi, not_lt])
  rw [impulseHardOutsideEnergy, hp σ, hq, hValue]
  split <;> rfl

private theorem position_species_active_cut (j : ℕ) {T : ℝ} (hT : (r j)^(-(1/2) : ℝ) ≤ T)
    {F : Set ℝ} (hF : MeasurableSet F)
    {v : completedHilbert.E} (hv : InRegion (base c) (speciesBand c j) v) :
    let A := positionEnergyObs ((speciesBand c j).indicator (positionOutsideWeight c T))
      ((positionOutsideWeight_measurable c T).indicator (speciesBand_measurable c j))
    (A.spectral completedSectors).P F v = (base c).F.energy.P F v := by
  intro A
  apply completedSectors.ext
  intro n
  filter_upwards [A.event completedSectors F hF v n,
    energy_wave (x := base c) hF n v, hv n] with k hA hE hReg
  funext σ
  change _ = (base c).F.wave n ((base c).F.energy.P F v) k σ
  rw [hA σ, hE]
  split_ifs with h1 h2 h2
  · rfl
  · by_contra hn
    have he : A.value k σ = (freeTotal c.hbar k).1 := by
      rw [freeTotal_time]
      change (∑ i, (speciesBand c j).indicator (positionOutsideWeight c T) (k i)) =
        ∑ i, c.hbar * ‖k i‖
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := hReg σ hn i
      rw [indicator_of_mem hi, positionOutsideWeight, ite_eq_left (hi.trans hT)]
      change c.mass * (c.length * ‖k i‖) = _
      rw [← mul_assoc, mass_mul_length]
    exact h2 (he ▸ h1)
  · symm
    by_contra hn
    have he : A.value k σ = (freeTotal c.hbar k).1 := by
      rw [freeTotal_time]
      change (∑ i, (speciesBand c j).indicator (positionOutsideWeight c T) (k i)) =
        ∑ i, c.hbar * ‖k i‖
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := hReg σ hn i
      rw [indicator_of_mem hi, positionOutsideWeight, ite_eq_left (hi.trans hT)]
      change c.mass * (c.length * ‖k i‖) = _
      rw [← mul_assoc, mass_mul_length]
    exact h1 (he ▸ h2)
  · rfl

/-- A uniform additive price for the isolated species position multiplier.
The projection is the original physical energy, on every isolated band column. -/
def SharpSpeciesPositionEnergy (A : ∀ j, Op (bandSpace c (speciesBand c j)))
    (first : ℕ) (bPos : ℝ) : Prop :=
  ∀ j ≥ first, ∀ t (v : completedHilbert.E), InRegion (base c) (speciesBand c j) v →
    (base c).F.energy.P (Iic t) v = v →
      (base c).F.energy.P (Iic (t+bPos)) (speciesLift c A j v) = speciesLift c A j v

/-- On the true species band the active outside energy is exactly the
physical free energy. Its additive price transfers with the same width
to the full outside-energy spectrum, with arbitrary exterior spectators. -/
theorem sharp_position_species_transfer
    (A : ∀ j, Op (bandSpace c (speciesBand c j))) {first : ℕ} {T bPos : ℝ}
    (hT : (r first)^(-(1/2) : ℝ) ≤ T) (hEnergy : SharpSpeciesPositionEnergy A first bPos) :
    ∀ j ≥ first, SharpConversionTransfer (impulseHardOutsideEnergy completedSectors c T)
      bPos (speciesLift c A j) := by
  intro j hj t v hv
  have hPos : 0 < r first := by unfold r; positivity
  have hOrder : r first ≤ r j := pow_le_pow_right₀ (by norm_num) hj
  have hTj : (r j)^(-(1/2) : ℝ) ≤ T :=
    (Real.rpow_le_rpow_of_nonpos hPos hOrder (by norm_num)).trans hT
  have hLocal := sharp_position_band_transfer (speciesBand_measurable c j) (A j)
    (positionOutsideWeight c T) (positionOutsideWeight_measurable c T) bPos
    (fun s u hu hsu => by
      have hz := bandLift_mem (speciesBand_measurable c j) (A j) hu
      rw [position_species_active_cut j hTj measurableSet_Iic (c := c) hz]
      exact hEnergy j hj s u hu ((position_species_active_cut j hTj measurableSet_Iic hu).symm.trans hsu))
  rw [← positionOutside_spectrum_cut T measurableSet_Iic (c := c) v] at hv
  rw [← positionOutside_spectrum_cut T measurableSet_Iic (c := c) (speciesLift c A j v)]
  exact hLocal t v hv

variable {D : PairDyads} {s : Schedule} {stage : ℕ → ℕ}
    {a : ℝ} {ha : 0 < a} {B : ℝ} {first : ℕ} {V : Unitary completedHilbert completedHilbert}

/-- The signed installed shell under the isolated physical-energy supplier
and the original compressed generator norm budget. -/
theorem sharp_position_signed_conversion_hard_shell
    (A : ∀ j, Op (bandSpace c (speciesBand c j))) (hA : ∀ j, IsSelfAdjoint (A j))
    (h : Installed D c s stage ha (speciesLift c A) B first V) (hB : 0 < B)
    {T : ℝ} (hT : c.length*(6*a) ≤ T) (hTPos : (r first)^(-(1/2) : ℝ) ≤ T)
    {I : Set ℝ} (hI : MeasurableSet I) (hAbove : I ⊆ Ioi T)
    {bPos C₀ M : ℝ} (hbPos : 0 ≤ bPos) (hC₀ : 0 ≤ C₀) (hM : 0 < M)
    (hEnergy : SharpSpeciesPositionEnergy A first bPos)
    (hNorm : ∀ᶠ d : ℝ in atTop, ∀ j,
      ((rareReturn_outerDyadicSlab B j ∩ Iic (2 * (M*d))).Nonempty →
        ‖Kslab D c s stage ha (speciesLift c A) B first j‖ ≤ C₀ * d ^ (1 / 16 : ℝ)) ∧
      ((rareReturn_outerDyadicBoundaryWindow B j ∩ Iic (2 * (M*d))).Nonempty →
        ‖Kfull D c s stage ha (speciesLift c A) B first j‖ ≤ C₀ * d ^ (1 / 16 : ℝ) ∧
        ‖Kdiag D c s stage ha (speciesLift c A) B first j‖ ≤ C₀ * d ^ (1 / 16 : ℝ)))
    {α β : ℝ} (hα : 1 / 3 < α) (hαβ : α < β) (m : ℕ) :
    ∀ᶠ d : ℝ in atTop, ∀ v, (base c).F.energy.P (Iic (M*d)) v = v →
      let X := impulseHardOutsideEnergy completedSectors c T
      X.P (Iic (d^α)) v = v →
      ∀ sign : Bool,
        let U := if sign then V else V.symm
        let Q := X.P (Iic (d^β))
        let y := Q (U v)
        Q y = y ∧ ‖U v - y‖ ≤ (1 / d^m) * ‖v‖ ∧
          (∀ F, MeasurableSet F →
            ((impulseHardGroupObservable c T).spectral completedSectors).P F y =
              Q (U (((impulseHardGroupObservable c T).spectral completedSectors).P F v)) ∧
            ((impulseMaxTTObservable c I hI).spectral completedSectors).P F y =
              Q (U (((impulseMaxTTObservable c I hI).spectral completedSectors).P F v))) ∧
          (Supported (base c) v (fun _ k σ => impulseHardGroup c T k σ ∧ ResponseMaxTTIn c I k σ) →
            Supported (base c) y (fun _ k σ => impulseHardGroup c T k σ ∧ ResponseMaxTTIn c I k σ)) :=
  sharp_signed_conversion_hard_shell h hB (speciesLift_self A hA) hT hI (fun _ he => hAbove he)
    (fun _ hj _ hF => ⟨sharp_position_species_hard_event hj A hTPos hF,
      sharp_position_species_tt_event hj A hTPos hI hAbove hF⟩)
    hbPos hC₀ hM (sharp_position_species_transfer A hTPos hEnergy) hNorm hα hαβ m

end QG.Scalar.Dynamics.Radiation
