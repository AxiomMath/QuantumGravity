import QG.Scalar.Measurements.Stations.Optics.StationEntranceLower
import QG.Scalar.Measurements.Stations.Optics.StationEntranceUpper

/-! Two-sided physical energy bounds for the writer's actual entrance blank. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Witness
open QG.ScalarModel.Null (entrance)

open private pureMean from QG.Canonical.BlackHoles.ExchangeAdmission
open private prefixDensity_eq from QG.Scalar.Laboratory.Paths.PathLoadPrices

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- The pure blank costs at most the true upper form price of its
displacement. At zero strength this gives zero at every positive scale. -/
theorem stationEntranceBlank_upper
    (w : Field x) (S : Sectors x.H)
    (A : Shear c) (e : WhiteBasis) (hc : x.θ.boundary = A.boundary S e)
    (hS : x.F = S.fock c.hbar) (ho : x.o = S.vac)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (form : ∀ v : x.H.E, (∫⁻ a, ENNReal.ofReal a ∂x.D.energy.law (x.J v)) ≤
      ENNReal.ofReal C₀ * (∫⁻ a, ENNReal.ofReal a ∂x.F.energy.law v))
    {z : Label} (hz : commutingShift z = 0) {L : ℝ} (hL : 0 < L) :
    MeanBound (stationEntranceBlank w z L) x.D.energy (C₀ * normAmp (energyData c z)^2 * L) := by
  let ρ := Density.pure x.o (QG.Cutoffs.vacuumNorm x.D)
  have hGround : Graph x.F.energy.operator x.o 0 := by
    rw [hS, ho]
    exact vacuum_energy (S.fock c.hbar)
  have hZero : ρ.mean x.F.energy = 0 := by
    dsimp only [ρ]
    rw [pureMean]
    have hZeroLaw := (QG.Recognition.graphZero x.F.energy Complex.measurable_ofReal).mp hGround
    calc
      _ = ∫⁻ a, (0 : ℝ≥0∞) ∂x.F.energy.law x.o := by
        apply lintegral_congr_ae
        filter_upwards [hZeroLaw] with a ha
        simp [Complex.ofReal_eq_zero.mp ha]
      _ = 0 := lintegral_zero
  have hInput : MeanBound ρ x.F.energy 0 := ⟨by simp [hZero], le_rfl⟩
  let blank := stationEntranceBlank w z L
  have hBlank : inFrame (entrance w z L) ρ = blank := by
    apply prefixDensity_eq
    funext n
    change entrance w z L (if n = 0 then x.o else 0) =
      (if n = 0 then entrance w z L x.o else 0)
    split <;> simp
  have hUpper := stationEntrance_upper w S A e hc hS hC₀ form z hz hL le_rfl ρ hInput
  rw [hBlank, Real.sqrt_zero, zero_add] at hUpper
  convert hUpper using 1
  field_simp

/-- A uniform opening RMS input on the seed set gives a finite physical mean
of order `L` for the exact density used by the writer. -/
theorem stationEntranceBlank_mean_bounds
    {f : Factors x} (hf : Assigned x f) (w : Field x) (S : Sectors x.H)
    (A : Shear c) (e : WhiteBasis) (hc : x.θ.boundary = A.boundary S e)
    (hS : x.F = S.fock c.hbar) (ho : x.o = S.vac)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (form : ∀ v : x.H.E, (∫⁻ a, ENNReal.ofReal a ∂x.D.energy.law (x.J v)) ≤
      ENNReal.ofReal C₀ * (∫⁻ a, ENNReal.ofReal a ∂x.F.energy.law v))
    {K : Set Label} {m M : ℝ} (hm : 0 < m)
    (hSeeds : ∀ z ∈ K, commutingShift z = 0 ∧ m ≤ x.Q.cutoff.chart.energy z ∧
      normAmp (energyData c z) ≤ M)
    (hRms : ∀ ε > (0 : ℝ), ∀ᶠ L in atTop, ∀ z ∈ K,
      rms x.D.energy (launch w z L) (L * x.Q.cutoff.chart.energy z) (L * ε)) :
    ∃ B > (0 : ℝ), ∀ᶠ L in atTop, ∀ z ∈ K,
      let blank := stationEntranceBlank w z L
      blank.mean x.D.energy ≠ ⊤ ∧
        L / B ≤ stateMean blank x.D.energy ∧ stateMean blank x.D.energy ≤ B * L := by
  let B := max (2 / m) (C₀ * M ^ 2)
  have hB : 0 < B := (div_pos (by norm_num) hm).trans_le (le_max_left _ _)
  have hRatio : 2 ≤ B * m := (div_le_iff₀ hm).mp (le_max_left _ _)
  have hOne : 1 / B ≤ m / 2 := by
    apply (div_le_iff₀ hB).mpr
    calc
      1 ≤ (B * m) / 2 := by linarith only [hRatio]
      _ = (m / 2) * B := by ring
  refine ⟨B, hB, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hRms (m / 2) (by positivity)] with L hL hOpening
  intro z hz
  obtain ⟨hComm, hEnergy, hSize⟩ := hSeeds z hz
  let blank := stationEntranceBlank w z L
  change blank.mean x.D.energy ≠ ⊤ ∧
    L / B ≤ stateMean blank x.D.energy ∧ stateMean blank x.D.energy ≤ B * L
  have hUpper := stationEntranceBlank_upper w S A e hc hS ho hC₀ form hComm hL
  have hMeanUpper : blank.mean x.D.energy ≤ ENNReal.ofReal (B * L) := by
    refine hUpper.1.trans (ENNReal.ofReal_le_ofReal ?_)
    have hNorm : 0 ≤ normAmp (energyData c z) := Real.sqrt_nonneg _
    calc
      _ ≤ C₀ * M ^ 2 * L := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hNorm hSize 2) hC₀) hL.le
      _ ≤ B * L := mul_le_mul_of_nonneg_right (le_max_right _ _) hL.le
  have hLower := (stationEntrance_lower_of_rms hf w S hS ho z hL hm hEnergy (hOpening z hz)).1
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hMeanUpper, ?_,
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hB.le hL.le) hMeanUpper⟩
  exact (show L / B ≤ L * m / 2 by
    simpa only [mul_div_assoc, mul_one_div] using mul_le_mul_of_nonneg_left hOne hL.le).trans hLower

end QG.Scalar.Measurements.Stations
