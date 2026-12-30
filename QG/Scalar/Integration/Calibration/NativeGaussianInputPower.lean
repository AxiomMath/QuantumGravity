import QG.Scalar.Integration.Calibration.GaussianCarrierEnergyMoments
import QG.Scalar.Integration.Calibration.CalibrationCountPower
import QG.Scalar.Integration.Calibration.SelectedCarrierPowerBudget

/-! Compact-date input graphs from the high weighted occupation of the
native Gaussian, with the literal ordinary count projection. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness Canonical.BH.Calibration QG.Spectral
open QG.Scalar.Geometry.PriorGaussian

set_option autoImplicit false

/-- The only extra occupation supplier is on densities with the exact
prescribed characteristic, at one fixed order on the original carrier. -/
def GaussianWeightedOccupationBound {H : Hilbert} {ħ : ℝ} (F : Fock H ħ)
    {p : Prior} {n : ℕ} {S : Bool → ℝ → Tangent}
    (D : ∀ i a, Difference p n (S i a)) (K : Bool → Set ℝ) (m : ℕ) (B : ℝ) : Prop :=
  ∀ i a, a ∈ K i → ∀ (κ : Density (fockCarrier F (carrier (D i a)))),
    (∀ g, Amplitude g → ampLp g ∈ carrier (D i a) →
      κ.read (carrierWeyl F (carrier (D i a)) g) =
        Complex.exp (-(gaussian p n (S i a) g / 2 : ℝ) : ℂ)) →
    weightedOccupation F ⟨fun j => (κ.vec j : H.E), κ.trace_one⟩
      (fun k => (ħ * ‖k‖) ^ (2 * (2 * m + 1))) ≤ ENNReal.ofReal B

set_option maxHeartbeats 1100000 in
/-- One bound controls the square-summed free-energy power graph of the
same installed Gaussian columns, with the actual inverse scale in the
moment proof. Every measurable ordinary count cutoff retains that bound. -/
theorem nativePair_powerColumns_of_weightedOccupation {J : ℝ} (A : Canonical.BH.Pair J)
    (p : Prior) (K : Bool → Set ℝ) (hK : ∀ i, IsCompact (K i)) (n m : ℕ)
    (D : ∀ i a, Difference p n ((A.ref i).evolution.tangent a p.date))
    {H : Hilbert} {ħ B : ℝ} (F : Fock H ħ) (hħ : 0 < ħ) (hB : 0 ≤ B)
    (hWeighted : GaussianWeightedOccupationBound F D K m B) :
    ∃ M ≥ (0 : ℝ), ∀ i a, a ∈ K i → ∀ (κ : Density (fockCarrier F (carrier (D i a)))),
      (∀ g, Amplitude g → ampLp g ∈ carrier (D i a) →
        κ.read (carrierWeyl F (carrier (D i a)) g) =
          Complex.exp (-(gaussian p n ((A.ref i).evolution.tangent a p.date) g / 2 : ℝ) : ℂ)) →
      ∀ {L : ℝ}, 1 ≤ L →
      let ρ := installCarrierDensity F (carrier (D i a)) κ L
      ∃ y : lp (fun _ : ℕ => H.E) 2,
        (∀ j, Graph (F.energy.power m) (ρ.vec j) (y j)) ∧ ‖y‖ ≤ M ∧
        ∀ {U : Set ℝ} (hU : MeasurableSet U),
          (∀ j, Graph (F.energy.power m) (F.number.P U (ρ.vec j))
            (calibrationCountColumns F hU y j)) ∧ ‖calibrationCountColumns F hU y‖ ≤ M := by
  obtain ⟨C, hC, hCount⟩ := nativePair_occupation_pow_uniform A p K hK n (2 * (2 * m + 1) + 1)
  have hCB : 0 ≤ C + B := add_nonneg hC hB
  refine ⟨Real.sqrt ((2 : ℝ) ^ (2 * m + 1) * (1 + (C + B))), Real.sqrt_nonneg _, ?_⟩
  intro i a ha κ hκ L hL ρ
  let σ : State H := ⟨fun j => (κ.vec j : H.E), κ.trace_one⟩
  have hZero : (∫⁻ e, ENNReal.ofReal (|e| ^ (2 * m + 1)) ∂stateLaw σ F.energy) ≤
      ENNReal.ofReal (C + B) := by
    refine (state_absEnergyMoment_le_weightedOccupation F hħ.le σ (2 * m)).trans ?_
    rw [ENNReal.ofReal_add hC hB]
    exact add_le_add (hCount F i a ha (D i a) κ hκ) (hWeighted i a ha κ hκ)
  have hPos : 0 < L := zero_lt_one.trans_le hL
  have hEnergy : (∫⁻ e, ENNReal.ofReal (|e| ^ (2 * m + 1)) ∂stateLaw ρ F.energy) ≤
      ENNReal.ofReal (C + B) := by
    have hMeas : Measurable (fun e : ℝ => ENNReal.ofReal (|e| ^ (2 * m + 1))) := by fun_prop
    change (∫⁻ e, ENNReal.ofReal (|e| ^ (2 * m + 1))
      ∂Measure.sum (fun j => F.energy.law (F.scaling L (σ.vec j)))) ≤ _
    rw [fock_state_energy_law_scaling F hPos σ, lintegral_map hMeas (by fun_prop)]
    simp_rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hPos.le), mul_pow,
      ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hPos.le) _)]
    rw [lintegral_const_mul _ hMeas]
    have hInv : ENNReal.ofReal (L⁻¹ ^ (2 * m + 1)) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal
        (pow_le_one₀ (inv_nonneg.mpr hPos.le) (inv_le_one_of_one_le₀ hL))
    exact (mul_le_mul' hInv hZero).trans_eq (one_mul _)
  have hOrder : 2 * (m : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by push_cast; linarith
  obtain ⟨y, hy, hyNorm⟩ := state_power_lp_of_absMoment F.energy (freeOrbit F hħ).positive
    ρ (Nat.cast_nonneg m) hCB hOrder hEnergy
  have hY := (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hyNorm
  refine ⟨y, hy, hY, ?_⟩
  intro U hU
  obtain ⟨hCut, hCutNorm⟩ := calibrationCountColumns_powerGraph F hU ρ.vec y hy
  exact ⟨hCut, hCutNorm.trans hY⟩

end QG.Scalar.Integration
