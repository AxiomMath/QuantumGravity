import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionNorm
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionTransfer

/-! Reduce the gated norm to the original Hamiltonian compressed only by
the number of high-frequency legs. -/

noncomputable section

open MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition
open QG.Scalar.Microscopic.BandFockProduct
open QG.Scalar.Integration QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredConversionGate QG.Scalar.Integration.RegisteredSpeciesCompression

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open private positionEnergy_ignores from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionTransfer

private def positionHighRegion (c : Constants) (j : ℕ) : Set Space3 :=
  {p | (r j) ^ (-(1 / 8) : ℝ) ≤ frequency c p}

private theorem positionHighRegion_measurable (c : Constants) (j : ℕ) :
    MeasurableSet (positionHighRegion c j) :=
  measurableSet_le measurable_const (measurable_const.mul continuous_norm.measurable)

private def positionHighCount (c : Constants) (j : ℕ) : SpinShellObservable ℝ :=
  positionEnergyObs ((positionHighRegion c j).indicator (fun _ => 1))
    (measurable_const.indicator (positionHighRegion_measurable c j))

private theorem positionHighCount_eq (c : Constants) (j : ℕ) {n : ℕ} (k : Shell n) (σ : Spins n) :
    (positionHighCount c j).value k σ = (highLegCount c (r j)).value n k := by
  simp only [positionHighCount, positionEnergyObs, highLegCount_value, indicator, positionHighRegion,
    mem_ofPred_eq]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with h
  · exact ite_eq_left h
  · exact ite_eq_right h

/-- Projection onto the literal conversion gate's high-leg count cap. -/
def sharpPositionHighCut (c : Constants) (j : ℕ) : Op completedHilbert :=
  ((highLegCount c (r j)).spectral completedSectors).P (Iic ((r j) ^ (1 / 32 : ℝ)))

private theorem position_high_cut_spin (c : Constants) (j : ℕ) :
    sharpPositionHighCut c j =
      ((positionHighCount c j).spectral completedSectors).P (Iic ((r j) ^ (1 / 32 : ℝ))) := by
  ext v : 1
  apply completedSectors.ext
  intro n
  filter_upwards [(highLegCount c (r j)).spectral_event completedSectors _ measurableSet_Iic n v,
    (positionHighCount c j).event completedSectors _ measurableSet_Iic v n] with k hCount hSpin
  funext σ
  refine (congrFun hCount σ).trans ?_
  rw [hSpin σ, positionHighCount_eq]
  split <;> rfl

private theorem position_high_cut_gate (c : Constants) (j : ℕ) (p : ℝ) :
    sharpPositionHighCut c j * gate c (r j) p = gate c (r j) p := by
  ext v : 1
  apply completedSectors.ext
  intro n
  filter_upwards [(highLegCount c (r j)).spectral_event completedSectors (Iic ((r j) ^ (1 / 32 : ℝ)))
    measurableSet_Iic n (gate c (r j) p v), gate_wave c (r j) p n v] with k hCount hGate
  change completedSectors.wave n (sharpPositionHighCut c j (gate c (r j) p v)) k = _
  rw [sharpPositionHighCut, hCount, hGate]
  by_cases h : eligible c (r j) p k
  · exact ite_eq_left h.2.2.1
  · rw [ite_eq_right h]
    split <;> rfl

private theorem position_high_cut_commute {c : Constants} {j : ℕ} (hj : 0 < j)
    (A : ∀ j, Op (bandSpace c (speciesBand c j))) :
    Commute (sharpPositionHighCut c j) (speciesLift c A j) := by
  rw [position_high_cut_spin]
  apply sharp_position_band_event (speciesBand_measurable c j) (A j) _ _ measurableSet_Iic
  apply positionEnergy_ignores
  intro k hk
  apply indicator_of_notMem
  have hr : 1 < r j := one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (Nat.ne_of_gt hj)
  exact not_le_of_gt (hk.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hr (by norm_num)))

private theorem position_initial_gate_zero (c : Constants) (p : ℝ) :
    gate c (r 0) p = 0 := by
  ext v : 1
  apply completedSectors.ext
  intro n
  filter_upwards [gate_wave c (r 0) p n v, completedSectors.wave_smul n (0 : ℂ) v]
    with k hGate hZero
  change completedSectors.wave n (gate c (r 0) p v) k = completedSectors.wave n (0 : completedHilbert.E) k
  rw [hGate, ← zero_smul ℂ v, hZero, zero_smul]
  apply ite_eq_right
  intro h
  have hCount : (n : ℝ) ≤ 1 := by simpa [r] using h.2.1
  have hLower : (5 : ℝ) ≤ n := by exact_mod_cast h.1
  linarith

/-- The remaining generator estimate only compresses each actual stage
Hamiltonian to the gate's high-leg count. Its norm includes arbitrary
low-frequency spectators, with the literal finite total-count ceiling
already present in the Hamiltonian. -/
def SharpSpeciesHighCountNorm (D : PairDyads) (c : Constants) {a : ℝ} (ha : 0 < a)
    (first : ℕ) (C : ℝ) : Prop :=
  ∀ j ≥ first, 0 < j →
    let Q := sharpPositionHighCut c j
    let H := RegisteredSpeciesConversion.stageFockHamiltonian
      D c (completedSectors.fock c.hbar) ha (r j)
    ‖Q * H * Q‖ ≤ C * (r j) ^ (1 / 16 : ℝ)

/-- The original position lift acts below the high-frequency region.
Its contraction and the gate contraction pass the high-count stage
estimate to the full sandwich without increasing the constant. -/
theorem sharp_position_gate_norm_of_high_count {D : PairDyads} {c : Constants} {stage : ℕ → ℕ}
    {a : ℝ} {ha : 0 < a} {first : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (A : ∀ j, Op (bandSpace c (speciesBand c j))) (hA : ∀ j, IsSelfAdjoint (A j))
    (hContract : ∀ j ≥ first, ‖A j‖ ≤ 1) (hHigh : SharpSpeciesHighCountNorm D c ha first C) :
    SharpSpeciesGateNorm D c stage ha (speciesLift c A) first C := by
  intro j hj
  let p := (stage j : ℝ) ^ (-(3 / 4) : ℝ)
  let P := gate c (r j) p
  let Q := sharpPositionHighCut c j
  let L := speciesLift c A j
  let H := RegisteredSpeciesConversion.stageFockHamiltonian
    D c (completedSectors.fock c.hbar) ha (r j)
  change ‖P * L * H * L * P‖ ≤ C * (r j) ^ (1 / 16 : ℝ)
  by_cases hj₀ : j = 0
  · have hP : P = 0 := by
      change gate c (r j) p = 0
      rw [hj₀]
      exact position_initial_gate_zero c p
    simp only [hP, zero_mul, norm_zero]
    exact mul_nonneg hC (Real.rpow_nonneg (by unfold r; positivity) _)
  have hP := gate_project c (r j) p
  have hPStar : star P = P := hP.1.star_eq
  have hLStar : star L = L := (speciesLift_self A hA j).star_eq
  have hQStar : star Q = Q :=
    ((highLegCount c (r j)).spectral completedSectors).symm _ measurableSet_Iic |>.star_eq
  have hComm : Q * L = L * Q := (position_high_cut_commute (Nat.pos_of_ne_zero hj₀) A).eq
  have hRight : Q * (L * P) = L * P := by
    rw [← mul_assoc, hComm, mul_assoc, position_high_cut_gate c j p]
  have hLeft : (P * L) * Q = P * L := by
    simpa only [star_mul, hPStar, hLStar, hQStar] using congrArg star hRight
  have hH : P * L * H * L * P = (P * L) * (Q * H * Q) * (L * P) := by
    rw [← mul_assoc (P * L) (Q * H) Q, ← mul_assoc (P * L) Q H, hLeft,
      mul_assoc ((P * L) * H) Q (L * P), hRight, mul_assoc ((P * L) * H) L P]
  have hPN : ‖P‖ ≤ 1 :=
    (show IsStarProjection P from ⟨hP.2, hP.1⟩).norm_le
  have hLN : ‖L‖ ≤ 1 := (bandLift_norm_le (speciesBand_measurable c j) (A j)).trans (hContract j hj)
  have hPL : ‖P * L‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg L) hPN).trans hLN)
  have hLP : ‖L * P‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg L) hPN).trans hLN)
  rw [hH]
  calc
    _ ≤ ‖(P * L) * (Q * H * Q)‖ * ‖L * P‖ := norm_mul_le _ _
    _ ≤ ‖(P * L) * (Q * H * Q)‖ := mul_le_of_le_one_right (norm_nonneg _) hLP
    _ ≤ ‖P * L‖ * ‖Q * H * Q‖ := norm_mul_le _ _
    _ ≤ ‖Q * H * Q‖ := mul_le_of_le_one_left (norm_nonneg _) hPL
    _ ≤ _ := hHigh j hj (Nat.pos_of_ne_zero hj₀)

end QG.Scalar.Dynamics.Radiation
