import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionHighSeries
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionHighSpectators
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionHighActiveNorm

/-! The two literal staged conversions give the high-count Hamiltonian
premise from a uniform bound on the selected tensor dyads. -/

noncomputable section

open MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Boson.Removal
open QG.Scalar.Integration.RegisteredSpeciesConversion QG.Scalar.Integration.RegisteredSpeciesCompression
open QG.Scalar.Integration.RegisteredConversionGate

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open ScalarConversion (stageLabels stageModeTransfer stageSpectatorTransfer)
open private positionHighRegion_measurable from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionNormHigh

private theorem position_high_price (j o : ℕ) (ho : o ≤ 3) {L : ℝ} (hL : 0 ≤ L) :
    let m := (r j) ^ (1 / 32 : ℝ)
    L * Real.sqrt (m^1) * Real.sqrt (m^o) / Real.sqrt o.factorial ≤ L * (r j) ^ (1 / 16 : ℝ) := by
  intro m
  have hr : 0 ≤ r j := by unfold r; positivity
  have hm : 1 ≤ m := Real.one_le_rpow (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by norm_num)
  have hm₀ := zero_le_one.trans hm
  have hFact : 1 ≤ (o.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos o
  have hDen : 1 ≤ Real.sqrt (o.factorial : ℝ) := by simpa using Real.sqrt_le_sqrt hFact
  calc
    _ ≤ L * Real.sqrt (m^1) * Real.sqrt (m^o) := div_le_self (by positivity) hDen
    _ ≤ L * Real.sqrt (m^1) * Real.sqrt (m^3) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (pow_le_pow_right₀ hm ho)) (by positivity)
    _ = L * (r j) ^ (1 / 16 : ℝ) := by
      have he : Real.sqrt (m^1) * Real.sqrt (m^3) = m^2 := by
        rw [← Real.sqrt_mul (pow_nonneg hm₀ _), ← pow_add, show 1 + 3 = (2 : ℕ)*2 by decide,
          pow_mul, Real.sqrt_sq (sq_nonneg _)]
      have hPower : m^2 = (r j) ^ (1 / 16 : ℝ) := by
        change (r j ^ (1 / 32 : ℝ)) ^ (2 : ℕ) = _
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr]
        norm_num
      rw [mul_assoc, he, hPower]

/-- The literal TT pair creation is bounded on the high-count tests
by the norm of the installed active stage transfer times the square count. -/
theorem position_high_pair_fock_norm (D : PairDyads) (c : Constants) {a : ℝ} (ha : 0 < a)
    (j : ℕ) {L : ℝ} (hL : 0 ≤ L) (hD : ∀ i ∈ stageLabels (r j), ‖D i‖ ≤ L) :
    let Q := sharpPositionHighCut c j
    ‖Q * pairFockTransfer D c (completedSectors.fock c.hbar) a (r j) * Q‖ ≤
      L * (r j) ^ (1 / 16 : ℝ) := by
  let T := stagePairTransfer D c a (r j)
  let I := Finset.range ⌊(r j) ^ (4 : ℕ)⌋₊
  obtain ⟨hIn, hOut⟩ := position_high_pair_active D c a j
  have hNorm := position_stage_pair_norm D c ha (r j) hL hD
  have hLift (s : ℕ) := position_spectator_lift_active c j s T hIn hOut
  intro Q
  change ‖Q * (∑ s ∈ I, positionConversionCoefficient 2 s •
      hardFockCollision (completedSectors.fock c.hbar) (positionSpectatorLift T s)) * Q‖ ≤ _
  exact (position_high_rows_norm c j 2 I (positionSpectatorLift T) hL
    (fun s _ => (position_spectator_lift_norm T s).trans hNorm)
    (fun s _ => (hLift s).1) (fun s _ => (hLift s).2)).trans
      (position_high_price j 2 (by decide) hL)

/-- The literal scalar triple creation has the same quadratic price with
constant one from the staged scalar contraction. -/
theorem position_high_scalar_fock_norm (c : Constants) {a : ℝ} (ha : 0 < a) (j : ℕ) :
    let Q := sharpPositionHighCut c j
    ‖Q * ScalarConversion.stageFockTransfer c (completedSectors.fock c.hbar) ha (r j) * Q‖ ≤
      (r j) ^ (1 / 16 : ℝ) := by
  let T := stageModeTransfer c ha (r j)
  let I := Finset.range ⌊(r j) ^ (4 : ℕ)⌋₊
  obtain ⟨hIn, hOut⟩ := position_high_scalar_active (c := c) ha j
  have hNorm := position_stage_scalar_mode_norm c ha (r j)
  have hLift (s : ℕ) := position_spectator_lift_active c j s T hIn hOut
  intro Q
  change ‖Q * (∑ s ∈ I, positionConversionCoefficient 3 s •
      hardFockCollision (completedSectors.fock c.hbar) (positionSpectatorLift T s)) * Q‖ ≤ _
  simpa only [one_mul] using (position_high_rows_norm c j 3 I (positionSpectatorLift T) zero_le_one
    (fun s _ => (position_spectator_lift_norm T s).trans hNorm)
    (fun s _ => (hLift s).1) (fun s _ => (hLift s).2)).trans
      (position_high_price j 3 (by decide) zero_le_one)

/-- High-count norm of the actual signed stage Hamiltonian. The only
external coefficient is a uniform labelled (L²) bound on the selected
TT dyads over the active stage labels. -/
theorem sharp_position_high_count_norm_of_pair_dyads (D : PairDyads) (c : Constants)
    {a : ℝ} (ha : 0 < a) (first : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (hD : ∀ j ≥ first, 0 < j → ∀ i ∈ stageLabels (r j), ‖D i‖ ≤ L) :
    SharpSpeciesHighCountNorm D c ha first
      (2 * ‖((c.hbar * Real.pi / 2 : ℝ) : ℂ)‖ * (L+1)) := by
  intro j hj hj₀
  let Q := sharpPositionHighCut c j
  let F := completedSectors.fock c.hbar
  let X := stageFockTransfer D c F ha (r j)
  let hamiltonianScale := ((c.hbar * Real.pi / 2 : ℝ) : ℂ)
  let R := (r j) ^ (1 / 16 : ℝ)
  have hX : ‖Q * X * Q‖ ≤ (L+1)*R := by
    simp only [X, stageFockTransfer, mul_add, add_mul]
    exact (norm_add_le _ _).trans ((add_le_add
      (position_high_pair_fock_norm D c ha j hL (hD j hj hj₀))
      (position_high_scalar_fock_norm c ha j)).trans_eq (by simp [R]))
  have hQ : star Q = Q :=
    (((highLegCount c (r j)).spectral completedSectors).symm _ measurableSet_Iic).star_eq
  have hStar : Q * X.adjoint * Q = star (Q * X * Q) := by
    simp only [star_mul, hQ, mul_assoc]
    rfl
  have hAdj : ‖Q * X.adjoint * Q‖ ≤ (L+1)*R := by rwa [hStar, norm_star]
  change ‖Q * (hamiltonianScale • (Complex.I • (X - X.adjoint))) * Q‖ ≤ 2 * ‖hamiltonianScale‖ * (L+1) * R
  rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_sub, sub_mul,
    norm_smul, norm_smul, Complex.norm_I, one_mul]
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hX hAdj))
    (norm_nonneg _)).trans_eq (by ring)

end QG.Scalar.Dynamics.Radiation
