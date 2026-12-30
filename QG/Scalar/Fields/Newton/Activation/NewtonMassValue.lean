import QG.Scalar.Fields.Newton.Activation.NewtonGateValue
import QG.Scalar.Fields.Newton.Activation.NewtonMassSlope

/-! The scalar approximation to the actual mass gate on a displaced column. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.CellRegion QG.Spectral
open private fockCoordinates from QG.Scalar.Scattering.Radial.OccupationRadialPhase
open private movingOrderedWaitHardCapProfile_measurable movingOrderedWaitHardCapProfile_bounds
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitTaylorMass

set_option autoImplicit false

/-- Evaluate the measured mass symbol at the two comoving classical readings. -/
def newtonMassValue (c : Constants) (a σ : ℝ) (cut : Space3 → ℝ)
    (f : Amp) (L r : ℝ) : ℝ :=
  movingMassGateSymbol (movingOrderedWaitTaylorMassProfile c a)
    movingOrderedWaitHardCapProfile 1 σ
    (newtonReading f L r (fun k => c.hbar * ‖k‖))
    (newtonReading f L r (movingUpperEnergyWeight c.hbar cut))

/-- A vanishing upper cut removes the subtraction from the classical mass value. -/
theorem newton_mass_zero (c : Constants) (a σ : ℝ) (f : Amp) (L r : ℝ) :
    newtonMassValue c a σ (fun _ => 0) f L r =
      movingOrderedWaitTaylorMassProfile c a (newtonReading f L r (fun k => c.hbar * ‖k‖)) := by
  have hz : newtonReading f L r (movingUpperEnergyWeight c.hbar (fun _ => 0)) = 0 := by
    simp [newtonReading, newtonPulledWeight, movingUpperEnergyWeight, weightAmp, pairAmp]
  simp only [newtonMassValue, hz, movingMassGateSymbol, div_one, sub_zero, sub_self,
    mul_zero, add_zero]

set_option maxHeartbeats 1000000 in
/-- The same free order-one graph bounds the mass-gate error on each
displaced column, uniformly in the positive subtraction width. -/
theorem newton_mass_value {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hFree : x.F = S.fock c.hbar) {a : ℝ} (ha : 0 < a) :
    ∃ K ≥ (0 : ℝ), ∀ i : ℕ, ∀ {σ : ℝ}, 0 < σ →
      ∀ {cut : Space3 → ℝ} (hcut : Measurable cut), (∀ k, |cut k| ≤ 1) →
      ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f →
      (∀ l, Amplitude (weightAmp (labelWeight l) f)) →
      ∀ {v z}, Graph ((S.fock c.hbar).energy.power 1) v z →
      let u := S.scaling L (S.displacement (L • f) v)
      let D := movingOrderedWaitMassGate x i σ hcut (movingOrderedWaitTaylorMassProfile c a)
        movingOrderedWaitHardCapProfile
      let d := newtonMassValue c a σ cut f L (scale i)
      |d| ≤ 2 / a ∧ ‖D u - d • u‖ ≤ K * (1 + normAmp (weightAmp (labelWeight 2) f)) /
        scale i * ‖z‖ := by
  obtain ⟨M, hM, hSlope⟩ := newton_mass_slope c ha
  obtain ⟨C, hC, hGate⟩ := newton_gate_value (ι := Bool) c S
  refine ⟨4 * M * (1 + C), by positivity, ?_⟩
  intro i σ hσ cut hcut hCut L hL f hf hfW v z hz u D d
  let r := scale i
  let mass := movingOrderedWaitTaylorMassProfile c a
  let cap := movingOrderedWaitHardCapProfile
  let w (j : Bool) : Space3 → ℝ :=
    if j then movingUpperEnergyWeight c.hbar cut else fun k => c.hbar * ‖k‖
  let p (j : Bool) := newtonReading f L r (w j)
  let g (q : Bool → ℝ) := movingMassGateSymbol mass cap 1 σ (q false) (q true)
  have hr : 0 < r := by dsimp [r, scale]; positivity
  have hbar := c.quantum
  have hw : ∀ j, Measurable (w j) := by
    intro j
    cases j
    · exact measurable_norm.const_mul c.hbar
    · exact movingUpperEnergyWeight_measurable c.hbar hcut
  have huper (k : Space3) : 0 ≤ movingUpperEnergyWeight c.hbar cut k := by
    unfold movingUpperEnergyWeight
    positivity
  have hW : ∀ j k, |w j k| ≤ 1 * (c.hbar * ‖k‖) := by
    intro j k
    cases j
    · exact (abs_of_nonneg (by positivity : 0 ≤ c.hbar * ‖k‖)).le.trans_eq (one_mul _).symm
    · change |movingUpperEnergyWeight c.hbar cut k| ≤ _
      rw [abs_of_nonneg (huper k), one_mul, movingUpperEnergyWeight]
      exact mul_le_of_le_one_right (by positivity) ((sq_le_one_iff_abs_le_one _).2 (hCut k))
  have hD : D = movingMassGate S c.hbar r σ cut hcut mass cap := by
    simp only [D, movingOrderedWaitMassGate, hFree]
    rfl
  have hd : d = g p := rfl
  have hProfile := movingOrderedWaitTaylorMassProfile_bound c ha
  have hRescale (E A : ℝ) :
      movingMassGateSymbol mass cap r σ E A =
        movingMassGateSymbol mass cap 1 σ (E / r) (A / r) := by
    simp only [movingMassGateSymbol, div_one, one_mul, div_div, sub_div]
  have hWave (n : ℕ) : ∀ᵐ k ∂volume,
      S.wave n (D u) k = (g (newtonReadings r w k) : ℂ) • S.wave n u k := by
    rw [hD]
    filter_upwards [movingMassGate_wave S c.hbar r σ hcut
      (movingOrderedWaitTaylorMassProfile_measurable c a) movingOrderedWaitHardCapProfile_measurable
      hProfile movingOrderedWaitHardCapProfile_bounds n u] with k hk
    rw [hk, hRescale, freeTotal_time]
    rfl
  have hLip (n : ℕ) (k : Shell n) :
      |g (newtonReadings r w k) - g p| ≤ (2 * M) * ‖newtonReadings r w k - p‖ := by
    let q := newtonReadings r w k
    have hq : 0 ≤ q true := div_nonneg (Finset.sum_nonneg fun j _ => huper (k j)) hr.le
    have hp : 0 ≤ p true := newton_reading_nonneg f L hr huper
    have hCoord (j : Bool) : |q j - p j| ≤ ‖q - p‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (q - p) j
    change |g q - g p| ≤ _
    exact (hSlope hσ (q false) (q true) (p false) (p true) hq hp).trans
      ((mul_le_mul_of_nonneg_left (add_le_add (hCoord false) (hCoord true)) hM).trans_eq
        (by ring))
  have hApprox := hGate zero_lt_one hr w hw hW hL hf hfW hz D g
    (by positivity : 0 ≤ 2 * M) hWave hLip
  have hN : 0 ≤ normAmp (weightAmp (labelWeight 2) f) := Real.sqrt_nonneg _
  refine ⟨movingMassGateSymbol_bound hProfile movingOrderedWaitHardCapProfile_bounds _ _ _ _, ?_⟩
  rw [hd]
  refine hApprox.trans ?_
  simp only [Fintype.card_bool, Nat.cast_ofNat, one_mul]
  calc
    (2 * M) * 2 * ((1 + C * normAmp (weightAmp (labelWeight 2) f)) / r * ‖z‖) ≤
        (2 * M) * 2 * (((1 + C) * (1 + normAmp (weightAmp (labelWeight 2) f))) / r * ‖z‖) := by
      gcongr
      nlinarith
    _ = _ := by
      change _ = 4 * M * (1 + C) * (1 + normAmp (weightAmp (labelWeight 2) f)) / r * ‖z‖
      ring

end QG.Scalar.Fields
