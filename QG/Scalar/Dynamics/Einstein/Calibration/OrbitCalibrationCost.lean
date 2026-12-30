import QG.Scalar.Fields.Newton.Readings.HighReadCost
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationRead

/-! Fixed-order prices for the smooth calibration reading on a compact centre curve. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- The reading cost at weighted radius `j`, including the endpoint bound. -/
def orbitCalibrationReadPrice (c : Constants) (j p : ℕ) : ℝ :=
  (high_read_cost c p (orbit_calibration_smooth j) (K := (j:ℝ)^34) (Hf := (j:ℝ))
    (r₀ := (j:ℝ)^34) (B := (j:ℝ)^128) (by positivity) (by positivity)
    (by positivity) (by positivity)).choose + (j:ℝ)^128 + 1

theorem orbit_calibration_cost (c : Constants) (j d : ℕ) {I : Set ℝ} {L : ℝ}
    (hI : IsCompact I) (hL : 1 ≤ L) (hRatio : L / (2:ℝ)^d ≤ (j:ℝ)^34)
    {f : ℝ → Amp} (hf : ∀ s, Amplitude (f s))
    (hw : ∀ s m, Amplitude (weightAmp (labelWeight m) (f s)))
    (hc : ContinuousOn (fun s => ampLp (f s)) I)
    (hcW : ∀ m, ContinuousOn (fun s => ampLp (weightAmp (labelWeight m) (f s))) I)
    (hE : ∀ s ∈ I, normAmp (toEnergy c (f s)) ≤ 1) :
    let w := orbitCalibrationLeg c d j
    ∃ A U, ∃ C : ℕ → ℝ, (∀ p, 1 ≤ C p) ∧
      (∃ hw', HighReadCurve c L (2^d) w hw' I f ((j:ℝ)^34) A U) ∧
      (∀ s ∈ I, ∀ p, HighReadCost c (orbitCalibrationSymbol j) L (2^d) w (f s)
        A (fun q => U q s) p ((j:ℝ)^128) (C p)) ∧
      (∀ p, (∀ s ∈ I, normAmp (weightAmp (labelWeight (2*p+324)) (f s)) ≤ j) →
        C p ≤ orbitCalibrationReadPrice c j p) ∧
      (j:ℝ)^128 ≤ orbitCalibrationReadPrice c j 0 := by
  intro w
  let r := (2:ℝ)^d
  have hr : 0 < r := by dsimp [r]; positivity
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hScale : L / r * (1:ℝ) ≤ (j:ℝ)^34 := by simpa only [mul_one] using hRatio
  have hK : 0 ≤ (j:ℝ)^34 := by positivity
  have hB : 0 ≤ (j:ℝ)^128 := by positivity
  obtain ⟨hMeas, hBound⟩ := orbit_calibration_legs c d j
  have hLeg (q : Fin 2) (k : Space3) : |w q k| ≤ (1:ℝ) * (c.hbar * ‖k‖) := by
    simpa only [one_mul] using hBound q k
  obtain ⟨A, U, hCurve⟩ := high_read_curve c hL₀ hr zero_le_one hScale w hMeas hLeg hI hf hw hc hcW
  have hCentre (s : ℝ) (hs : s ∈ I) : ‖fun q => newtonReading (f s) L r (w q)‖ ≤ (j:ℝ)^34 := calc
    _ ≤ L / r * normAmp (toEnergy c (f s))^2 :=
      orbit_calibration_reading_bound c d j hL₀ (hf s) (hw s 1)
    _ ≤ L / r * 1 := mul_le_mul_of_nonneg_left
      (pow_le_one₀ (Real.sqrt_nonneg _) (hE s hs)) (div_nonneg hL₀.le hr.le)
    _ ≤ (j:ℝ)^34 := by simpa only [mul_one] using hRatio
  let stageCost (p : ℕ) := high_read_cost c p (orbit_calibration_smooth j)
    hK (Nat.cast_nonneg (α := ℝ) j) hK hB
  have hCosts (p : ℕ) : ∃ C ≥ (1:ℝ),
      (∀ s ∈ I, HighReadCost c (orbitCalibrationSymbol j) L r w (f s)
        A (fun q => U q s) p ((j:ℝ)^128) C) ∧
      ((∀ s ∈ I, normAmp (weightAmp (labelWeight (2*p+324)) (f s)) ≤ j) →
        C ≤ orbitCalibrationReadPrice c j p) := by
    by_cases hStage : ∀ s ∈ I, normAmp (weightAmp (labelWeight (2*p+324)) (f s)) ≤ j
    · let cost := stageCost p
      refine ⟨cost.choose, cost.choose_spec.1, ?_, fun _ => ?_⟩
      · intro s hs
        exact cost.choose_spec.2 hL hr zero_le_one hScale hMeas hLeg hCurve hs
          (hf s) (hw s) (hStage s hs) (hCentre s hs)
      · change cost.choose ≤ cost.choose + (j:ℝ)^128 + 1
        exact (le_add_of_nonneg_right hB).trans (le_add_of_nonneg_right zero_le_one)
    · obtain ⟨H, hH⟩ := hI.exists_bound_of_continuousOn (hcW (2*p+324))
      let cost := high_read_cost c p (orbit_calibration_smooth j) hK (le_max_left 0 H) hK hB
      refine ⟨cost.choose, cost.choose_spec.1, ?_, fun h => (hStage h).elim⟩
      intro s hs
      have hRadius : normAmp (weightAmp (labelWeight (2*p+324)) (f s)) ≤ max 0 H := by
        rw [← ampLp_norm (hw s (2*p+324))]
        exact (hH s hs).trans (le_max_right 0 H)
      exact cost.choose_spec.2 hL hr zero_le_one hScale hMeas hLeg hCurve hs
        (hf s) (hw s) hRadius (hCentre s hs)
  choose C hC hCost hPrice using hCosts
  refine ⟨A, U, C, hC, ⟨_, hCurve⟩, fun s hs p => hCost p s hs, hPrice, ?_⟩
  change (j:ℝ)^128 ≤ (stageCost 0).choose + (j:ℝ)^128 + 1
  exact (le_add_of_nonneg_left (zero_le_one.trans (stageCost 0).choose_spec.1)).trans
    (le_add_of_nonneg_right zero_le_one)

end QG.Scalar.Dynamics.Einstein
