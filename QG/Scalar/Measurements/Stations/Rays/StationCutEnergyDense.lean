import QG.Scalar.Fields.Flight.Optics.FlightReciprocalDensity

/-! Annular approximation in the graph of the station energy multiplier. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Scalar.Geometry
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Fields (annular_approx_amp)
open private annular_weight_away energyRoot_contDiffAt from QG.Scalar.Fields.Reconstruction.ReconstructRank

set_option autoImplicit false

theorem stationCutEnergyDense (c : Constants) {u : Amp}
    (hu : Amplitude u) (hw : Amplitude (toEnergy c u)) :
    ∃ f : ℕ → Amp, (∀ n, Annular (f n)) ∧
      Tendsto (fun n => ampLp (f n)) atTop (𝓝 (ampLp u)) ∧
      Tendsto (fun n => ampLp (toEnergy c (f n))) atTop (𝓝 (ampLp (toEnergy c u))) := by
  let p (k : Space3) := Real.sqrt (c.hbar * ‖k‖)
  let left (k : Space3) := (1 + p k)⁻¹
  let right (k : Space3) := p k / (1 + p k)
  have hp (k : Space3) : 0 ≤ p k := Real.sqrt_nonneg _
  have hden (k : Space3) : 0 < 1 + p k :=
    zero_lt_one.trans_le (le_add_of_nonneg_right (hp k))
  have hpCont : Continuous p := Real.continuous_sqrt.comp (continuous_const.mul continuous_norm)
  have hLeft : Continuous left := (continuous_const.add hpCont).inv₀ fun k => (hden k).ne'
  have hRight : Continuous right := hpCont.div (continuous_const.add hpCont) fun k => (hden k).ne'
  have hLeftBound (k : Space3) : |left k| ≤ 1 := by
    rw [abs_of_nonneg (inv_nonneg.mpr (hden k).le)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (hp k))
  have hRightBound (k : Space3) : |right k| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (hp k) (hden k).le)]
    exact (div_le_one (hden k)).mpr (le_add_of_nonneg_left zero_le_one)
  have hContract {a : Amp} (ha : Amplitude a) {q : Space3 → ℝ}
      (hq : Measurable q) (hqBound : ∀ k, |q k| ≤ 1) :
      Amplitude (weightedAmp a q) ∧ normAmp (weightedAmp a q) ≤ normAmp a := by
    have hZero : xWeight 0 a = a := by
      funext k
      simp only [xWeight, pow_zero, weightedAmp, one_smul]
    have hX : X 0 a := by simpa only [X, hZero] using ha
    have h := weighted_amplitude_of_X hX hq (B := 1) fun k => by
      simpa only [pow_zero, mul_one] using hqBound k
    simpa only [xNorm, hZero, one_mul] using h
  have hChange (a : Amp) : toEnergy c (weightedAmp a left) = weightedAmp a right := by
    funext k
    change p k • ((1 + p k)⁻¹ • a k) = (p k / (1 + p k)) • a k
    rw [smul_smul, div_eq_mul_inv]
  let z := u + toEnergy c u
  have hz : Amplitude z := amplitude_add hu hw
  have hTargetLeft : weightedAmp z left = u := by
    funext k
    change left k • (u k + p k • u k) = u k
    calc
      _ = left k • ((1 + p k) • u k) := by rw [add_smul, one_smul]
      _ = u k := inv_smul_smul₀ (hden k).ne' (u k)
  have hTargetRight : weightedAmp z right = toEnergy c u := by
    rw [← hChange, hTargetLeft]
  let ε (n : ℕ) := ((n : ℝ) + 1)⁻¹
  choose g hg hNear using fun n => annular_approx_amp hz (ε := ε n) (by dsimp [ε]; positivity)
  have hε : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hLimit {q : Space3 → ℝ} (hq : Measurable q) (hqB : ∀ k, |q k| ≤ 1) :
      Tendsto (fun n => ampLp (weightedAmp (g n) q)) atTop (𝓝 (ampLp (weightedAmp z q))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hε
    have hsub : weightedAmp (z - g n) q = weightedAmp z q - weightedAmp (g n) q := by
      funext k
      exact smul_sub (q k) (z k) (g n k)
    have herr := hContract (amplitude_sub hz (hg n).1) hq hqB
    rw [dist_comm, dist_eq_norm, ← ampLp_sub (hContract hz hq hqB).1
      (hContract (hg n).1 hq hqB).1, ← hsub, ampLp_norm herr.1]
    exact herr.2.trans (hNear n).le
  let f (n : ℕ) := weightedAmp (g n) left
  have hf (n : ℕ) : Annular (f n) := by
    apply annular_weight_away (hg n)
    intro m k hk
    exact (contDiffAt_const.add (energyRoot_contDiffAt c m hk)).inv (hden k).ne'
  refine ⟨f, hf, ?_, ?_⟩
  · simpa only [f, hTargetLeft] using hLimit hLeft.measurable hLeftBound
  · simpa only [f, hChange, hTargetRight] using hLimit hRight.measurable hRightBound

end QG.Scalar.Measurements.Stations
