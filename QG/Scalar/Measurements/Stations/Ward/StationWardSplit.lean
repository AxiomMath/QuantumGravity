import QG.Scalar.Measurements.Stations.Rays.StationCutIdentify

/-! Complementary weak estimates give an unweighted amplitude bound. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Boson QG.Scalar.Geometry

namespace QG.Scalar.Measurements.Stations

open private normAmp_weighted_le from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private annular_weight_away energyRoot_contDiffAt from QG.Scalar.Fields.Reconstruction.ReconstructRank

set_option autoImplicit false

theorem stationWardSplit (c : Constants) {z : Amp} (hz : Amplitude z)
    {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (h : ∀ f, Annular f → |(pairAmp f z).im| ≤ L * normAmp (toEnergy c f))
    (g : ∀ f, Annular f → |(pairAmp (toEnergy c f) z).im| ≤ M * normAmp f) :
    normAmp z ≤ L + M := by
  let p (k : Space3) := Real.sqrt (c.hbar * ‖k‖)
  let ψ (k : Space3) := (1 + p k)⁻¹
  let χ (k : Space3) := p k * ψ k
  have hp (k : Space3) : 0 ≤ p k := Real.sqrt_nonneg _
  have hden (k : Space3) : 0 < 1 + p k :=
    zero_lt_one.trans_le (le_add_of_nonneg_right (hp k))
  have hpMeas : Measurable p := by dsimp only [p]; fun_prop
  have hψMeas : Measurable ψ := (measurable_const.add hpMeas).inv
  have hχMeas : Measurable χ := hpMeas.mul hψMeas
  have hψBound (k : Space3) : |ψ k| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr (hden k) : 0 < ψ k)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (hp k))
  have hχBound (k : Space3) : |χ k| ≤ 1 := by
    change |p k * (1 + p k)⁻¹| ≤ 1
    rw [← div_eq_mul_inv, abs_of_nonneg (div_nonneg (hp k) (hden k).le)]
    exact (div_le_one (hden k)).mpr (le_add_of_nonneg_left zero_le_one)
  apply normAmp_le_of_annular_im_bound hz (add_nonneg hL hM)
  intro f hf
  let u := weightedAmp f ψ
  have hu : Annular u := annular_weight_away hf fun m k hk =>
    (contDiffAt_const.add (energyRoot_contDiffAt c m hk)).inv (hden k).ne'
  have hWeight : toEnergy c u = weightedAmp f χ := by
    funext k
    exact smul_smul (p k) (ψ k) (f k)
  have hSplit : u + toEnergy c u = f := by
    funext k
    have hCoeff : ψ k + p k * ψ k = 1 := calc
      _ = (1 + p k) * ψ k := by ring
      _ = 1 := mul_inv_cancel₀ (hden k).ne'
    change ψ k • f k + p k • (ψ k • f k) = f k
    rw [smul_smul, ← add_smul, hCoeff, one_smul]
  have hLow : normAmp u ≤ normAmp f := by
    simpa only [one_mul] using normAmp_weighted_le hf.1 hψMeas zero_le_one hψBound
  have hHigh : normAmp (toEnergy c u) ≤ normAmp f := by
    rw [hWeight]
    simpa only [one_mul] using normAmp_weighted_le hf.1 hχMeas zero_le_one hχBound
  have hPair : pairAmp f z = pairAmp u z + pairAmp (toEnergy c u) z := calc
    _ = pairAmp (u + toEnergy c u) z := congrArg (fun v => pairAmp v z) hSplit.symm
    _ = _ := pair_add_left hu.1 (stationAnnularEnergy c hu).1 hz
  rw [← pair_conj f z, Complex.conj_im, abs_neg, hPair, Complex.add_im]
  calc
    _ ≤ |(pairAmp u z).im| + |(pairAmp (toEnergy c u) z).im| := abs_add_le _ _
    _ ≤ L * normAmp (toEnergy c u) + M * normAmp u := add_le_add (h u hu) (g u hu)
    _ ≤ L * normAmp f + M * normAmp f := add_le_add
      (mul_le_mul_of_nonneg_left hHigh hL) (mul_le_mul_of_nonneg_left hLow hM)
    _ = (L + M) * normAmp f := (add_mul _ _ _).symm

end QG.Scalar.Measurements.Stations
