import QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionCappedStage

/-! Registered active headroom, centre uniformity and the exact correction identity. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.PhysicalCorrectionRegisteredPrices
open ScalarModel ScalarModel.BH Boson Boson.Removal Recognition QG.Spectral QG.Scalar.Fields
open NativeCountPair NativeTranslatedPairFit PhysicalEnergyWindow PhysicalCorrectionCappedRemoval
open PhysicalCorrectionSeed PhysicalCorrectionCappedStage
open private ampDensity from QG.Scalar.Geometry.CalibrationNative.PhysicalEnergyWindow

/-- The same centre price works at every spatial translation of the physical label. -/
theorem additiveCentreMean_translate (w : Space3 → ℝ) (f : Amp) (y : Space3) :
    additiveCentreMean w (DS.translate y f) = additiveCentreMean w f := by
  unfold additiveCentreMean
  apply integral_congr_ae
  exact Eventually.of_forall fun k => by
    simp only [ampDensity, DS.translate, Pi.smul_apply, smul_eq_mul, norm_mul,
      show ∀ t : ℝ, ‖cis t‖ = 1 from Complex.norm_exp_I_mul_ofReal, one_mul]

/-- The one-particle weight contributes a subpower coefficient on the stage schedule. -/
theorem active_weight_root_subpower (s : Schedule) :
    subpower atTop r (fun j => Real.sqrt (activeWeightBound s j)) 0 := by
  have hBand := s.slow s.band (by simp)
  intro ε hε
  filter_upwards [hBand.2.1 ε hε] with j hj
  have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
  have h₀ := (hBand.2.2 j).le
  rw [abs_of_nonneg (Real.sqrt_nonneg _), activeWeightBound, ← div_pow,
    Real.sqrt_sq (div_nonneg h₀ (zero_le_one.trans hr))]
  exact (div_le_self h₀ hr).trans ((le_abs_self _).trans hj)

/-- The exact active-window defect on the displaced number-graph ball.
The drift and quadratic tilt use the same active mean as the weighted label. -/
theorem canonical_shifted_active_error {c : Constants} {x : Realized c}
    {s : Schedule} {J : ℝ} {guard : Guard.Cut x s J} (W : QG.Canonical.BH.Windows guard)
    (j : ℕ) {t K G : ℝ} (ht : 0 ≤ t) (hSmall : t * activeWeightBound s j ≤ 1/8)
    (hK : 0 ≤ K) {f : Amp} (hf : Amplitude f) {p : ℕ} {v : x.H.E}
    (hv : x.F.number.graphBound p v G) :
    let E := W.energy.window (W.activeEnergy j) j 1
    let μ := additiveCentreMean (activeWeight c s j) f
    ‖E (x.F.D f v) - x.F.D f v‖ ≤
      ((1+K)^(-(p : ℝ)) + Real.exp (-(t*(W.energy.edge j - μ)) +
        7*t*(t*activeWeightBound s j)*μ + K)) * G :=
  displaced_active_energy_window_le W j ht hSmall hK hf hv

/-- The exact compressed matrix entry of the installed structured seed.
The equality selecting that seed is the registration premise. -/
theorem canonical_registered_correction_entry {c : Constants} {x : Realized c}
    {s : Schedule} {J : ℝ} {guard : Guard.Cut x s J} (W : QG.Canonical.BH.Windows guard)
    (j : ℕ) {ι : Type*} [Fintype ι] (A : RegularCutPairAnalysis x.H ι)
    (M : Op x.H) (B V : x.H.E →L[ℂ] RemovalSpace)
    (hInstalled :
      let S := NativeAntiWickOperator.sectors x.F
      let T := W.energy.window (W.activeEnergy j) j 1
      W.correction j = T * correctionSeed S c.hbar (length c (r j)) M B V A * T)
    (u v : x.H.E) :
    let S := NativeAntiWickOperator.sectors x.F
    let T := W.energy.window (W.activeEnergy j) j 1
    let C (i k : ι) (q : x.H.E) (y : Space3) := spatialTranslation S c.hbar y (A i k (T q) y)
    ⟪u, W.correction j v⟫_ℂ = (((length c (r j))^3)⁻¹ : ℝ) • ∑ i, ∑ k, ∫ y : Space3,
      ⟪C i k u y, M (C i k v y)⟫_ℂ +
        ⟪B (C i k u y), V (C i k v y)⟫_ℂ + ⟪V (C i k u y), B (C i k v y)⟫_ℂ := by
  intro S T C
  change W.correction j = T * correctionSeed S c.hbar (length c (r j)) M B V A * T at hInstalled
  rw [hInstalled]
  exact correctionSeed_narrow_entry S c.hbar (length c (r j)) M B V A T
    (plateauWindow_spec W.energy (W.activeEnergy j) j 1).1 u v

end QG.Scalar.Geometry.PhysicalCorrectionRegisteredPrices
