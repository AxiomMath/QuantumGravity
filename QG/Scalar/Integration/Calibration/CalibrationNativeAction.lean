import QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
import QG.Scalar.Integration.Calibration.FittedCalibrationResidual

/-! The degree-one native stationary action on the full receiver packet. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH QG.Canonical QG.Canonical.BH QG.Geometry QG.Scalar.Geometry

open private dilatedEnergy_eq_weighted from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation

/-- Native conversion to energy coordinates agrees almost everywhere
in Fourier Lebesgue measure with the physical dilation in every slot. -/
theorem native_toEnergy_eq_dilated {R : ℝ} (hR : 0 < R) (j : ℕ) (y : Amp) :
    toEnergy units (native R j y) =ᵐ[volume] dilatedEnergy (R / r j) y := by
  let L := R / r j
  have hL : 0 < L := div_pos hR (by unfold r; positivity)
  have hQ := Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne'
  have hy := hQ.ae (energy_amp_ae y)
  rw [dilatedEnergy_eq_weighted hL]
  filter_upwards [hy] with k hk
  change toEnergy units (toAmp units y) (L • k) = y (L • k) at hk
  funext i
  have hz := congrFun hk i
  change (Real.sqrt (units.hbar * ‖k‖)) •
      (L • ((L ^ (3/2 : ℝ) : ℝ) * toAmp units y (L • k) i)) =
      Real.sqrt L • ((L ^ (3/2 : ℝ) : ℝ) * y (L • k) i)
  change Real.sqrt (units.hbar * ‖L • k‖) • toAmp units y (L • k) i = y (L • k) i at hz
  rw [← hz, norm_smul, Real.norm_of_nonneg hL.le,
    show units.hbar * (L * ‖k‖) = L * (units.hbar * ‖k‖) by ring, Real.sqrt_mul hL.le]
  simp only [Complex.real_smul, Complex.ofReal_mul]
  have hSq : (↑(Real.sqrt L) : ℂ) * ↑(Real.sqrt L) = ↑L := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hL.le]
  rw [← hSq]
  ring

/-- Transport the full unsourced stationary equation to the native
packet on its original choice of auxiliary variables. -/
theorem calibrationNative_stationary {R : ℝ} (hR : 0 < R) (j : ℕ)
    {y : Amp} {a : Aux} (h : Energy.Stationary units y 0 a) :
    Energy.Stationary units (toEnergy units (native R j y)) 0 (dilatedAux (R / r j) a) :=
  stationary_congr (native_toEnergy_eq_dilated hR j y).symm
    (stationary_dilated (div_pos hR (by unfold r; positivity)) h)

/-- Native row normalization exactly recovers the source action on
the transported auxiliary, including for nonradial perturbations. -/
theorem calibrationNative_action {R : ℝ} (hR : 0 < R) (j : ℕ) (y : Amp) (a : Aux) :
    (r j / R) * Energy.action units (toEnergy units (native R j y)) 0
      (dilatedAux (R / r j) a) = Energy.action units y 0 a := by
  have hr : 0 < r j := by unfold r; positivity
  rw [action_congr units (native_toEnergy_eq_dilated hR j y),
    action_dilated (div_pos hR hr), ← mul_assoc]
  have hm : r j / R * (R / r j) = 1 := by field_simp
  rw [hm, one_mul]

/-- The normalized error in a supplied row has the exact same value
and directional derivatives as its native spectral residual multiplied
by the row's physical normalization. -/
theorem calibrationNative_residual {R : ℝ} (hR : 0 < R) (j : ℕ) (b : Fits)
    {E : Type*} (y : E → Amp) (a : E → Aux) :
    (fun z => (r j / R) * b.energy j (native R j (y z)) -
      Energy.action units (y z) 0 (a z)) =
    fun z => (r j / R) * (b.energy j (native R j (y z)) -
      Energy.action units (toEnergy units (native R j (y z))) 0 (dilatedAux (R / r j) (a z))) := by
  funext z
  rw [mul_sub, calibrationNative_action hR]

theorem calibrationGate_active_bounds (s : Schedule) {R u e E : ℝ}
    (hR : 0 < R) (he : 0 < e) (hBounds : u ∈ Icc e E) {j : ℕ}
    (hActive : s.χ j (R * u) ≠ 0) :
    r j ∈ Icc (R * e / 2) (2 * R * E) ∧
      R / r j ∈ Icc (1 / (2 * E)) (2 / e) := by
  have hj : 0 < r j := by unfold r; positivity
  have hE : 0 < E := he.trans_le (hBounds.1.trans hBounds.2)
  have hs := (s.support j).2.1 (subset_tsupport _ hActive)
  have hl : R * e / 2 ≤ r j := by
    linarith [hs.2, mul_le_mul_of_nonneg_left hBounds.1 hR.le]
  have hu : r j ≤ 2 * R * E := by
    linarith [hs.1, mul_le_mul_of_nonneg_left hBounds.2 hR.le]
  refine ⟨⟨hl, hu⟩, ⟨?_, ?_⟩⟩
  · apply (div_le_div_iff₀ (by positivity : 0 < 2 * E) hj).2
    nlinarith only [hu]
  · apply (div_le_div_iff₀ hj he).2
    linarith

/-- Every contributing native row is late, and each row normalization
is bounded above, uniformly on a positive bounded physical energy set. -/
theorem calibrationGate_eventually_native (s : Schedule) {e E : ℝ} (he : 0 < e)
    (N : ℕ) :
    ∀ᶠ R : ℝ in atTop, 0 < R ∧ ∀ u ∈ Icc e E, ∀ j,
      s.χ j (R * u) ≠ 0 → N ≤ j ∧ r j / R ≤ 2 * E := by
  filter_upwards [eventually_gt_atTop (2 * r N / e), eventually_gt_atTop (0 : ℝ)]
    with R hLarge hR
  refine ⟨hR, fun u hu j hj => ?_⟩
  have hBounds := (calibrationGate_active_bounds s hR he hu hj).1
  have hn : r N < r j := by
    have h := (div_lt_iff₀ he).mp hLarge
    linarith [hBounds.1]
  have hmono : Monotone r := pow_right_mono₀ (by norm_num)
  exact ⟨le_of_not_gt fun h => (not_lt_of_ge (hmono h.le)) hn,
    (div_le_iff₀ hR).2 (by linarith [hBounds.2])⟩

end QG.Scalar.Integration
