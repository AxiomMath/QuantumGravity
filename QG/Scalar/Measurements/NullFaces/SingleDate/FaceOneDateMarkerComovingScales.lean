import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerFourier
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerConstantMass
/-! Separate the three annular legs and the total-momentum bump after
identifying the constant fibre normalization. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open scoped ContDiff

namespace QG.Scalar.Laboratory

open QG.Scalar.Binding.PressureFillingMomentumBump
open private margin from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingMomentumBump
open private markerWidth from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCorrelatedMarker
open private markerComovingArg from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerFourier
private theorem markerMomentumBump_rescale {ρ : ℝ} (hρ : 0 < ρ) (q : Space3) :
    momentumBump ρ q = momentumBump 1 (ρ⁻¹ • q) := by
  simp only [momentumBump, margin, inv_one, one_pow, one_mul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), mul_pow]

def oneDateMarkerBumpMass (ρ : ℝ) : ℝ := ∫ q, momentumBump ρ q ^ 2

theorem oneDateMarkerBumpMass_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < oneDateMarkerBumpMass ρ := by
  have hC : HasCompactSupport (fun q => momentumBump ρ q ^ 2) := by
    rw [show (fun q => momentumBump ρ q ^ 2) = momentumBump ρ * momentumBump ρ from
      funext fun _ => pow_two _]
    exact (momentumBump_hasCompactSupport hρ).mul_right
  have hSmooth := (momentumBump_smooth ρ).continuous.pow 2
  exact integral_pos_of_integrable_nonneg_nonzero hSmooth (hSmooth.integrable_of_hasCompactSupport hC)
    (fun _ => sq_nonneg _) (pow_ne_zero _ ((momentumBump_pos_iff hρ 0).2 (by simpa)).ne')

theorem oneDateMarkerBumpMass_scale {ρ : ℝ} (hρ : 0 < ρ) :
    oneDateMarkerBumpMass ρ = ρ ^ 3 * oneDateMarkerBumpMass 1 := by
  unfold oneDateMarkerBumpMass
  simp_rw [fun q => markerMomentumBump_rescale hρ q]
  let f := fun q : Space3 => momentumBump 1 q ^ 2
  change (∫ q, f (ρ⁻¹ • q)) = _
  rw [Measure.integral_comp_smul_of_nonneg volume f (ρ⁻¹) (hR := inv_nonneg.mpr hρ.le), smul_eq_mul]
  simp only [Space3, finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv]
  rfl

/-- The scalar multiplier after changing to the comoving Cartesian chart
is uniformly bounded for the prescribed momentum radius. -/
def oneDateMarkerComovingFactor (a ρ : ℝ) : ℝ :=
  Real.sqrt (a⁻¹ ^ Module.finrank ℝ OneDateMarkerCartesian) /
    Real.sqrt (oneDateMarkerBumpMass ρ) / Real.sqrt (oneDateMarkerMass a 0)

private theorem oneDateMarkerMass_coarseLower : ∃ d > (0 : ℝ), ∀ a, 1 ≤ a →
    d * (a⁻¹) ^ 6 ≤ oneDateMarkerMass a 0 := by
  let B := Real.exp (-(4/3 : ℝ)) ^ 2 / 40
  let d := 8 * Real.pi ^ 2 * B ^ 3
  refine ⟨d, by positivity, fun a ha => ?_⟩
  have hp : 0 < a := zero_lt_one.trans_le ha
  have hR : a⁻¹ ≤ a ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
  have hW : a⁻¹ / 20 ≤ markerWidth a := by
    rw [markerWidth, mul_inv_rev, ← Real.rpow_neg hp.le, div_eq_mul_inv, ← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ha (by norm_num)) (by norm_num)
  have hI : B * (a⁻¹) ^ 2 ≤ ∫ v in Ioi (0 : ℝ), v * Body.marker a false v ^ 2 := by
    apply le_trans _ (oneDateMarkerRadialMoment_lower ha)
    calc
      _ = Real.exp (-(4/3 : ℝ)) ^ 2 * (a⁻¹ / 2) * (a⁻¹ / 20) := by dsimp only [B]; ring
      _ ≤ _ := by gcongr
  rw [oneDateMarkerMass_exact ha (q := 0) (by rw [norm_zero]; positivity)]
  calc
    _ = 8 * Real.pi ^ 2 * (B * (a⁻¹) ^ 2) ^ 3 := by dsimp only [d]; ring
    _ ≤ _ := by gcongr

/-- The coarse radial lower bound and the exact three-dimensional bump
scaling already compensate the nine-dimensional Jacobian. -/
theorem oneDateMarkerComovingFactor_bound : ∃ K ≥ (0 : ℝ), ∀ a ρ : ℝ, 1 ≤ a → a⁻¹ ≤ ρ →
    |oneDateMarkerComovingFactor a ρ| ≤ K := by
  obtain ⟨d, hd, hMass⟩ := oneDateMarkerMass_coarseLower
  let E := oneDateMarkerBumpMass 1
  have hE : 0 < E := oneDateMarkerBumpMass_pos (by norm_num)
  refine ⟨Real.sqrt ((d * E)⁻¹), by positivity, fun a ρ ha hρ => ?_⟩
  have hA : 0 < a⁻¹ := inv_pos.mpr (zero_lt_one.trans_le ha)
  have hρ' : 0 < ρ := hA.trans_le hρ
  have hM : 0 < oneDateMarkerMass a 0 := (mul_pos hd (pow_pos hA 6)).trans_le (hMass a ha)
  have hR := oneDateMarkerBumpMass_pos hρ'
  have hProd : (d * E) * (a⁻¹)^9 ≤ oneDateMarkerBumpMass ρ * oneDateMarkerMass a 0 := by
    rw [oneDateMarkerBumpMass_scale hρ']
    change (d * E) * (a⁻¹)^9 ≤ ρ^3 * E * oneDateMarkerMass a 0
    calc
      _ = ((a⁻¹)^3 * E) * (d * (a⁻¹)^6) := by ring
      _ ≤ _ := by gcongr; exact hMass a ha
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs, Real.sq_sqrt (inv_nonneg.mpr (mul_nonneg hd.le hE.le)), oneDateMarkerComovingFactor,
    div_pow, div_pow, Real.sq_sqrt hR.le, Real.sq_sqrt hM.le,
    Real.sq_sqrt (pow_nonneg hA.le _)]
  have hdim : Module.finrank ℝ OneDateMarkerCartesian = 9 := by simp [OneDateMarkerCartesian, finrank_euclideanSpace]
  rw [hdim, div_div, div_le_iff₀ (mul_pos hR hM), inv_mul_eq_div, le_div_iff₀ (mul_pos hd hE)]
  simpa only [mul_comm] using hProd

/-- A fixed Cartesian triple carries the original radial factors on each
leg and one total-momentum bump. The fibre normalization is a scalar. -/
theorem oneDateMarkerComoving_factor {a ρ : ℝ} (ha : 1 ≤ a) (hρ : 0 < ρ)
    (hw : ρ ≤ (20 * a ^ (3 / 4 : ℝ))⁻¹) (p : OneDateMarkerCartesian) :
    oneDateMarkerComovingValue a ρ p =
      (oneDateMarkerComovingFactor a ρ *
        (momentumBump 1 ((ρ⁻¹ * a⁻¹) • ∑ i, oneDateMarkerCartesianChart p i) *
          ∏ i, Body.marker a false ‖a⁻¹ • oneDateMarkerCartesianChart p i‖) : ℝ) := by
  let q := ∑ i, markerComovingArg a p i
  have hLeg (i : Fin 3) : markerComovingArg a p i = a⁻¹ • oneDateMarkerCartesianChart p i := by
    rw [markerComovingArg, map_smul, Pi.smul_apply]
  have hq : q = a⁻¹ • ∑ i, oneDateMarkerCartesianChart p i := by simp [q, hLeg, Finset.smul_sum]
  have hF : oneDateMarkerEnvelope ρ q / Real.sqrt (oneDateMarkerMass a q) =
      momentumBump ρ q / Real.sqrt (oneDateMarkerBumpMass ρ) / Real.sqrt (oneDateMarkerMass a 0) := by
    by_cases hb : momentumBump ρ q = 0
    · simp [oneDateMarkerEnvelope, hb]
    · have hq' := (momentumBump_pos_iff hρ q).mp (lt_of_le_of_ne (momentumBump_nonneg ρ q) (Ne.symm hb))
      rw [oneDateMarkerMass_eq_zeroFibre ha (hq'.le.trans hw)]
      rfl
  rw [oneDateMarkerComovingValue, oneDateMarkerWave_formula, oneDateMarkerComovingFactor]
  change ((Real.sqrt (a⁻¹ ^ Module.finrank ℝ OneDateMarkerCartesian) *
    (oneDateMarkerEnvelope ρ q * (∏ i, Body.marker a false ‖markerComovingArg a p i‖) /
      Real.sqrt (oneDateMarkerMass a q)) : ℝ) : ℂ) = _
  congr 1
  rw [show oneDateMarkerEnvelope ρ q * (∏ i, Body.marker a false ‖markerComovingArg a p i‖) /
    Real.sqrt (oneDateMarkerMass a q) =
      (oneDateMarkerEnvelope ρ q / Real.sqrt (oneDateMarkerMass a q)) *
        (∏ i, Body.marker a false ‖markerComovingArg a p i‖) by ring]
  rw [hF, markerMomentumBump_rescale hρ q, hq, smul_smul]
  simp only [hLeg]
  ring

end QG.Scalar.Laboratory
