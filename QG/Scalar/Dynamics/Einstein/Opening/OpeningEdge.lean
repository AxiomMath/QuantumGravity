import QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
import QG.Scalar.Laboratory.Newton.Densities.NewtonScaledBump
import QG.Scalar.Laboratory.Newton.Densities.NewtonScaledScreen
import QG.Scalar.Laboratory.Newton.Densities.NewtonTestRescale
import QG.Scalar.Laboratory.Paths.PathExportInverse

/-! The localized order-two estimate for the dilated opening. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Canonical.CellRegion QG.Scalar.Laboratory
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open Canonical.BH.RegularFlow
open Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private edgeTaper_measurable edgePrimeTaper_measurable edgeTaper_zero
  positionBump_abs_le_one from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private dilatedEnergy_eq_weighted from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
open private pathExport_norm_scaled from QG.Scalar.Laboratory.Paths.PathExportInverse

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

private theorem opening_edge_test {t s H : ℝ} (ht : 1 ≤ t) (hs : 0 < s)
    (hts : t^2 ≤ s) (hH : 0 ≤ H) {y : Amp} (hy : X 2 y)
    (hySmall : xNorm 2 y ≤ Real.sqrt H / 4) (hyMass : s * normAmp y^2 ≤ 2 * H) :
    ‖newtonTestPhase t⁻¹ (newtonPhaseDilation hs (trialStrongPoint hy))‖ ≤ 3 * Real.sqrt H := by
  let z := dilatedEnergy s y
  have hzX : X 2 z := (dilatedEnergy_X_of_pos hs hy).1
  have hyA := (amplitude_norm_of_X hy).1
  have hzA := (amplitude_norm_of_X hzX).1
  have hzNormEq : normAmp z = Real.sqrt s * normAmp y := by
    change normAmp (dilatedEnergy s y) = _
    rw [dilatedEnergy_eq_weighted hs, pathExport_norm_scaled hyA hs (Real.sqrt_nonneg _)]
  have hzNorm : normAmp z ≤ 2 * Real.sqrt H := by
    apply (sq_le_sq₀ (show 0 ≤ normAmp z from Real.sqrt_nonneg _) (by positivity)).mp
    rw [hzNormEq, mul_pow, Real.sq_sqrt hs.le, mul_pow, Real.sq_sqrt hH]
    linarith
  let w := weightedAmp y (fun k => ‖k‖^2)
  have hw : Amplitude w ∧ normAmp w ≤ xNorm 2 y := by
    have h := weighted_amplitude_of_X hy (w := fun k => ‖k‖^2) (B := 1) (by fun_prop)
      (fun k => by
        rw [abs_of_nonneg (sq_nonneg _), one_mul, bracket, Real.sq_sqrt (by positivity)]
        linarith)
    simpa only [one_mul] using h
  let A := t^2 * s⁻¹^2 * Real.sqrt s
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hs₁ : 1 ≤ s :=
    (by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one ht 2 : 1 ≤ t^2).trans hts
  have hRoot : Real.sqrt s ≤ s := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hs.le).mp
    rw [Real.sq_sqrt hs.le, pow_two]
    exact le_mul_of_one_le_right hs.le hs₁
  have hA₁ : A ≤ 1 := calc
    A ≤ s * s⁻¹^2 * s := mul_le_mul
      (mul_le_mul_of_nonneg_right hts (sq_nonneg _)) hRoot
      (Real.sqrt_nonneg _) (by positivity)
    _ = 1 := by field_simp
  let u := A • dilate s w
  have hu : Amplitude u := line_valid (dilate_valid hs hw.1) A
  have huNorm : normAmp u ≤ xNorm 2 y := by
    change normAmp (A • dilate s w) ≤ _
    rw [pathExport_norm_scaled hw.1 hs hA]
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) hA₁).trans hw.2
  have hWeight (k : Space3) : 1 + (‖k‖ / t⁻¹)^2 =
      1 + t^2 * s⁻¹^2 * ‖s • k‖^2 := by
    rw [div_inv_eq_mul, norm_smul, Real.norm_of_nonneg hs.le]
    field_simp
  have hSplit : weightedAmp z (fun k => 1 + (‖k‖ / t⁻¹)^2) = z + u := by
    dsimp only [z]
    rw [dilatedEnergy_eq_weighted hs]
    funext k i
    simp only [weightedAmp, hWeight, Pi.smul_apply, Pi.add_apply, Complex.real_smul,
      dilate, u, w, A, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one]
    ring
  have hAdd : normAmp (z + u) ≤ normAmp z + normAmp u := by
    rw [← ampLp_norm (amplitude_add hzA hu), ampLp_add hzA hu, ← ampLp_norm hzA, ← ampLp_norm hu]
    exact norm_add_le _ _
  obtain ⟨_, hNorm⟩ := newton_test_phase_physical t⁻¹ hzX
  rw [newtonPhaseDilation_apply hs hy, ← newton_point_eq hzX, hNorm, hSplit]
  calc
    _ ≤ normAmp z + normAmp u := hAdd
    _ ≤ 2 * Real.sqrt H + Real.sqrt H / 4 := add_le_add hzNorm (huNorm.trans hySmall)
    _ ≤ _ := by linarith [Real.sqrt_nonneg H]

/-- Dilation by the reciprocal opening scale gains its square root after
localization, uniformly over the edge tapers and the center. -/
theorem opening_edge_dilation (c : Constants) :
    ∃ M > (0:ℝ), ∀ (F : Profiles) (j : ℕ) (hj : 3 ≤ j) {q : ℝ} (hq : 1 ≤ q)
      (ℓ : ℝ) (hℓ : 0 < ℓ) {a t s : ℝ} (_ha : 0 < a) (ht : 1 ≤ t) (hs : 0 < s),
      t ≤ ℓ → t^2 ≤ s → ∀ {y : Amp} (hy : X 2 y),
      xNorm 2 y ≤ Real.sqrt (c.mass*a)/4 → s*normAmp y^2 ≤ 2*(c.mass*a) →
      ∀ b : Space3, ‖newtonPhaseDilation (inv_pos.mpr (zero_lt_one.trans_le ht))
        ((newtonEdgeOperators c F j hj hq ℓ hℓ).localize b
          (newtonPhaseDilation hs (trialStrongPoint hy)))‖ ≤
        M * Real.sqrt (c.mass*a) / Real.sqrt t := by
  obtain ⟨B, hB, hBump⟩ := newton_scaled_bump
  obtain ⟨K, _, hInstalled⟩ := newton_bump_bound
  refine ⟨39 * B, by positivity, ?_⟩
  intro F j hj q hq ℓ hℓ a t s ha ht hs hWidth hts y hy hySmall hyMass b
  have ht₀ := zero_lt_one.trans_le ht
  have hℓ₁ := ht.trans hWidth
  have hInv : ℓ⁻¹ ≤ t⁻¹ := inv_anti₀ ht₀ hWidth
  have hθ := edgeTaper_measurable c F j (q := q)
  have hθ₁ := fun k => trialThetaAtLowerEdge_range F j q (omega c 1 k)
  have hθ' := edgePrimeTaper_measurable c j (q := q)
  have hθ'₁ := fun k => trialPrimeThetaAtLowerEdge_range j q (omega c 1 k)
  let x := newtonPhaseDilation hs (trialStrongPoint hy)
  let z := (newtonEdgeOperators c F j hj hq ℓ hℓ).localize b x
  let f := trialEinsteinPositionBump trialPositionBump ℓ b
  obtain ⟨hf₁, hf₂, hf⟩ := hBump hℓ₁ b
  have hScaled (v : Space3) : |f v| ≤ B ∧ ‖fderiv ℝ f v‖ ≤ B * t⁻¹ ∧
      ‖fderiv ℝ (fderiv ℝ f) v‖ ≤ B * (t⁻¹)^2 :=
    ⟨(hf v).1, (hf v).2.1.trans (mul_le_mul_of_nonneg_left hInv hB.le),
      (hf v).2.2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (inv_nonneg.mpr hℓ.le) hInv _) hB.le)⟩
  have he := trialEinsteinInstalledLocalizer_eq (newtonEdgeOperators c F j hj hq ℓ hℓ)
    (((trialPositionBump_contDiff 0).continuous.comp (continuous_id.const_smul ℓ⁻¹)).measurable)
    (fun k => positionBump_abs_le_one (ℓ⁻¹ • k)) (trialPositionBump_scaled_integrable ℓ hℓ)
    hθ hθ₁ (edgeTaper_zero c F j hj hq) hθ' hθ'₁ b (hInstalled ℓ hℓ₁ b) x
  have hTest : ‖newtonTestPhase t⁻¹ z‖ ≤ 13 * B * ‖newtonTestPhase t⁻¹ x‖ :=
    newton_scaled_screen (inv_pos.mpr ht₀) hB.le hf₁ hf₂ hScaled
      hθ (taper_abs hθ₁) hθ' (taper_abs hθ'₁) he
  have hMass : 0 ≤ c.mass * a := mul_nonneg (Real.sqrt_nonneg _) ha.le
  have hInput : ‖newtonTestPhase t⁻¹ x‖ ≤ 3 * Real.sqrt (c.mass*a) :=
    opening_edge_test ht hs hts hMass hy hySmall hyMass
  calc
    _ ≤ Real.sqrt (t⁻¹) * ‖newtonTestPhase t⁻¹ z‖ := newton_test_dilation (inv_pos.mpr ht₀) z
    _ ≤ Real.sqrt (t⁻¹) * (13 * B * (3 * Real.sqrt (c.mass*a))) :=
      mul_le_mul_of_nonneg_left (hTest.trans (mul_le_mul_of_nonneg_left hInput (by positivity)))
        (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_inv, div_eq_mul_inv]; ring

end QG.Scalar.Dynamics.Einstein
