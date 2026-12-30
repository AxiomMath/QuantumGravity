import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.FlatMarkerEnvelope
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerCollar

/-! The normalized plateau marker in the reference Cartesian coordinates. -/

noncomputable section
open Filter MeasureTheory Set LineDeriv QG.ScalarModel QG.ScalarModel.BH
open scoped ContDiff SchwartzMap FourierTransform

namespace QG.Scalar.Microscopic.FlatMarkerComoving

open QG.Scalar.Laboratory
open FlatMarkerEnvelope
open private markerComovingArg from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerFourier
open private oneDateMarkerMass_coarseLower from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerComovingScales
open private markerRadial_smooth from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerSmooth
open private markerDerivative from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerSpatialTail

def flatComovingValue (a ρ : ℝ) (p : OneDateMarkerCartesian) : ℂ :=
  ((Real.sqrt (a⁻¹ ^ Module.finrank ℝ OneDateMarkerCartesian) *
    oneDateMarkerWave a (flatEnvelope ρ) (markerComovingArg a p) : ℝ) : ℂ)

def flatFactor (a ρ : ℝ) : ℝ :=
  Real.sqrt (a⁻¹ ^ Module.finrank ℝ OneDateMarkerCartesian) /
    Real.sqrt (envelopeMass ρ) / Real.sqrt (oneDateMarkerMass a 0)

theorem flatFactor_bound : ∃ K ≥ (0 : ℝ), ∀ a ρ : ℝ, 1 ≤ a → a⁻¹ ≤ ρ →
    |flatFactor a ρ| ≤ K := by
  obtain ⟨d, hd, hMass⟩ := oneDateMarkerMass_coarseLower
  let E := envelopeMass 1
  have hE : 0 < E := envelopeMass_one_pos
  refine ⟨Real.sqrt ((d * E)⁻¹), by positivity, fun a ρ ha hρ => ?_⟩
  have hA : 0 < a⁻¹ := inv_pos.mpr (zero_lt_one.trans_le ha)
  have hρ' : 0 < ρ := hA.trans_le hρ
  have hM : 0 < oneDateMarkerMass a 0 := (mul_pos hd (pow_pos hA 6)).trans_le (hMass a ha)
  have hR := envelopeMass_pos hρ'
  have hProd : (d * E) * (a⁻¹)^9 ≤ envelopeMass ρ * oneDateMarkerMass a 0 := by
    rw [envelopeMass_scale hρ']
    change (d * E) * (a⁻¹)^9 ≤ ρ^3 * E * oneDateMarkerMass a 0
    calc
      _ = ((a⁻¹)^3 * E) * (d * (a⁻¹)^6) := by ring
      _ ≤ _ := by gcongr; exact hMass a ha
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs, Real.sq_sqrt (inv_nonneg.mpr (mul_nonneg hd.le hE.le)), flatFactor,
    div_pow, div_pow, Real.sq_sqrt hR.le, Real.sq_sqrt hM.le,
    Real.sq_sqrt (pow_nonneg hA.le _)]
  have hdim : Module.finrank ℝ OneDateMarkerCartesian = 9 := by simp [OneDateMarkerCartesian, finrank_euclideanSpace]
  rw [hdim, div_div, div_le_iff₀ (mul_pos hR hM), inv_mul_eq_div, le_div_iff₀ (mul_pos hd hE)]
  simpa only [mul_comm] using hProd

/-- A fixed Cartesian triple carries the original radial factors on each
leg and one total-momentum bump. The fibre normalization is a scalar. -/
theorem flatComovingFactorization {a ρ : ℝ} (ha : 1 ≤ a) (hρ : 0 < ρ)
    (hw : ρ ≤ (20 * a ^ (3 / 4 : ℝ))⁻¹) (p : OneDateMarkerCartesian) :
    flatComovingValue a ρ p =
      (flatFactor a ρ *
        (plateau ((ρ⁻¹ * a⁻¹) • ∑ i, oneDateMarkerCartesianChart p i) *
          ∏ i, Body.marker a false ‖a⁻¹ • oneDateMarkerCartesianChart p i‖) : ℝ) := by
  let q := ∑ i, markerComovingArg a p i
  have hLeg (i : Fin 3) : markerComovingArg a p i = a⁻¹ • oneDateMarkerCartesianChart p i := by
    rw [markerComovingArg, map_smul, Pi.smul_apply]
  have hq : q = a⁻¹ • ∑ i, oneDateMarkerCartesianChart p i := by simp [q, hLeg, Finset.smul_sum]
  have hF : flatEnvelope ρ q / Real.sqrt (oneDateMarkerMass a q) =
      plateau (ρ⁻¹ • q) / Real.sqrt (envelopeMass ρ) / Real.sqrt (oneDateMarkerMass a 0) := by
    by_cases hb : plateau (ρ⁻¹ • q) = 0
    · simp [flatEnvelope, hb]
    · have hNonzero : flatEnvelope ρ q ≠ 0 := div_ne_zero hb
        (Real.sqrt_pos.mpr (envelopeMass_pos hρ)).ne'
      have hq' := flatEnvelope_radius hρ hNonzero
      rw [oneDateMarkerMass_eq_zeroFibre ha (hq'.le.trans hw)]
      rfl
  rw [flatComovingValue, oneDateMarkerWave_formula, flatFactor]
  change ((Real.sqrt (a⁻¹ ^ Module.finrank ℝ OneDateMarkerCartesian) *
    (flatEnvelope ρ q * (∏ i, Body.marker a false ‖markerComovingArg a p i‖) /
      Real.sqrt (oneDateMarkerMass a q)) : ℝ) : ℂ) = _
  congr 1
  rw [show flatEnvelope ρ q * (∏ i, Body.marker a false ‖markerComovingArg a p i‖) /
    Real.sqrt (oneDateMarkerMass a q) =
      (flatEnvelope ρ q / Real.sqrt (oneDateMarkerMass a q)) *
        (∏ i, Body.marker a false ‖markerComovingArg a p i‖) by ring]
  rw [hF, hq, smul_smul]
  simp only [hLeg]
  ring

def flatComoving {a ρ : ℝ} (ha : 1 ≤ a) (hρ : 0 < ρ)
    (hw : ρ < (20 * a ^ (3 / 4 : ℝ))⁻¹) : 𝓢(OneDateMarkerCartesian, ℂ) := by
  have hp : 0 < a := zero_lt_one.trans_le ha
  let e := (Homeomorph.smulOfNeZero (α := OneDateMarkerCartesian) a⁻¹ (inv_ne_zero hp.ne')).trans
    oneDateMarkerCartesianChart.toHomeomorph
  have hReal : HasCompactSupport (oneDateMarkerWave a (flatEnvelope ρ) ∘ e) :=
    (oneDateMarkerWave_compact hp _).comp_homeomorph e
  have hC : HasCompactSupport (flatComovingValue a ρ) :=
    (hReal.mul_left (f := fun _ => Real.sqrt (a⁻¹ ^ Module.finrank ℝ OneDateMarkerCartesian))).comp_left
      Complex.ofReal_zero
  have hD : ContDiff ℝ ∞ (flatComovingValue a ρ) := by
    have hEq : flatComovingValue a ρ = fun p =>
        ((flatFactor a ρ *
          (plateau ((ρ⁻¹ * a⁻¹) • ∑ i, oneDateMarkerCartesianChart p i) *
            ∏ i, Body.marker a false ‖a⁻¹ • oneDateMarkerCartesianChart p i‖) : ℝ) : ℂ) :=
      funext (flatComovingFactorization ha hρ hw.le)
    rw [hEq]
    have hTotal : ContDiff ℝ ∞ (fun p : OneDateMarkerCartesian =>
        (ρ⁻¹ * a⁻¹) • ∑ i, oneDateMarkerCartesianChart p i) := by
      fun_prop
    have hLeg (i : Fin 3) : ContDiff ℝ ∞ (fun p : OneDateMarkerCartesian =>
        Body.marker a false ‖a⁻¹ • oneDateMarkerCartesianChart p i‖) :=
      (markerRadial_smooth ha).comp (by fun_prop)
    exact Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul ((plateau_smooth.comp hTotal).mul (contDiff_prod fun i _ => hLeg i)))
  exact hC.toSchwartzMap hD

theorem flatComoving_tail {a ρ b : ℝ} (ha : 1 ≤ a) (hρ : 0 < ρ)
    (hw : ρ < (20 * a ^ (3 / 4 : ℝ))⁻¹) (hb : 0 < b) (j : ℕ) :
    let f := flatComoving ha hρ hw
    (2 * Real.pi * b) ^ (2 * j) *
      (∫ x in {x : OneDateMarkerCartesian | ∃ i : Fin 3 × Fin 3, b ≤ |x i|}, ‖𝓕⁻ f x‖ ^ 2) ≤
        ∑ i : Fin 3 × Fin 3, ∫ p, ‖((lineDerivOp (EuclideanSpace.single i (1 : ℝ)))^[j] f) p‖ ^ 2 := by
  simpa only [markerDerivative, EuclideanSpace.inner_single_right, RCLike.conj_to_real,
    one_mul] using oneDateMarkerSpatialTail (fun i : Fin 3 × Fin 3 => EuclideanSpace.single i (1 : ℝ))
    (flatComoving ha hρ hw) hb j

end QG.Scalar.Microscopic.FlatMarkerComoving
