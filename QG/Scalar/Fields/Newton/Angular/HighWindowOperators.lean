import QG.Scalar.Fields.Newton.Angular.HighWindowDilation
import QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
import QG.Scalar.Laboratory.Newton.Densities.NewtonCenterGram

/-! Rescaled lower-edge tapers, centre mass and the two removal Grams. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open QG.Scalar.Geometry (dilatedEnergy)
open Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open Canonical.BH.RegularFlow (coordinates)
open private edgeTaper_measurable edgePrimeTaper_measurable edgeTaper_zero positionBump_abs_le_one
  from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
open private trialStageTheta_prime_support from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageTaylor
open private trialOmega_continuous from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor
open private realMultiplier realMultiplier_physical weighted_X from QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyMultiplier
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private theorem pullback_measurable (s : ℝ) {f : Space3 → ℝ} (hf : Measurable f) :
    Measurable (fun k => f (s⁻¹ • k)) :=
  hf.comp (continuous_id.const_smul s⁻¹).measurable

private theorem pullback_zero {s R : ℝ} (hs : 0 < s) {f : Space3 → ℝ}
    (hf : ∀ k ∉ Metric.closedBall (0 : Space3) R, f k = 0) :
    ∀ k ∉ Metric.closedBall (0 : Space3) (s * R), f (s⁻¹ • k) = 0 := by
  intro k hk
  apply hf
  intro h
  apply hk
  rw [Metric.mem_closedBall, dist_zero_right] at h ⊢
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)] at h
  rw [← div_eq_inv_mul] at h
  exact ((div_le_iff₀ hs).mp h).trans_eq (mul_comm R s)

section Tapers

variable (c : Constants) (F : Profiles) (j : ℕ) {q s : ℝ}

local notation "R" => 2 * bandScale j ^ 16 / c.length
local notation "θs" => fun k : Space3 => trialThetaAtLowerEdge F j q (omega c 1 (s⁻¹ • k))
local notation "θs'" => fun k : Space3 => trialPrimeThetaAtLowerEdge j q (omega c 1 (s⁻¹ • k))

/-- The installed tapers pulled back by reciprocal scaling are measurable,
take values in the unit interval, and vanish outside the scaled ball. -/
theorem high_window_taper_hypotheses (hj : 3 ≤ j) (hq : 1 ≤ q) (hs : 0 < s) :
    Measurable θs ∧ (∀ k, θs k ∈ Icc (0 : ℝ) 1) ∧
      (∀ k ∉ Metric.closedBall (0 : Space3) (s * R), θs k = 0) ∧
    Measurable θs' ∧ (∀ k, θs' k ∈ Icc (0 : ℝ) 1) ∧
      (∀ k ∉ Metric.closedBall (0 : Space3) (s * R), θs' k = 0) := by
  have hPrime : ∀ k ∉ Metric.closedBall (0 : Space3) R,
      trialPrimeThetaAtLowerEdge j q (omega c 1 k) = 0 := by
    intro k hk
    by_contra hn
    exact hk (trialStageTheta_prime_support (c := c) j
      (trialPrimeThetaAtLowerEdge_support j hq) hn)
  exact ⟨pullback_measurable s (edgeTaper_measurable c F j (q := q)),
    fun k => trialThetaAtLowerEdge_range F j q (omega c 1 (s⁻¹ • k)),
    pullback_zero hs (edgeTaper_zero c F j hj hq),
    pullback_measurable s (edgePrimeTaper_measurable c j (q := q)),
    fun k => trialPrimeThetaAtLowerEdge_range j q (omega c 1 (s⁻¹ • k)),
    pullback_zero hs hPrime⟩

/-- Inverse Fourier evaluation and screened localization at width `ℓ / s`,
with both installed tapers pulled back and momentum radius multiplied by `s`. -/
def highWindowOperators (hj : 3 ≤ j) (hq : 1 ≤ q) (ℓ : ℝ) (hℓ : 0 < ℓ) (hs : 0 < s) :
    TrialEinsteinCenterOperators trialPositionBump θs θs' (ℓ / s) (s * R) := by
  let g (k : Space3) := trialPositionBump ((ℓ / s)⁻¹ • k)
  have hg : Measurable g :=
    ((trialPositionBump_contDiff 0).continuous.comp
      (continuous_id.const_smul (ℓ / s)⁻¹)).measurable
  obtain ⟨hθ, hθ₁, hθR, hθ', hθ'₁, hθ'R⟩ := high_window_taper_hypotheses c F j hj hq hs
  have hWave := newton_center_wave hθ hθ₁ hθR
  have hLocalize := newton_center_localize hg
    (fun k => positionBump_abs_le_one ((ℓ / s)⁻¹ • k))
    (trialPositionBump_scaled_integrable (ℓ / s) (div_pos hℓ hs))
    hθ hθ₁ hθR hθ' hθ'₁ hθ'R
  exact
    { wave b := (hWave b).choose
      localize b := (hLocalize b).choose
      wave_apply b := (hWave b).choose_spec
      localize_apply b := (hLocalize b).choose_spec }

end Tapers

private theorem realMultiplier_dilation {s : ℝ} (hs : 0 < s) {w : Space3 → ℝ} {M : ℝ}
    (hw : Measurable w) (hW : ∀ k, |w k| ≤ M) (x : ↥freeSpace) :
    realMultiplier hw hW (newtonPhaseDilation hs x) =
      newtonPhaseDilation hs
        (realMultiplier (pullback_measurable s hw) (fun k => hW (s⁻¹ • k)) x) := by
  obtain ⟨y, hy, hxy⟩ := freeSpace_realize x.property
  rw [← (Subtype.ext hxy : trialStrongPoint hy = x), newtonPhaseDilation_apply hs hy,
    realMultiplier_physical hw hW (dilatedEnergy_X_of_pos hs hy).1,
    realMultiplier_physical (pullback_measurable s hw) (fun k => hW (s⁻¹ • k)) hy,
    newtonPhaseDilation_apply hs (weighted_X (pullback_measurable s hw) (fun k => hW (s⁻¹ • k)) hy)]
  apply Subtype.ext
  apply congrArg (coordinates 2)
  funext k i
  simp only [weightAmp, dilatedEnergy, Pi.smul_apply, smul_eq_mul, inv_smul_smul₀ hs.ne']
  ring

/-- The wave intensity and the two localized energy factors cancel their
scale factors. The remaining factor in the weighted Gram is the volume Jacobian. -/
theorem high_center_gram_dilation {η θ θ' : Space3 → ℝ} {A R R' s : ℝ}
    (T : TrialEinsteinCenterOperators η θ θ' A R)
    (U : TrialEinsteinCenterOperators η (fun k => θ (s⁻¹ • k)) (fun k => θ' (s⁻¹ • k))
      (A / s) R')
    (hs : 0 < s) {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hW : ∀ k, |w k| ≤ M)
    (x : ↥freeSpace) :
    newtonCenterGram T hw hW (newtonPhaseDilation hs x) =
      s ^ 3 * newtonCenterGram U (pullback_measurable s hw) (fun k => hW (s⁻¹ • k)) x := by
  let f (b : Space3) := ‖U.wave b x‖ ^ 2 * (strongFree (U.localize b x) *
    ((2 : ℝ)⁻¹ * trialWeakPhasePair
      (realMultiplier (pullback_measurable s hw) (fun k => hW (s⁻¹ • k)) (U.localize b x))
      (U.localize b x)))
  have hIntegrand (b : Space3) :
      ‖T.wave b (newtonPhaseDilation hs x)‖ ^ 2 *
        (strongFree (T.localize b (newtonPhaseDilation hs x)) *
          ((2 : ℝ)⁻¹ * trialWeakPhasePair
            (realMultiplier hw hW (T.localize b (newtonPhaseDilation hs x)))
            (T.localize b (newtonPhaseDilation hs x)))) = f (s⁻¹ • b) := by
    rw [high_center_wave_dilation T U hs, high_center_localize_dilation T U hs,
      newton_free_dilation hs, realMultiplier_dilation hs hw hW, newtonPhaseDilation_pair hs,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
    dsimp only [f]
    field_simp [hs.ne']
  unfold newtonCenterGram
  rw [funext hIntegrand, Measure.integral_comp_inv_smul_of_nonneg volume f hs.le,
    finrank_euclideanSpace_fin, smul_eq_mul]

section Installed

variable (c : Constants) (F : Profiles) (j : ℕ) (hj : 3 ≤ j) {q : ℝ} (hq : 1 ≤ q)
    (ℓ : ℝ) (hℓ : 0 < ℓ) {s : ℝ}

/-- The installed lower-edge centre mass on a dilated phase equals the
rescaled-window mass times the centre-volume Jacobian. -/
theorem high_window_center_mass_dilation (hs : 1 ≤ s) (N : ℕ) (β : ℝ) (x : ↥freeSpace) :
    trialEinsteinCenterMass (newtonEdgeOperators c F j hj hq ℓ hℓ) c N β
      (newtonPhaseDilation (zero_lt_one.trans_le hs) x) =
      s ^ 3 * trialEinsteinCenterMass
        (highWindowOperators c F j hj hq ℓ hℓ (zero_lt_one.trans_le hs)) c N β x :=
  high_center_mass_dilation (newtonEdgeOperators c F j hj hq ℓ hℓ)
    (highWindowOperators c F j hj hq ℓ hℓ (zero_lt_one.trans_le hs)) c hs N β x

/-- Weighted Gram dilation for the actual lower-edge windows. -/
theorem high_window_center_gram_dilation (hs : 0 < s) {w : Space3 → ℝ} {M : ℝ}
    (hw : Measurable w) (hW : ∀ k, |w k| ≤ M) (x : ↥freeSpace) :
    newtonCenterGram (newtonEdgeOperators c F j hj hq ℓ hℓ) hw hW (newtonPhaseDilation hs x) =
      s ^ 3 * newtonCenterGram (highWindowOperators c F j hj hq ℓ hℓ hs)
        (pullback_measurable s hw) (fun k => hW (s⁻¹ • k)) x :=
  high_center_gram_dilation (newtonEdgeOperators c F j hj hq ℓ hℓ)
    (highWindowOperators c F j hj hq ℓ hℓ hs) hs hw hW x

/-- The unit multiplier is unchanged by reciprocal scaling. -/
theorem high_window_unit_gram_dilation (hs : 0 < s) (x : ↥freeSpace) :
    newtonCenterGram (newtonEdgeOperators c F j hj hq ℓ hℓ)
      (w := fun _ => 1) (M := 1) measurable_const (fun _ => abs_one.le) (newtonPhaseDilation hs x) =
      s ^ 3 * newtonCenterGram (highWindowOperators c F j hj hq ℓ hℓ hs)
        (w := fun _ => 1) (M := 1) measurable_const (fun _ => abs_one.le) x :=
  high_window_center_gram_dilation c F j hj hq ℓ hℓ hs measurable_const (fun _ => abs_one.le) x

/-- The reserve Gram uses the installed reserve weight at the pulled-back momentum. -/
theorem high_window_reserve_gram_dilation {b : ℝ} (hb : 0 < b) (hbj : b ≤ (j : ℝ) ^ 18)
    (hs : 0 < s) (x : ↥freeSpace) :
    let w (k : Space3) := trialReserveWeight j b (omega c 1 k)
    let hw : Measurable w :=
      (trialReserveWeight_measurable j b).comp (trialOmega_continuous (c := c)).measurable
    let hW (k : Space3) : |w k| ≤ b⁻¹ :=
      let h := trialReserveWeight_bound hj hb hbj (omega c 1 k)
      (abs_of_nonneg h.1).trans_le h.2
    newtonCenterGram (newtonEdgeOperators c F j hj hq ℓ hℓ) hw hW (newtonPhaseDilation hs x) =
      s ^ 3 * newtonCenterGram (highWindowOperators c F j hj hq ℓ hℓ hs)
        (pullback_measurable s hw) (fun k => hW (s⁻¹ • k)) x := by
  dsimp only
  exact high_window_center_gram_dilation c F j hj hq ℓ hℓ hs _ _ x

end Installed

end QG.Scalar.Fields
