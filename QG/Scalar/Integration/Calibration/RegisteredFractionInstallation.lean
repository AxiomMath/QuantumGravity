import QG.Scalar.Integration.Calibration.RegisteredFractionFloor
import QG.Scalar.Integration.Calibration.RegisteredFractionProbeCost
import QG.Scalar.Integration.Calibration.RegisteredFractionTube
import QG.Scalar.Integration.Calibration.RegisteredRetainedLaunch

/-! One installed radial solve for both branches. The extension is chosen
after the fitted path, on the original probe bank, mesh and tube. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Boson Canonical.BH.FractionSymbol
open Canonical.BH (FittedPath)
open Canonical.ClockMargins (referencePath)
open QG.Scalar.Fields QG.Scalar.Geometry
open NativeFractionFit (launchCentres nativePlane)
open NativeFractionPairOperator (native_pair_probe_norm_price)
open NativeAntiWickCoherent (MeshSpace)

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {J : ℝ} {a : Canonical.BH.Pair J} {s : Schedule}

structure RegisteredFractionInstallation (a : Canonical.BH.Pair J) (s : Schedule) where
  stage : ∀ j, Stage s j
  valid : ∀ j ≥ s.floor, (stage j).valid
  depth : ∀ j ≥ s.floor, 2 ≤ s.m j
  modes : ∀ j, (stage j).modes = (nativeRadialMeshSpeciesCoordinates s j).modes
  project : ∀ j, (stage j).project = nativeRadialPhysicalProject s j
  taper : ∀ j, (stage j).taper = (registeredNativeStage a s j).taper
  reference : ∀ᶠ j in atTop, ReferenceActivationCost a s 10 j
    (min (r j ^ ScheduleInputs.exponent (s.m j)) (2 * s.band j))
  bank : ∃ (base : Schedule) (F : ∀ m,
      RegularHeatScheduledTubeDepthProbeBudget a (registeredNativeStage a base 0) m),
    (∀ j, (F (s.m j)).stageMatches (stage j)) ∧
    (∀ᶠ j in atTop, registeredLaunchProbeCost (F (s.m j)).template ≤
      r j ^ ScheduleInputs.exponent (s.m j))
  pairPrice : subpower atTop r (fun j => native_pair_probe_norm_price (stage j)) 0
  quartic : subpower atTop r (fun j => registeredProbeQuartic (stage j)) 0
  extend : ∀ (P : FittedPath s a),
    (∀ i : Bool, ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      lpNorm (fun k => toAmp units (P.z i R t - referencePath a i t) k sc) 2 volume ≤ R⁻¹) →
    (∀ i : Bool, ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      normAmp (toAmp units (P.z i R t)) ≤ normAmp (toAmp units (referencePath a i t)) + 1) →
    Nonempty (RegisteredFractionExtension P stage) ∧
    ∀ n (v : Fin n → Amp), (∀ i, Annular (v i)) →
      ∀ᶠ R in atTop, ∀ y ∈ launchCentres P R, ∀ j, active R j →
        ∀ᶠ p : Fin n → ℝ in 𝓝 0, (stage j).onTube (nativePlane R j y v p)

theorem RegisteredFractionInstallation.rank (V : RegisteredFractionInstallation a s) :
    subpower atTop r (fun j => ((V.stage j).modes.d : ℝ)) 0 := by
  simp_rw [V.modes]
  exact regularHeatScheduledTube_rank_subpower s

theorem RegisteredFractionInstallation.strong (V : RegisteredFractionInstallation a s) :
    ∀ z, Amplitude z →
      Tendsto (fun j => normAmp (scalar ((V.stage j).project z) - scalar z)) atTop (𝓝 0) :=
  fun _ hz => stage_scalar_strong_of_native_action _ (j₀ := 0)
    (fun j _ _ _ => by rw [V.project j]) hz

/-- Restrict the compact extension to the live gates. In particular, the
quadratic correction uses two derivatives on the whole installed clock.
Every live label uses the original extension. -/
theorem RegisteredFractionInstallation.liveExtension (V : RegisteredFractionInstallation a s)
    {P : FittedPath s a} (Z : RegisteredFractionExtension P V.stage) :
    ∃ Y : RegisteredFractionExtension P V.stage,
      (∀ j ≥ s.floor, Y.symbol j = Z.symbol j) ∧
      (∀ j, ContDiff ℝ 2 (Y.symbol j)) ∧
      (∀ j w, ‖iteratedFDeriv ℝ 2 (Y.symbol j) w‖ ≤ Y.price j 2) := by
  let B (j : ℕ) : MeshSpace (V.stage j).modes → ℝ :=
    if s.floor ≤ j then Z.symbol j else 0
  have hLive j (hj : s.floor ≤ j) : B j = Z.symbol j := ite_eq_left hj
  have hOff j (hj : ¬ s.floor ≤ j) : B j = 0 := ite_eq_right hj
  have hBound j k (hk : s.floor ≤ j → k ≤ s.m j) (w) :
      ‖iteratedFDeriv ℝ k (B j) w‖ ≤ Z.price j k := by
    by_cases hj : s.floor ≤ j
    · rw [hLive j hj]
      exact Z.bound j k (hk hj) w
    · rw [hOff j hj]
      simp only [Pi.zero_def, iteratedFDeriv_fun_zero, norm_zero]
      exact (Z.price j k).coe_nonneg
  have hSmooth j (k : ℕ) (hk : s.floor ≤ j → k ≤ s.m j) : ContDiff ℝ k (B j) := by
    by_cases hj : s.floor ≤ j
    · rw [hLive j hj]
      exact (Z.smooth j).of_le (by exact_mod_cast hk hj)
    · rw [hOff j hj]
      exact contDiff_const
  let Y : RegisteredFractionExtension P V.stage := {
    symbol := B
    price := Z.price
    smooth := fun j => hSmooth j _ (fun _ => le_rfl)
    support := by
      intro j
      by_cases hj : s.floor ≤ j
      · rw [hLive j hj]
        exact Z.support j
      · rw [hOff j hj]
        exact HasCompactSupport.zero
    bound := fun j k hk => hBound j k (fun _ => hk)
    slow := Z.slow
    agrees := by
      intro n v hv
      have hLate := eventually_active_stage_of_eventually
        ((eventually_ge_atTop s.floor).mono fun _ h _ _ => h)
      filter_upwards [Z.agrees n v hv, hLate] with R h hR y hy j hj
      rw [hLive j (hR j hj)]
      exact h y hy j hj }
  refine ⟨Y, hLive, fun j => ?_, fun j => hBound j 2 (V.depth j)⟩
  simpa only [Nat.cast_ofNat] using hSmooth j 2 (V.depth j)

end QG.Scalar.Integration
