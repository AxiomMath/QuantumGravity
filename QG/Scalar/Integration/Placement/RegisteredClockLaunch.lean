import QG.Scalar.Integration.Operations.RegisteredCommonClock
import QG.Scalar.Fields.Energy.Traces.RegularFittedLaunchAmplitude
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockActivationCaps

/-! From the retained signed energy estimate to an installed fraction
on both fitted and reference launch centres. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Boson Canonical.BH.FractionSymbol
open Canonical.BH (FittedPath native)
open Canonical.ClockMargins (referencePath)
open QG.Scalar.Fields QG.Scalar.Geometry
open NativeFractionFit (launchCentres nativePlane)
open private referenceActivationCost_mono from QG.Scalar.Geometry.Radial.Mesh.RadialActivationCost
open private tubeRatio_subpower_add tubeRatio_subpower_const
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {J : ℝ} {a : Canonical.BH.Pair J} {s : Schedule}

/-- The two signed low-energy estimates are required on the support of
the energy gate, including the region outside the radius windows. -/
structure RegisteredLaunchPrice (P : FittedPath s a) (S : ∀ j, Stage s j) where
  C : ℕ → ℝ
  D : ℕ → ℝ
  positive : ∀ᶠ j in atTop, 0 ≤ C j ∧ 0 < D j
  slow : subpower atTop r (fun j => C j / D j) 0
  retained : RegisteredNativeLaunchResidual P S C D
  unit : ∀ i : Bool, ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
    ∀ j, R * e₀ (P.z i R t) ∈ tsupport (s.χ j) →
      |(r j / R) * P.symbols.energy j (native R j (P.z i R t)) - 1| ≤ e₀ (P.z i R t)

/-- The native symbol, occupation budgets and translation germs at the
same centres. The number and energy bounds cover both kinds of dyad. -/
structure RegisteredFractionLaunch (P : FittedPath s a) (V : RegisteredFractionInstallation a s) where
  extension : RegisteredFractionExtension P V.stage
  two : ∀ j, ContDiff ℝ 2 (extension.symbol j)
  second : ∀ j w, ‖iteratedFDeriv ℝ 2 (extension.symbol j) w‖ ≤ extension.price j 2
  tube : ∀ n (v : Fin n → Amp), (∀ i, Annular (v i)) →
    ∀ᶠ R in atTop, ∀ y ∈ launchCentres P R, ∀ j, active R j →
      ∀ᶠ p : Fin n → ℝ in 𝓝 0, (V.stage j).onTube (nativePlane R j y v p)
  b : ℝ
  M : ℕ → ℝ
  K : ℕ → ℝ
  lower : 0 < b
  nonneg : ∀ j, 0 ≤ M j
  countNonneg : ∀ j, 0 ≤ K j
  energy : subpower atTop r (fun j => M j + 1) 0
  count : subpower atTop r (fun j => K j + 1) 0
  caps : ∀ᶠ R : ℝ in atTop, ∀ y ∈ launchCentres P R,
    Amplitude y ∧ Amplitude (toAmp units y) ∧ b ≤ e₀ y ∧
      ∀ j ≥ s.floor, (active R j ∨ s.χ j (R * e₀ y) ≠ 0) →
        R / r j * e₀ y ≤ M j ∧ (R / r j)^2 * normAmp (toAmp units y)^2 ≤ K j

variable (V : RegisteredFractionInstallation a s) (P : FittedPath s a)

/-- The selected probes pay the actual low slope. The probe estimate gives the full
amplitude error and both estimates for the installed tube. -/
theorem RegisteredFractionInstallation.launchAmplitude
    (hχ : s.χ = dyadicGate s.floor)
    (hCost : ∀ᶠ j in atTop, ReferenceActivationCost a s 0 j
      (r j ^ ScheduleInputs.exponent (s.m j)))
    (price : RegisteredLaunchPrice P V.stage) :
    ∀ i : Bool, ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      normAmp (toAmp units (P.z i R t - referencePath a i t)) ≤ R⁻¹ ∧
      lpNorm (fun k => toAmp units (P.z i R t - referencePath a i t) k sc) 2 volume ≤ R⁻¹ ∧
      normAmp (toAmp units (P.z i R t)) ≤ normAmp (toAmp units (referencePath a i t)) + 1 := by
  obtain ⟨_, F, hBank, hPaid⟩ := V.bank
  have hRows := registeredRetainedLaunchRows F P V.stage (.of_forall hBank) hPaid hCost
    price.C price.D price.positive price.slow price.retained price.unit
  obtain ⟨L, hL, hSlope⟩ := registeredLaunchSlope P hχ hCost hRows
  exact fun i => regularFittedPath_launchAmplitude_of_low_slope P hCost i hL 7 (hSlope i)

theorem RegisteredFractionInstallation.exists_launch
    (hχ : s.χ = dyadicGate s.floor)
    (hCost : ∀ᶠ j in atTop, ReferenceActivationCost a s 0 j
      (r j ^ ScheduleInputs.exponent (s.m j)))
    (price : RegisteredLaunchPrice P V.stage) :
    Nonempty (RegisteredFractionLaunch P V) := by
  have h := V.launchAmplitude P hχ hCost price
  have hMatch := fun i => (h i).mono fun _ h t ht => (h t ht).2.1
  have hNorm := fun i => (h i).mono fun _ h t ht => (h t ht).2.2
  obtain ⟨⟨Z⟩, hTube⟩ := V.extend P hMatch hNorm
  obtain ⟨Y, _, hTwo, hSecond⟩ := V.liveExtension Z
  obtain ⟨b, M, K, hb, hM, hSM, hSK, hCaps⟩ :=
    launchCentres_paid_physical_caps P
      (V.reference.mono fun _ hj => referenceActivationCost_mono hj (min_le_left _ _)) hNorm
  have hCount : subpower atTop r (fun j => |K j + 1|) 0 := by
    intro δ hδ
    simpa only [abs_abs] using hSK δ hδ
  refine ⟨⟨Y, hTwo, hSecond, hTube, b, M, (fun j => |K j + 1|), hb, hM, fun _ => abs_nonneg _,
    hSM, tubeRatio_subpower_add hCount (tubeRatio_subpower_const 1), ?_⟩⟩
  filter_upwards [hCaps] with R h y hy
  obtain ⟨ha, hA, hE, hRoom⟩ := h y hy
  refine ⟨ha, hA, hE, fun j hj hRel => ?_⟩
  have hk := hRoom j hj hRel
  exact ⟨hk.1, hk.2.trans ((le_add_of_nonneg_right zero_le_one).trans (le_abs_self _))⟩

/-- Apply the common starts to the actual fitted energy at the final floor. -/
theorem RegisteredClockStarts.launch {A : ScheduleInputs} {extra : StageSchedule A → ScheduleInputs}
    (D : RegisteredClockStarts a A extra) (N : ℕ) (hs : s = D.schedule N)
    (price : RegisteredLaunchPrice P V.stage) :
    Nonempty (RegisteredFractionLaunch P V) := by
  subst s
  exact V.exists_launch P rfl (D.reference N 0) price

end QG.Scalar.Integration
