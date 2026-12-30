import QG.Scalar.Integration.ClockLines.RegisteredLineMeshClip
import QG.Scalar.Fields.Energy.Traces.RegularEnergyRegisteredTraceGerm
import QG.Scalar.Integration.ClockLines.RegisteredLaunchLabels

/-! The cut-off energy coefficient on the two paths. The exterior
power is taken at the original translate, before mesh projection. -/

noncomputable section

open Filter Metric MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Canonical.BH.FractionSymbol
open Canonical.BH (FittedPath native)
open Canonical.ClockMargins (referencePath)
open Fields QG.Scalar.Geometry NativeAperture NativeAntiWickCoherent NativeMeshInputSymbol
open NativeFractionFit (launchCentres nativePlane)
open private nativeCollarPower_eq from QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarExtension

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {J : ℝ} {a : Canonical.BH.Pair J} {A : ScheduleInputs}
  {extra : StageSchedule A → ScheduleInputs}
  {D : RegisteredClockStarts a A extra} {N : ℕ} {L : LineLaunch D N}

private theorem line_decode {s : Schedule} {j : ℕ} (S : Stage s j) (z : Amp) :
    amplitude S (nativeCollarDecode S (nativeCollarProjectedLabel S z)) = S.project z := by
  have h : nativeCollarDecode S (nativeCollarProjectedLabel S z) =
      projectCoefficients S (label S.modes z) := (nativeCollarEnergyCoordinates S).symm_apply_apply _
  rw [h]
  rfl

private theorem exterior_germ (L : LineLaunch D N) (j : ℕ) (z : Amp)
    (hz : probePower (L.V.stage j).probe ((L.V.stage j).project z) ≤ (L.V.stage j).edge / 2) :
    L.collar.extension j =ᶠ[𝓝 (nativeCollarProjectedLabel (L.V.stage j) z)]
      nativeCollarLiteralQuotient (L.V.stage j) (L.F j) := by
  let S := L.V.stage j
  have hPower : Continuous (nativeCollarPower S) := by
    rw [show nativeCollarPower S = fun p => ∑ i, ‖nativeCollarProbeRead S 0 p i‖ ^ 2 from
      funext (nativeCollarPower_eq S)]
    exact continuous_finsetSum _ fun i _ =>
      (((continuous_apply i).comp (nativeCollarProbeRead S 0).continuous).norm).pow 2
  have hStrict : nativeCollarPower S (nativeCollarProjectedLabel S z) < S.edge := by
    rw [nativeCollarPower, line_decode]
    exact hz.trans_lt (half_lt_self S.edgePositive)
  filter_upwards [(isOpen_lt hPower continuous_const).mem_nhds hStrict] with p hp
  have hZero := L.collar.inactive j 0 (by decide) p (le_of_lt hp)
  have h := congrArg (fun f : NativeCollarEnergySpace S [×0]→L[ℝ] ℝ =>
    f (fun i => Fin.elim0 i)) hZero
  have hExt : L.collar.extension j p = 0 := by
    simpa only [iteratedFDeriv_zero_apply, zero_apply] using h
  rw [hExt, nativeCollarLiteralQuotient, regularEnergyLocalQuotient, regularEnergyProbePower_eq_stage]
  change 0 = S.cutoff (nativeCollarPower S p) / _ * _
  rw [S.cutoffStep.2.2.2.1 _ (le_of_lt hp), zero_div, zero_mul]

/-- Native (undilated) value of the translated fit. -/
def LineFit.value (B : LineFit L) (j : ℕ) (z : Amp) : ℝ :=
  let S := L.V.stage j
  regularEnergyNativeFree S z + ∫ y : Space3,
    (regularEnergyProbePower S.probe (DS.translate y z)) ^ 2 *
      B.symbol j (label S.modes (DS.translate y z))

/-- Even at the boundary of the energy gate the same compact coefficient
recovers the prescribed energy on both paths, with a literal quotient
germ in the original mesh at every translate. -/
theorem LineFit.gate (B : LineFit L) (P : FittedPath (D.schedule N) a)
    (hP : P.symbols.energy = nativeCollarFittedEnergy L.V.stage L.F) :
    let s := D.schedule N
    ∃ j₀ : ℕ, ∀ i : Bool, ∀ᶠ R : ℝ in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      ∀ j ≥ j₀, R * e₀ (P.z i R t) ∈ tsupport (s.χ j) → ∀ f : Bool,
        let z := native R j (regularHeatScheduledPath (referencePath a) P.z f i R t)
        let S := L.V.stage j
        B.value j z = P.symbols.energy j z ∧
        ∀ y : Space3, B.symbol j =ᶠ[𝓝 (label S.modes (DS.translate y z))]
          nativeCollarLiteralQuotient S (L.F j) ∘ lineMeshEnergy S := by
  intro s
  obtain ⟨j₀, hCap⟩ := L.cap P hP
  obtain ⟨j₁, hGerm⟩ := L.collar.fullGerm P hP
  refine ⟨max j₀ j₁, fun i => ?_⟩
  filter_upwards [hCap i, hGerm i] with R cap germ t ht j hj gate f z S
  obtain ⟨_, hz, hM⟩ := cap t ht j ((le_max_left _ _).trans hj) gate f
  obtain ⟨hIn, hOut⟩ := germ t ht j ((le_max_right _ _).trans hj) gate f
  have hAll (y : Space3) : B.symbol j =ᶠ[𝓝 (label S.modes (DS.translate y z))]
      nativeCollarLiteralQuotient S (L.F j) ∘ lineMeshEnergy S := by
    have hLabel : L.collar.extension j =ᶠ[𝓝 (nativeCollarProjectedLabel S (DS.translate y z))]
        nativeCollarLiteralQuotient S (L.F j) := by
      by_cases hy : y ∈ closedBall (0 : Space3) (s.band j)
      · exact hIn y hy
      · exact exterior_germ L j _ (hOut y hy)
    rw [← lineMeshEnergy_label] at hLabel
    exact (B.collar j z hz hM y).trans (hLabel.comp_tendsto (lineMeshEnergy S).continuous.continuousAt)
  refine ⟨?_, hAll⟩
  rw [hP]
  simp only [LineFit.value, nativeCollarFittedEnergy, regularNativeEnergySymbol]
  apply congrArg (regularEnergyNativeFree S z + ·)
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  dsimp only
  rw [(hAll y).eq_of_nhds, Function.comp_apply, lineMeshEnergy_label, nativeCollarLiteralQuotient,
    line_decode]

/-- Retain the same pullback on the perturbation ball of every
active fraction label. Its radius can depend on the tested directions. -/
theorem LineLaunch.fit_planes (L : LineLaunch D N) {P : FittedPath (D.schedule N) a}
    (T : RegisteredFractionLaunch P L.V) :
    ∃ B : LineFit L, ∀ n (v : Fin n → Amp), (∀ i, Annular (v i)) →
      ∀ᶠ R in atTop, ∀ y ∈ launchCentres P R, ∀ j, active R j →
        ∃ b > (0 : ℝ), ∀ p ∈ closedBall (0 : Fin n → ℝ) b, ∀ u : Space3,
          let z := DS.translate u (nativePlane R j y v p)
          B.symbol j =ᶠ[𝓝 (label (L.V.stage j).modes z)]
            L.collar.extension j ∘ lineMeshEnergy (L.V.stage j) := by
  obtain ⟨B, hB⟩ := L.fit (fun j => T.K j + 2)
  refine ⟨B, fun n v hv => ?_⟩
  filter_upwards [T.labelBound n v hv] with R hR y hy j hj
  obtain ⟨b, hb, labels⟩ := hR y hy j hj
  exact ⟨b, hb, fun p hp u => hB j _ (labels p hp u)⟩

end QG.Scalar.Integration.RegisteredClockBlocks
