import QG.Scalar.Fields.Energy.Preparation.RegularFractionInstallDepthGerms
import QG.Scalar.Geometry.Radial.Mesh.RadialNativeStageAssembly

/-! Choose and install the depthwise fraction on one dyadic schedule. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Canonical.BH.FractionSymbol
open QG.Canonical.BH (FittedPath native)
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Geometry NativeAntiWickCoherent NativeAperture NativeMeshInputSymbol
open NativeFractionFit (launchCentres nativePlane)
open QG.Scalar.Integration

/-- Install the selected probes and cutoff onto the prescribed physical
taper and the full native scalar and Cartesian tensor mesh. -/
def RegularHeatScheduledTubeDepthProbeBudget.installBank {J : ℝ} {a : QG.Canonical.BH.Pair J}
    {base s : Schedule} {U : Stage base 0} {m j : ℕ}
    (P : RegularHeatScheduledTubeDepthProbeBudget a U m) (S : Stage s j) : Stage s j :=
  { nativeRadialPhysicalStage S with
    count := P.template.count
    probe := P.template.probe
    probes := P.template.probes
    radial := P.template.radial
    centredPower := P.template.centredPower
    edge := P.template.edge
    edgePositive := P.template.edgePositive
    cutoff := P.template.cutoff
    cutoffStep := P.template.cutoffStep }

set_option maxHeartbeats 1600000

/-- Choose the bank, all fraction prices and the radial overlap widths
before the common dyadic starts. On this schedule the installed radial
solve and compact symbol use the actual probe margins on both activation
slabs and the full physical mesh. The remaining inputs are the scalar Fourier
mismatch and amplitude norm bound on the infrared fitted path. -/
theorem regularFraction_exists_paid_depth_schedule {J : ℝ}
    (pair : QG.Canonical.BH.Pair J) (base : Schedule) (A : ScheduleInputs)
    (U : Stage base 0) :
    ∃ (F : ∀ m, RegularHeatScheduledTubeDepthProbeBudget pair U m)
      (W : ℕ → ℝ) (hW : ∀ n, 0 ≤ W n)
      (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n)
      (C : StageSchedule ((A.withFixedCost W hW).withFixedCost B hB)) (p : ℕ → ℕ)
      (hStart : ∀ n, C.start n = r (p n)) (hGap : ∀ n, p n + 12 ≤ p (n + 1)),
      let s := C.installedDyadicClockSchedule base (C.dyadicDepth_spacing p hStart hGap).1
      ∀ (P : FittedPath s pair) (seed : ∀ j, Stage s j),
      (∀ i : Bool, ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
        lpNorm (fun k => toAmp units (P.z i R t - referencePath pair i t) k sc) 2 volume ≤ R⁻¹) →
      (∀ i : Bool, ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
        normAmp (toAmp units (P.z i R t)) ≤ normAmp (toAmp units (referencePath pair i t)) + 1) →
      let S j := (F (s.m j)).installBank (seed j)
      ∃ (V : ∀ j, Stage s j) (Z : ∀ j, MeshSpace (V j).modes → ℝ) (D : ℕ → ℕ → ℝ≥0),
        (∀ j, (F (s.m j)).stageMatches (V j) ∧
          (V j).modes = (nativeRadialMeshSpeciesCoordinates s j).modes ∧
          (V j).project = nativeRadialPhysicalProject s j ∧ (V j).taper = (seed j).taper ∧
          (V j).radialData = (S j).radialData) ∧
        (∀ᶠ j in atTop, (V j).valid ∧ ((S j).valid →
          ∀ z ∈ (S j).tube ∩ (V j).tube, (V j).localSymbol z = (S j).localSymbol z)) ∧
        (∀ j, HasCompactSupport (Z j)) ∧
        (∀ k, subpower atTop r (fun j => (D j k : ℝ)) 0) ∧
        (∀ k : ℕ, ∀ᶠ j in atTop, ContDiff ℝ k (Z j) ∧
          ∀ i ≤ k, ∀ w, ‖iteratedFDeriv ℝ i (Z j) w‖ ≤ D j i) ∧
        ∀ k (v : Fin k → Amp), (∀ i, Annular (v i)) →
          ∀ᶠ R in atTop, ∀ y ∈ launchCentres P R, ∀ j, active R j →
            ∃ b > (0 : ℝ), ∀ q ∈ closedBall (0 : Fin k → ℝ) b, ∀ u : Space3,
              let z := DS.translate u (nativePlane R j y v q)
              Z j (label (V j).modes z) = (V j).localSymbol ((V j).project z) := by
  obtain ⟨W₀, hW₀, hInstall⟩ := regularFraction_install_depth_launch_germs pair
  let extra (m : ℕ) (P : RegularHeatScheduledTubeDepthProbeBudget pair U m) :=
    max (W₀ m) (regularFraction_depthBankCost pair P.template m)
  obtain ⟨F, W, hW, B, hB, C, p, hStart, hGap, hCost, hRef, hRows⟩ :=
    regularHeatScheduledTube_exists_paid_depth_probe_rows pair base A U extra
      (fun m _ => (hW₀ m).trans (le_max_left _ _))
  refine ⟨F, W, hW, B, hB, C, p, hStart, hGap, ?_⟩
  intro s P seed hMatch hNorm S
  let G j := F (s.m j)
  have hBank j : (G j).stageMatches (S j) := ⟨rfl, HEq.rfl, rfl, rfl⟩
  have hModes j : (S j).modes = (nativeRadialMeshSpeciesCoordinates s j).modes := rfl
  have hProj j : (S j).project = nativeRadialPhysicalProject s j := rfl
  have hTaper j : (S j).taper = (seed j).taper := rfl
  have hBPay := hRef.mono fun j h => ((le_max_right _ _).trans (hCost (s.m j)).2).trans h.2
  have hWPay := hRef.mono fun j h => ((le_max_left _ _).trans (hCost (s.m j)).2).trans h.2
  have hFixed : ∀ᶠ j in atTop, (G j).fixedCost ≤ r j ^ ScheduleInputs.exponent (s.m j) :=
    hRef.mono fun j h => (hCost (s.m j)).1.trans (h.2.trans (min_le_left _ _))
  let d j := (G j).d
  let H j := (G j).H
  let l j := (G j).l
  let K j := (G j).K
  have hH : subpower atTop r H 0 :=
    regularHeatScheduledTube_subpower_of_paid_depth s H (hFixed.mono fun j h =>
      ⟨(G j).HPositive.le, (G j).fixedCost_bounds.2.2.2.1.trans h⟩)
  have hl : subpower atTop r (fun j => (l j)⁻¹) 0 :=
    regularHeatScheduledTube_subpower_of_paid_depth s _ (hFixed.mono fun j h =>
      ⟨(inv_pos.mpr (G j).lPositive).le, (G j).fixedCost_bounds.2.2.2.2.1.trans h⟩)
  have hRows := hRows S (.of_forall hBank)
  have hSlab := hRows.mono fun j h R hr i t ht => (h.2.2 R hr i t ht).1
  have hMargin : ∀ᶠ j in atTop, 0 < d j ∧ 0 < H j ∧ 0 < l j ∧ (d j)⁻¹ ≤ 2 * s.band j ∧
      K j ≤ 2 * s.band j :=
    hRows.mono fun j h => ⟨(G j).dPositive, (G j).HPositive, (G j).lPositive, h.1, h.2.1⟩
  obtain ⟨V, Z, D, hId, hValid, hSupport, hD, hJets, hGerms⟩ :=
    hInstall F P S hBank hBPay (.of_forall hModes) (hRef.mono fun _ h => h.1)
      hWPay (.of_forall fun j _ _ => by rw [hProj j]) hMatch hNorm hSlab
      d H l K hH hl hMargin (hRows.mono fun j h R hr i t ht => (h.2.2 R hr i t ht).2.2.2)
  refine ⟨V, Z, D, ?_, hValid, hSupport, hD, hJets, hGerms⟩
  intro j
  obtain ⟨hm, hp, hc, hb, he, hCut, ht, hd⟩ := hId j
  exact ⟨⟨hc, hb, he, hCut⟩, hm.trans (hModes j), hp.trans (hProj j), ht.trans (hTaper j), hd⟩

end QG.Scalar.Fields
