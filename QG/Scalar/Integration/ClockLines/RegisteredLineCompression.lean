import QG.Scalar.Integration.ClockLines.RegisteredLineEnergy
import QG.Scalar.Integration.ClockLines.RegisteredLineFraction
import QG.Scalar.Integration.ClockLines.RegisteredLineTogether

/-! Install the three physical operators on a single compression before
the trajectories, original labels, spatial reads and placement. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson Fields QG.Scalar.Geometry
open Canonical.BH (bandProject)
open Scattering (RadialMotion)
open NativeAntiWickCoherent (label)
open NativeCountPair NativeTranslatedPairFit NativeHeatCorrection PhysicalCorrectionCappedRemoval

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {J : ℝ} {a : Canonical.BH.Pair J} {A : ScheduleInputs}
  {extra : StageSchedule A → ScheduleInputs}
  {D : RegisteredClockStarts a A extra} {N : ℕ} {L : LineLaunch D N} {c : Constants}

local notation "S" => completedSectors

/-- The ordered energy fit and signed correction use the same wide
removal. The corrected fraction uses the sharp legs and the quadratic
outer window. Both spectra transform on the entire elementary space. -/
structure LineCompression (U : LineEnergy L c) (Z : LineFraction U.E) where
  d : Canonical.BH.Compression (elementaryInputs c).witness J (D.schedule N)
  middle : ℕ → Op completedHilbert
  rows : ∀ j, RegularCutPairAnalysis completedHilbert (Fin (L.V.stage j).count)
  sharp : ∀ j, CountPairRealizes S (countCap S c.hbar ((r j)^3)) (r j)
    (fun i => dilate (length c (r j)) ((L.V.stage j).probe i)) (rows j)
  read : ∀ j, let Q := registeredAntiWickModes c j (L.V.stage j).modes
    DS.antiWick (completedSectors.fock 1) Q
      (fun w => corrected (L.V.stage j).modes (Z.symbol j) (r j)⁻¹
        ((r j)⁻¹ • label Q w)) (middle j)
  slow : subpower atTop r (fun j => ‖middle j‖) 0
  late : 10 ≤ (D.schedule N).floor
  steps : d.guard.steps = guardSteps
  weight : d.guard.w = selectorWeight
  guard : GuardInput S d.guard d.P d.G
  narrow : d.windows.energy = U.E.narrow
  counts : d.windows.counts = U.E.counts
  prices : regularFormPriceBounds d.P d.C
  installed : ∀ j,
    let T := d.windows.energy.window (d.windows.activeEnergy j) j 1
    let V := d.windows.counts.window (completedSectors.fock c.hbar).number j ((r j)^2)
    let F := ((length c (r j))^3)⁻¹ • fractionPairOperator (middle j)
      (spatialTranslation S c.hbar) (spatialTranslation_cont _ _) (rows j)
    (d.windows.fit j).operator = everywhere (T * U.fit j * T) ∧
      d.windows.correction j = T * U.counter j * T ∧ d.Z j = V * lineAverage S F * V
  events : ∀ m : RadialMotion, ∀ e, MeasurableSet e →
    Function.Commute (d.C.P e) (m.act (elementaryInputs c).witness)
  terms : ∀ m : RadialMotion, ∀ j ≥ (D.schedule N).floor,
    Function.Commute (d.Z j) (m.act (elementaryInputs c).witness)
  fixed : ∀ j ≥ (D.schedule N).floor, ∀ u, QG.Scalar.Binding.RowMomentum.cut (elementaryInputs c).witness
    (Metric.closedBall 0 (r j / 100)) (bandProject d j u) = bandProject d j u

/-- All floors past one threshold allow the guard base to be chosen
last. Its cost cannot alter the mesh, prices, support or windows. -/
theorem exists_lineCompression (c : Constants) (a : Canonical.BH.Pair J) (hJ : 0 < J)
    (A : ScheduleInputs) (extra : StageSchedule A → ScheduleInputs) :
    ∃ D : RegisteredClockStarts a A extra, ∀ᶠ N in atTop,
      QG.Scalar.Microscopic.PhysicalLiveCarrier.exists_floor.choose ≤ N ∧
      ∃ (L : LineLaunch D N) (U : LineEnergy L c) (Z : LineFraction U.E),
        ∀ b : ℝ, ∃ C : LineCompression U Z, b ≤ C.d.guard.base := by
  obtain ⟨D, launch⟩ := exists_lineCoveredLaunch a A extra
  refine ⟨D, ?_⟩
  filter_upwards [launch, eventually_lineEnergy (D := D) c,
    eventually_linePhysical_of_symbol (K := RemovalSpace), eventually_ge_atTop 10]
    with N hN energy physical hn
  obtain ⟨L, bank⟩ := hN.2
  obtain ⟨U⟩ := energy L
  obtain ⟨Z⟩ := U.E.fraction bank
  refine ⟨hN.1, L, U, Z, ?_⟩
  intro b
  have late := (D.timing N).1.ge
  obtain ⟨d, M, rows, sharp, read, slow, base, steps, weight, guard, narrow, counts, price,
      installed, events, terms, fixed⟩ :=
    physical c late hJ L.V Z.symbol Z.price Z.two Z.compact Z.zero Z.second Z.slow
      b U.E.narrow U.E.wide U.E.counts (U.F.physical c) (U.F.physical_smooth c)
      (U.F.physical_compact c) U.W.rows U.W.realizes (fun j => U.K.scalar (U.W.stage j))
      U.B.B (fun j => U.K.vector (U.W.stage j)) U.B.adjoint U.B.price
  exact ⟨⟨d, M, rows, sharp, read, slow, hn.trans late, steps, weight, guard, narrow, counts,
    price, installed, events, terms, fixed⟩, base⟩

end QG.Scalar.Integration.RegisteredClockBlocks
