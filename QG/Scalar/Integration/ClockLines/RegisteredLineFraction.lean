import QG.Scalar.Integration.ClockLines.RegisteredLineEdges
import QG.Scalar.Integration.ClockLines.RegisteredLineMargins
import QG.Scalar.Integration.ClockLines.RegisteredLineFractionClip
import QG.Scalar.Integration.ClockLines.RegisteredLineFractionMembership

/-! Fix the corrected fraction symbol on the occupation cover before
launch. The same mesh, support radius and prices apply on both paths. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff NNReal

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Canonical.BH.FractionSymbol
open Canonical.BH (FittedPath native)
open Canonical.ClockMargins (referencePath)
open Fields QG.Scalar.Geometry NativeAntiWickCoherent NativeAperture NativeMeshInputSymbol

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000

variable {J : ℝ} {a : Canonical.BH.Pair J} {A : ScheduleInputs}
  {extra : StageSchedule A → ScheduleInputs}
  {D : RegisteredClockStarts a A extra} {N : ℕ}
  {L : LineLaunch D N} {c : Constants}

/-- One compact symbol on the same occupation ball as the energy.
The price at each fixed order is subpower. -/
structure LineFraction (E : LineEdges L c) where
  symbol : ∀ j, MeshSpace (L.V.stage j).modes → ℝ
  price : ℕ → ℕ → ℝ≥0
  smooth : ∀ j, ContDiff ℝ ((D.schedule N).m j) (symbol j)
  compact : ∀ j, HasCompactSupport (symbol j)
  bound : ∀ j k, k ≤ (D.schedule N).m j → ∀ w, ‖iteratedFDeriv ℝ k (symbol j) w‖ ≤ price j k
  slow : ∀ k, subpower atTop r (fun j => (price j k : ℝ)) 0
  two : ∀ j, ContDiff ℝ 2 (symbol j)
  second : ∀ j w, ‖iteratedFDeriv ℝ 2 (symbol j) w‖ ≤ price j 2
  support : ∀ j, tsupport (symbol j) ⊆ closedBall 0 (E.K j + 7)
  radius : subpower atTop r (fun j => E.K j + 7) 0
  cover : ∃ R₀ > (0 : ℝ), ∀ᶠ j in atTop,
    ∀ w ∈ lineFractionCover a (L.V.stage j) R₀ (E.K j + 2),
      let S := L.V.stage j
      symbol j w = S.localSymbol (amplitude S (projectCoefficients S w))

theorem LineEdges.fraction (E : LineEdges L c) (bank : LineFractionBank a L.V.stage) :
    Nonempty (LineFraction E) := by
  obtain ⟨R₀, hR₀, stage⟩ := bank
  obtain ⟨B, price, smooth, _, bound, slow, agrees⟩ := stage (fun j => E.K j + 2)
  obtain ⟨Y, C, depth, compact, costs, sub, two, second, support, growth, clip⟩ :=
    lineFraction_clip L.V E.K E.countNonneg E.count B price smooth bound slow
  refine ⟨⟨Y, C, depth, compact, costs, sub, two, second, support, growth, R₀, hR₀, ?_⟩⟩
  filter_upwards [agrees, eventually_ge_atTop (D.schedule N).floor] with j h live w hw
  exact (clip j live hw.1).trans (h w hw)

variable {E : LineEdges L c} (Z : LineFraction E)

theorem LineFraction.zero (j : ℕ) (w : MeshSpace (L.V.stage j).modes) :
    ‖Z.symbol j w‖ ≤ Z.price j 0 := by
  simpa only [norm_iteratedFDeriv_zero] using Z.bound j 0 (Nat.zero_le _) w

/-- Every later fitted path uses this exact symbol and the common
windows. The perturbation ball is uniform over spatial translations. -/
def LineFraction.launch (P : FittedPath (D.schedule N) a)
    (hP : P.symbols.energy = nativeCollarFittedEnergy L.V.stage L.F) :
    RegisteredFractionLaunch P L.V :=
  let T := (L.launch P hP).some
  let Y : RegisteredFractionLaunch P L.V :=
    ⟨T.extension, T.two, T.second, T.tube, E.b, E.M, E.K, E.lower, E.nonneg,
      E.countNonneg, E.energy, E.count, E.caps P hP⟩
  { Y with
    extension := {
      symbol := Z.symbol
      price := Z.price
      smooth := Z.smooth
      support := Z.compact
      bound := Z.bound
      slow := Z.slow
      agrees := by
        intro n v hv
        let s := D.schedule N
        have tail : ∀ᶠ R in atTop, ∀ j, active R j → ∀ (i f : Bool),
            ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ u ∉ closedBall (0 : Space3) (s.band j),
            let z := native R j (regularHeatScheduledPath (referencePath a) P.z f i R t)
            let S := L.V.stage j
            probePower S.probe (S.project (DS.translate u z)) ≤ S.edge / 2 := by
          filter_upwards [L.margins P hP false, L.margins P hP true]
            with R left right j hj i f t ht u hu
          cases i
          · exact ((left t ht j hj f).2.2.2 u hu).1
          · exact ((right t ht j hj f).2.2.2 u hu).1
        obtain ⟨R₀, _, cover⟩ := Z.cover
        have late := eventually_active_stage_of_eventually (cover.mono fun _ h _ _ => h)
        have entry := lineFraction_membership L.V Y R₀
          (fun i => (L.mismatch P hP i).mono fun _ h t ht => (h t ht).2) tail n v hv
        filter_upwards [late, entry] with R eq h y hy j hj
        obtain ⟨b, hb, member⟩ := h y hy j hj
        exact ⟨b, hb, fun p hp u => eq j hj _ (member p hp u)⟩ }
    two := Z.two
    second := Z.second }

end QG.Scalar.Integration.RegisteredClockBlocks
