import QG.Scalar.Integration.ClockLines.RegisteredLineDyad
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineSpatialCompression

/-! Choose the unplaced original and additional maps at every live
dyad before the placement and the stopped apparatus. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson RegisteredLineReference
open QG.Scalar.Binding.NativeSelected (law)
open Recognition (onTotal)
open Scattering (RadialMotion)
open Canonical.BH (bandProject)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {c : Constants} {s : Schedule} {J : ℝ}

local notation "X" => (elementaryInputs c).witness

variable (W : LineRows c s) {H K : Hilbert} (L : Spectral K Front.Fine) (enter : Between H K)
    (d : Canonical.BH.Compression (elementaryInputs c).witness J s)

local notation "μ₀" => (W.labels L enter)
local notation "ν" => (Measure.prod μ₀ (volume : Measure Space3))
local notation "hrev" => W.reversal L enter
local notation "B₀" => (QG.Scalar.Binding.NativeRows.residual W.S (law W.σ) μ₀)

/-- The split and the isometries are fixed before any tests on the
puts. The reversal and the shifts give the recoil cut independently
of optics. The same spatial maps then give all the age fibres. -/
theorem LineRows.together (hs : mesh s) (late : 10 ≤ s.floor)
    (events : ∀ m : RadialMotion, ∀ E, MeasurableSet E → Function.Commute (d.C.P E) (m.act X))
    (terms : ∀ m : RadialMotion, ∀ i ≥ s.floor, Function.Commute (d.Z i) (m.act X))
    (fixed : ∀ j ≥ s.floor, ∀ u, QG.Scalar.Binding.RowMomentum.cut X (Metric.closedBall 0 (r j / 100))
      (bandProject d j u) = bandProject d j u) :
    let split := fun j => lineBandSplit d j (events .mate _ measurableSet_Icc)
    ∃ (R : ∀ j, s.floor ≤ j → completedHilbert.E →L[ℂ] Lp completedHilbert.E 2 ν)
      (e : ∀ j (hj : s.floor ≤ j),
        (split j).positive.range ≃ₗᵢ[ℂ] ↥(spatialSpace μ₀ j ⊓ (R j hj).rangeᗮ)),
      (∀ j hj, (∀ u, ‖R j hj u‖ = ‖bandProject d j u‖) ∧ (R j hj).range ≤ spatialSpace μ₀ j ∧
        ∀ u, R j hj u =ᵐ[ν] RegisteredLineReference.spatialRead j
          (lineBandAnalyse d j (lineFractionSpectrum d)) ((B₀).full j) u) ∧
    ∀ (line : Line) (G : ℕ → Hilbert) (join : ∀ j, Split completedHilbert line.H (G j))
      (put : ∀ j, Iso (G j) completedHilbert)
      (apart : ∀ i j, i ≠ j → ∀ u v, ⟪put i u, put j v⟫_ℂ = 0),
      let Z : RegisteredClockBlocks := ⟨s, line, G, join, put, apart⟩
      (∀ j hj, (split j).PurePuts Z j d (e j hj) hrev) →
      (∀ j ≥ s.floor, ∀ u, QG.Scalar.Binding.RowMomentum.cut X (Metric.closedBall 0 (r j / 50))
        (put j u) = put j u) ∧
      ∀ A : LineFlights (elementaryInputs c).witness s,
        (∀ j ≥ s.floor, A.fixedBefore Z j (μ := μ₀)) → (∀ j ≥ s.floor, A.Optical μ₀ j) →
      ∃ B : ∀ j, s.floor ≤ j → Z.LineSource A μ₀ j,
        ∀ j hj, (B j hj).negative = (split j).negative ∧
          ∀ u, ∀ᵐ t : ℝ ∂volume, (fun q : Front.Fine × Space3 => (B j hj).fibre u (q.1,t,q.2))
            =ᵐ[ν] ⇑(lineUnwind s j d.C (R j hj) (lineAdditional (e j hj)) u t) := by
  intro split
  choose R norm read shift scalar turn _ range spare using
    fun j (hj : s.floor ≤ j) => W.original L enter d j hs (late.trans hj) hj events terms
      (fun _ => fixed j hj)
  let e := fun j hj => lineSpatialEquiv (split j).positiveProjection
    (split j).positiveInfinite (spare j hj)
  refine ⟨R, e, fun j hj => ⟨norm j hj, range j hj, read j hj⟩, ?_⟩
  intro line G join put apart Z puts
  constructor
  · intro j hj
    have pure := (split j).recoil Z j d (e j hj) (norm j hj) (range j hj)
      (shift j hj) (puts j hj).reversal (puts j hj).shift
    have full : QG.Scalar.Binding.RowMomentum.cut X (Metric.closedBall 0 (r j / 50)) ∘L
        (put j).toContinuousLinearMap = (put j).toContinuousLinearMap :=
      onTotal (pairTotal (join j)) fun a => pure a.1 a.2
    exact DFunLike.congr_fun full
  intro A before optics
  choose B hB using fun j (hj : s.floor ≤ j) =>
    (split j).source Z j d (e j hj) hrev (norm j hj) (range j hj) events (shift j hj)
      (scalar j hj) (turn j hj) (puts j hj) A (before j hj) (optics j hj)
  exact ⟨B, hB⟩

end QG.Scalar.Integration.RegisteredClockBlocks
