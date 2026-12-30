import QG.Scalar.Integration.ClockLines.RegisteredLineDyad
import QG.Scalar.Integration.ClockCoordinates.RegisteredLinePureShift
import QG.Scalar.Integration.ClockLines.RegisteredLineResolution

/-! Read the key and age on both installed signs using the two physical
summands chosen at the compression, before the operating plans. -/

noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson
open Canonical.BH (bandProject)
open Canonical.SpatialInput (translate)
open Scattering (RadialMotion)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {c : Constants} {J : ℝ} (Z : RegisteredClockBlocks)
    (W : LineRows c Z.s) {H H' : Hilbert} (L : Spectral H' Front.Fine) (enter : Between H H')
    (d : Canonical.BH.Compression (elementaryInputs c).witness J Z.s)

local notation "X" => (elementaryInputs c).witness
local notation "μ" => W.labels L enter
local notation "ν" => Measure.prod μ (volume : Measure Space3)
local notation "B₀" => QG.Scalar.Binding.NativeRows.residual W.S (QG.Scalar.Binding.NativeSelected.law W.σ) μ

/-- The spatial identity at the eligible rows determines the translation
of each unmodulated fibre. The orthogonal added range fills the remaining
momentum multiplicity at each age. -/
def LineRows.resolution
    (events : ∀ m : RadialMotion, ∀ E, MeasurableSet E → Function.Commute (d.C.P E) (m.act X))
    (terms : ∀ m : RadialMotion, ∀ i ≥ Z.s.floor, Function.Commute (d.Z i) (m.act X))
    (K : ∀ j, LineSplit c (bandProject d j))
    (R : ∀ j, Z.s.floor ≤ j → completedHilbert.E →L[ℂ] Lp completedHilbert.E 2 ν)
    (e : ∀ j (hj : Z.s.floor ≤ j),
      (K j).positive.range ≃ₗᵢ[ℂ] ↥(spatialSpace μ j ⊓ (R j hj).rangeᗮ))
    (read : ∀ j hj, (∀ u, ‖R j hj u‖ = ‖bandProject d j u‖) ∧
      (R j hj).range ≤ spatialSpace μ j ∧
      ∀ u, R j hj u =ᵐ[ν] RegisteredLineReference.spatialRead j
        (lineBandAnalyse d j (lineFractionSpectrum d)) ((B₀).full j) u)
    (puts : ∀ j hj, (K j).PurePuts Z j d (e j hj) (W.reversal L enter))
    {P : LineFlights (elementaryInputs c).witness Z.s}
    (A : ∀ j, Z.s.floor ≤ j → Z.LineSource P μ j)
    (fibre : ∀ j hj u, ∀ᵐ t : ℝ ∂volume,
      (fun q : Front.Fine × Space3 => (A j hj).fibre u (q.1,t,q.2)) =ᵐ[ν]
        ⇑(lineUnwind Z.s j d.C (R j hj) (lineAdditional (e j hj)) u t))
    (g : 𝓢(ℝ, ℝ)) (hg : (∫ z : ℝ, (g z)^2) = 1) (b : ℝ)
    (V : FactorMap (elementaryBoundary c)) :
    LineResolution A g hg b V := by
  refine lineResolution A g hg b V (W.reversal L enter) ?_ ?_
  · intro j hj
    exact (A j hj).unwound_full g hg b d.C _ _ (fibre j hj)
      (lineUnwind_range Z.s j (lineBand_project d j)
        (K j).positiveProjection (K j).positiveOriginal (read j hj).1 (read j hj).2.1
        (e j hj) (lineBand_phase_commute d j))
  intro j hj
  refine (K j).pureShift Z j d (e j hj) (W.reversal L enter)
    (read j hj).1 events ?_ (puts j hj) (A j hj) (fibre j hj)
  refine lineOriginal_translates d (lineFractionSpectrum d) L enter W.σ W.sfinite W.S
    j (R j hj) (read j hj).2.2 ?_ ?_ (W.encoded j) (W.shift j hj)
  · intro Y E hE
    exact ContinuousLinearMap.ext (events (.spatial (c.length • Y)) E hE).symm
  · intro Y b _ E hE
    let m := RadialMotion.spatial (c.length • Y)
    exact ContinuousLinearMap.ext (lineFraction_motion d m (terms m) b E hE).symm

end QG.Scalar.Integration.RegisteredClockBlocks
