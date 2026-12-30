import QG.Scalar.Integration.ClockLines.RegisteredLineFractionMotion
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineNativeSupport
import QG.Scalar.Integration.ClockLines.RegisteredLineRawRows

/-! The unplaced positive read, with one finite measure for every
dyad and the physical fraction resolution on the actual compression. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson RegisteredLineReference
open QG.Scalar.Binding.NativeAmbient (Row)
open QG.Scalar.Binding.NativeSelected (law)
open Canonical.SpatialInput (translate)

open Scattering (RadialMotion)
open QG.Scalar.Binding.MovingAttachmentRotation (restLift)
open Canonical.BH (bandProject)

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {c : Constants} {s : Schedule} {J : ℝ}

local notation "X" => (elementaryInputs c).witness
local notation "sgn" => (X).θ.boundary.symmetry.sign
local notation "rot" => (X).F.boost
local notation "idS" => LinearIsometryEquiv.refl ℝ Space3

variable (W : LineRows c s) {H K : Hilbert} (L : Spectral K Front.Fine) (enter : Between H K)
    (d : Canonical.BH.Compression (elementaryInputs c).witness J s)
    (j : ℕ)

local notation "μ" => (W.labels L enter)
local notation "ν" => (Measure.prod μ (volume : Measure Space3))
local notation "hrev" => W.reversal L enter
local notation "B₀" => (QG.Scalar.Binding.NativeRows.residual W.S (law W.σ) μ)
local notation "FZ" => lineFractionSpectrum d
local notation "GS" => lineSpatialAction μ sgn Front.reverse hrev idS 0
local notation "GR" => (fun (A : Lorentz) (hA : A.L (1,0) = (1,0)) =>
  lineSpatialAction μ (rot A) id (MeasurePreserving.id μ) (restLift A hA).momentum.symm 0)
local notation "P" => bandProject d j
local notation "Q" => QG.Scalar.Binding.RowMomentum.cut X (Metric.closedBall 0 (r j / 100))

/-- Use the two eligible-row unitaries and shifts on the same
analysed range. The recoil reduction follows from the shifts. -/
theorem LineRows.original (hs : mesh s) (hj : 10 ≤ j) (late : s.floor ≤ j)
    (events : ∀ m : RadialMotion, ∀ E, MeasurableSet E → Function.Commute (d.C.P E) (m.act X))
    (terms : ∀ m : RadialMotion, ∀ i ≥ s.floor, Function.Commute (d.Z i) (m.act X))
    (cut : Commute Q P → ∀ u, Q (P u) = P u) :
    ∃ R : completedHilbert.E →L[ℂ] Lp completedHilbert.E 2 ν,
      (∀ u, ‖R u‖ = ‖P u‖) ∧
      (∀ u, R u =ᵐ[ν] RegisteredLineReference.spatialRead j (lineBandAnalyse d j FZ) ((B₀).full j) u) ∧
      (∀ Y u, ∀ᵐ q ∂ν, R (translate X Y u) q = R u (q.1, q.2 - Y)) ∧
      (∀ u, GS (R u) = R (sgn u)) ∧ (∀ A hA u, GR A hA (R u) = R (rot A u)) ∧
      (∀ u, Q (P u) = P u) ∧
      R.range ≤ spatialSpace μ j ∧ ¬ FiniteDimensional ℂ ↥(spatialSpace μ j ⊓ R.rangeᗮ) := by
  have fractions (m : RadialMotion) (b : ℝ) (_hb : 0 < b) :=
    lineFraction_motion d m (terms m) b
  have hC (Y : Space3) (E : Set ℝ) (hE : MeasurableSet E) : Commute (translate X Y) (d.C.P E) :=
    ContinuousLinearMap.ext (events (.spatial (c.length • Y)) E hE).symm
  have hZ (Y : Space3) (b : ℝ) (hb : 0 < b) (E : Set ℝ) (hE : MeasurableSet E) :
      Commute (translate X Y) ((FZ b).P E) :=
    ContinuousLinearMap.ext (fractions (.spatial (c.length • Y)) b hb E hE).symm
  obtain ⟨R, norm, read, shift, fixed, range, spare⟩ :=
    exists_nativeOriginal d FZ L enter W.σ W.sfinite W.S j hs hj W.nonzero hC hZ
      (W.encoded j) (W.shift j late) (W.gram j late) cut
  have act := lineOriginal_unitary d FZ L enter W.σ W.sfinite W.S j R read
    events fractions (W.encoded j)
  refine ⟨R, norm, read, shift, ?_, ?_, fixed, range, spare⟩
  · exact act .sign sgn (fun _ => rfl) Front.reverse (.inl rfl) hrev
      (W.reverse j late) idS (W.scalar j late)
  intro A hA
  exact act (.rotate A hA) (rot A) (fun _ => rfl) id (.inr rfl)
    (MeasurePreserving.id μ) (fun _ => MeasurePreserving.id _)
    (restLift A hA).momentum.symm (W.rotation j late A hA)

end QG.Scalar.Integration.RegisteredClockBlocks
