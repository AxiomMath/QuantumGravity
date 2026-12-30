import QG.Scalar.Integration.ClockLines.RegisteredLinePlacedCut
import QG.Scalar.Integration.ClockLines.RegisteredLineSource
import QG.Scalar.Scattering.Radial.RadialMotion

/-! The actual pair tests for the stopped line on the same positive
and negative spaces as the clock. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson
open Canonical.ReleasedColumn (ReleaseIndex)
open Canonical.BH (bandProject)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {J : ℝ} (Z : RegisteredClockBlocks) (j : ℕ)

local notation "X" => (elementaryInputs c).witness
local notation "M" => (X).θ.boundary.symmetry.mate
local notation "putPair" => (fun (u : completedHilbert.E) (a : Z.line.H.E) =>
  Z.put j ((Z.join j).pair u a))

open Canonical.SpatialInput (translate)
open QG.Scalar.Binding.MovingAttachmentRotation (restLift)
open QG.Scalar.Binding.OccupiedLineActions (rowGuard)
open Scattering (RadialMotion)

variable (d : Canonical.BH.Compression (elementaryInputs c).witness J Z.s)
    (K : LineSplit c (bandProject d j)) {μ : Measure Front.Fine} [IsFiniteMeasure μ]

local notation "ν" => μ.prod (volume : Measure Space3)

variable {R : completedHilbert.E →L[ℂ] Lp completedHilbert.E 2 (μ.prod (volume : Measure Space3))}
    (e : K.positive.range ≃ₗᵢ[ℂ] ↥(spatialSpace μ j ⊓ R.rangeᗮ))

local notation "D" => lineAdditional e

local notation "sgn" => (X).θ.boundary.symmetry.sign
local notation "idS" => LinearIsometryEquiv.refl ℝ Space3
local notation "rot" => (X).F.boost
local notation "release" => μ.prod (volume : Measure (ℝ × Space3))

variable (hrev : MeasurePreserving Front.reverse μ μ)

local notation "GS" => lineSpatialAction μ sgn Front.reverse hrev idS 0
local notation "GR" => (fun (A : Lorentz) (hA : A.L (1,0) = (1,0)) =>
  lineSpatialAction μ (rot A) id (MeasurePreserving.id μ) (restLift A hA).momentum.symm 0)

/-- The physical tests on the two placed summands. The negative
action and joint coefficient equations are derived below. -/
structure LineSplit.PurePuts : Prop where
  reversal : ∀ u a, M (putPair u a) = putPair (M u) (lineReflection Z.line a)
  shift : ∀ Y, K.Places Z j D (translate X Y) (lineSpatialShift μ Y)
  scalar : K.Places Z j D (unitaryOp sgn) GS
  rotation : ∀ A hA, K.Places Z j D (unitaryOp (rot A)) (GR A hA)

/-- The optical test before modulation concerns only the centre
dependence of the stopped apparatus on the retained guard. -/
def LineFlights.fixedBefore (P : LineFlights (elementaryInputs c).witness Z.s) : Prop :=
  ∀ Y : Space3, ∀ᵐ p : ReleaseIndex ∂release, rowGuard Z.s j p →
    P.before j p = P.before j (p.1, p.2.1, p.2.2 - Y)

/-- A single spatial read with its three original actions determines the
joint positive column and the reflected store for all line vectors. -/
theorem LineSplit.source
    (norm : ∀ u, ‖R u‖ = ‖bandProject d j u‖) (range : R.range ≤ spatialSpace μ j)
    (events : ∀ m : RadialMotion, ∀ E, MeasurableSet E → Function.Commute (d.C.P E) (m.act X))
    (shift : ∀ Y u, ∀ᵐ q ∂ν, R (translate X Y u) q = R u (q.1, q.2 - Y))
    (sign : ∀ u, GS (R u) = R (sgn u))
    (turn : ∀ A hA u, GR A hA (R u) = R (rot A u))
    (puts : K.PurePuts Z j d e hrev)
    (P : LineFlights (elementaryInputs c).witness Z.s)
    (fixed : P.fixedBefore Z j (μ := μ)) (optics : P.Optical μ j) :
    ∃ L : Z.LineSource P μ j, L.negative = K.negative ∧
      ∀ u, ∀ᵐ t : ℝ ∂volume, (fun q : Front.Fine × Space3 => L.fibre u (q.1,t,q.2))
        =ᵐ[ν] ⇑(lineUnwind Z.s j d.C R D u t) := by
  obtain ⟨_, f, gram, meas, fibre⟩ := exists_nativeGram Z j d μ norm range
    K.positiveProjection K.negativeProjection K.positiveOriginal K.complete e
  suffices h : Z.LinePairs j μ P f from
    ⟨⟨K.negative, f, gram, h, optics⟩, rfl, fibre⟩
  refine ⟨puts.reversal, ?_, ?_, ?_⟩
  · intro Y u
    have hc (E : Set ℝ) (hE : MeasurableSet E) : Commute (translate X Y) (d.C.P E) :=
      ContinuousLinearMap.ext (events (.spatial (c.length • Y)) E hE).symm
    obtain ⟨z, hz, hg⟩ := K.transport Z j d e (translate X Y)
      (LinearIsometryEquiv.refl ℂ completedHilbert.E) id (MeasurePreserving.id μ)
      idS Y norm (fun _ => rfl) (lineTranslate_onto X Y) (lineSpatialShift_original Y (shift Y))
      hc (lineTranslate_mate X Y) puts.reversal (puts.shift Y) meas fibre u
    refine ⟨z, hz, ?_⟩
    filter_upwards [hg, fixed Y] with p hp hq q guard
    have he : f z p = f u (p.1,p.2.1,p.2.2 - Y) := hp
    rw [he, hq guard]
  · intro u
    have hc (E : Set ℝ) (hE : MeasurableSet E) : Commute (unitaryOp sgn) (d.C.P E) :=
      ContinuousLinearMap.ext (events .sign E hE).symm
    obtain ⟨z, hz, hg⟩ := K.transport Z j d e (unitaryOp sgn) sgn Front.reverse hrev
      idS 0 norm (fun _ => rfl) (sgn).surjective sign hc (QG.Scalar.Binding.RowSign.mate_sign X)
      puts.reversal puts.scalar meas fibre u
    refine ⟨z, hz, ?_⟩
    filter_upwards [hg] with p hp
    rw [sub_zero] at hp
    exact hp
  · intro A hA u
    have hc (E : Set ℝ) (hE : MeasurableSet E) : Commute (unitaryOp (rot A)) (d.C.P E) :=
      ContinuousLinearMap.ext (events (.rotate A hA) E hE).symm
    obtain ⟨z, hz, hg⟩ := K.transport Z j d e (unitaryOp (rot A)) (rot A) id
      (MeasurePreserving.id μ) (restLift A hA).momentum.symm 0 norm (fun _ => rfl)
      (rot A).surjective (turn A hA) hc (QG.Scalar.Binding.BindingSourceMate.rotation X A hA)
      puts.reversal (puts.rotation A hA) meas fibre u
    refine ⟨z, hz, ?_⟩
    filter_upwards [hg] with p hp
    rw [sub_zero] at hp
    exact hp

end QG.Scalar.Integration.RegisteredClockBlocks
