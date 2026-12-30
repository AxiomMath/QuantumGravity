import QG.Scalar.Integration.ClockLines.RegisteredLineFullCut
import QG.Scalar.Integration.ClockLines.RegisteredLineTransport
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineTranslateMate

/-! The original and added put equations for centre translations
already enforce the physical momentum bound on the full clock block. -/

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
open QG.Spectral (translations)

variable (d : Canonical.BH.Compression (elementaryInputs c).witness J Z.s)
    (K : LineSplit c (bandProject d j)) {μ : Measure Front.Fine} [IsFiniteMeasure μ]

local notation "ν" => μ.prod (volume : Measure Space3)

variable {R : completedHilbert.E →L[ℂ] Lp completedHilbert.E 2 (μ.prod (volume : Measure Space3))}
    (e : K.positive.range ≃ₗᵢ[ℂ] ↥(spatialSpace μ j ⊓ R.rangeᗮ))

local notation "D" => lineAdditional e

/-- Centre shift on the full spatial product, before free modulation. -/
abbrev lineSpatialShift (m : Measure Front.Fine) [IsFiniteMeasure m] (Y : Space3) :=
  lineSpatialAction m (LinearIsometryEquiv.refl ℂ completedHilbert.E)
    id (MeasurePreserving.id m) (LinearIsometryEquiv.refl ℝ Space3) Y

theorem lineSpatialShift_ae (Y : Space3) (v : Lp completedHilbert.E 2 ν) :
    ∀ᵐ q ∂ν, lineSpatialShift μ Y v q = v (q.1, q.2 - Y) :=
  lineSpatialAction_ae μ _ _ _ _ Y v

theorem lineSpatialShift_original (Y : Space3)
    (shift : ∀ u, ∀ᵐ q ∂ν, R (translate X Y u) q = R u (q.1, q.2 - Y))
    (u : completedHilbert.E) :
    lineSpatialShift μ Y (R u) = R (translate X Y u) := by
  apply Lp.ext
  filter_upwards [lineSpatialShift_ae Y (R u), shift u] with q hq hq'
  exact hq.trans hq'.symm

theorem lineTranslate_onto (x : Realized c) (Y : Space3) :
    Function.Surjective (translate x Y) :=
  (translations x.F.charge c.hbar (0, c.length • Y)).surjective

/-- The outer momentum cut is a consequence of the two actions,
including on the reflected summand. -/
theorem LineSplit.recoil
    (norm : ∀ u, ‖R u‖ = ‖bandProject d j u‖) (range : R.range ≤ spatialSpace μ j)
    (shift : ∀ Y u, ∀ᵐ q ∂ν, R (translate X Y u) q = R u (q.1, q.2 - Y))
    (reversal : ∀ u a, M (putPair u a) = putPair (M u) (lineReflection Z.line a))
    (placed : ∀ Y, K.Places Z j D (translate X Y) (lineSpatialShift μ Y)) :
    ∀ u a, QG.Scalar.Binding.RowMomentum.cut X (Metric.closedBall 0 (r j / 50)) (putPair u a) = putPair u a := by
  refine lineFull_cut Z c j K.complete K.exchange reversal
    (linePair_cut Z c μ j R norm range ?_) (linePair_cut Z c μ j D (lineAdditional_norm e) ?_ ?_)
  · exact fun Y u => ⟨translate X Y u, (placed Y).1 u, shift Y u⟩
  · rw [lineAdditional_range]
    exact inf_le_left
  intro Y u
  let z := (D).adjoint (lineSpatialShift μ Y (D u))
  have he := K.added_action Z j d e (translate X Y) (LinearIsometryEquiv.refl ℂ completedHilbert.E)
    id (MeasurePreserving.id μ) (LinearIsometryEquiv.refl ℝ Space3) Y (fun _ => rfl)
    (lineTranslate_onto X Y) (lineSpatialShift_original Y (shift Y)) u
  have read : D z = lineSpatialShift μ Y (D u) := he.1
  have fixed : K.positive z = z := he.2
  refine ⟨z, ?_, ?_⟩
  · rw [fixed]
    exact (placed Y).2 u
  · rw [read]
    exact lineSpatialShift_ae Y _

end QG.Scalar.Integration.RegisteredClockBlocks
