import QG.Scalar.Integration.ClockCoordinates.RegisteredLineCentreMotion
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineFibreAction
import QG.Scalar.Integration.ClockLines.RegisteredLineSplit
import QG.Scalar.Integration.ClockLines.RegisteredLineSplitPut

/-! Transport the same pure pair through the placed block and the
unwound coefficient. The action on the added summand is determined
by the spatial action on the orthogonal complement. -/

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

/-- The two tests on the original and positive added puts. The added
action is read back with the adjoint of the chosen spatial isometry. -/
def LineSplit.Places {P : Op completedHilbert} (K : LineSplit c P)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (D : completedHilbert.E →L[ℂ] E) (U : Op completedHilbert) (G : E →ₗᵢ[ℂ] E) : Prop :=
  (∀ u a, U (putPair (P u) a) = putPair (P (U u)) a) ∧
    ∀ u a, U (putPair (K.positive u) a) = putPair (D.adjoint (G (D u))) a

variable (d : Canonical.BH.Compression (elementaryInputs c).witness J Z.s)
    (K : LineSplit c (bandProject d j)) {μ : Measure Front.Fine} [IsFiniteMeasure μ]

local notation "ν" => μ.prod (volume : Measure Space3)

variable {R : completedHilbert.E →L[ℂ] Lp completedHilbert.E 2 (μ.prod (volume : Measure Space3))}
    (e : K.positive.range ≃ₗᵢ[ℂ] ↥(spatialSpace μ j ⊓ R.rangeᗮ))

local notation "D" => lineAdditional e

variable (U : Op completedHilbert) (W : Unitary completedHilbert completedHilbert)
    (T : Front.Fine → Front.Fine) (hT : MeasurePreserving T μ μ)
    (B : Space3 ≃ₗᵢ[ℝ] Space3) (Y : Space3)

local notation "G" => lineSpatialAction μ W T hT B Y

theorem LineSplit.added_action
    (tag : ∀ q, (T q).1.1 = q.1.1)
    (onto : Function.Surjective U) (action : ∀ u, G (R u) = R (U u))
    (u : completedHilbert.E) :
    D ((D).adjoint (G (D u))) = G (D u) ∧
      K.positive ((D).adjoint (G (D u))) = (D).adjoint (G (D u)) := by
  have hW : Set.MapsTo G (spatialSpace μ j) (spatialSpace μ j) :=
    spatialSpace_mapsTo μ hT tag W B Y j (lineSpatialAction_ae μ W T hT B Y)
  refine lineAdditional_action e K.positiveProjection G hW ?_ u
  intro v
  obtain ⟨w, rfl⟩ := onto v
  exact ⟨w, action w⟩

/-- The reflected put action, the two unwinding phases, and the joint
release law all use the very same transported input. -/
theorem LineSplit.transport
    (norm : ∀ u, ‖R u‖ = ‖bandProject d j u‖)
    (tag : ∀ q, (T q).1.1 = q.1.1)
    (onto : Function.Surjective U) (action : ∀ u, G (R u) = R (U u))
    (events : ∀ E, MeasurableSet E → Commute U (d.C.P E))
    (mate : Function.Commute M U)
    (reversal : ∀ u a, M (putPair u a) = putPair (M u) (lineReflection Z.line a))
    (placed : K.Places Z j D U G)
    {f : completedHilbert.E → ReleaseIndex → completedHilbert.E}
    (meas : ∀ u, StronglyMeasurable (f u))
    (fibre : ∀ u, ∀ᵐ t : ℝ ∂volume, (fun q : Front.Fine × Space3 => f u (q.1,t,q.2))
        =ᵐ[ν] ⇑(lineUnwind Z.s j d.C R D u t))
    (u : completedHilbert.E) :
    ∃ z, (∀ a, U (putPair u a) = putPair z a) ∧
      ∀ᵐ p : ReleaseIndex ∂(μ.prod (volume : Measure (ℝ × Space3))),
        f z p = W (f u (T p.1, p.2.1, B p.2.2 - Y)) := by
  let A (v : completedHilbert.E) := (D).adjoint (G (D v))
  have hA := K.added_action Z j d e U W T hT B Y tag onto action
  obtain ⟨z, hz, ho, ha⟩ := lineSplit_put Z c j (lineBand_project d j)
    K.positiveProjection K.negativeProjection K.positiveOriginal K.negativeOriginal
    K.apart K.complete K.exchange U mate U A (fun v => (hA v).2) reversal placed.1 placed.2 u
  refine ⟨z, hz, lineFibre_action μ W T hT B Y (meas u) (meas z) (fibre u) (fibre z) ?_⟩
  intro t
  have hpositive : K.positive z = K.positive (A u) := ha.trans (hA u).2.symm
  have hphase : d.C.bounded (forward 1 (-t)) (U u) = U (d.C.bounded (forward 1 (-t)) u) :=
    (DFunLike.congr_fun (linePhase_commute d U events t).eq u).symm
  rw [lineUnwind_parts Z.s j norm (lineAdditional_norm e) (lineBand_phase_commute d j)
    ho hpositive]
  erw [hphase, ← action, show D (A u) = G (D u) from (hA u).1]
  simp only [lineUnwind, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, map_add]
  rfl

end QG.Scalar.Integration.RegisteredClockBlocks
