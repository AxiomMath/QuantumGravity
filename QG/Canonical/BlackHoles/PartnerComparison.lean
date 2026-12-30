import QG.Canonical.BlackHoles.PartnerWalk

/-! Comparison and extinction bounds uniform over coherent initial row and partner states.
-/

noncomputable section
open MeasureTheory

namespace QG.Canonical.PartnerComparison
open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.IdleLaw

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : ScalarModel.BH.IdleLaw.Setting} {d : Mesh s} {g : Gates F d} {μ : Measure Mat3}
  {D : PartnerFrame.Data s μ} {Y : Walk x H g} {P : PartnerPorts.Data x H F d D}
  (W : PartnerWalk.Data Y P)

def initial (m : ℕ) : Submodule ℂ W.K.E :=
  Submodule.span ℂ (Set.range fun j : Fin (dimension d m) × D.Index =>
    W.body m j.1 (some j.2) x.o)

def initialBall (m : ℕ) : Set W.K.E :=
  {v | v ∈ initial W m ∧ ‖v‖ ≤ 1}

def turnComponentPhys (χ : ℝ → ℝ) (t : ℝ) (i : Fin 2) : Op W.K :=
  W.circlePhys.bounded (fun u => fractional χ (t / period d) u i 0)

def ongoingPhys (χ : ℝ → ℝ) (t : ℝ) (i : Fin 2) (v : W.K.E) : W.K.E :=
  (1 - projector W.empty) (W.energy.bounded (forward 1 t) (turnComponentPhys W χ t i v))

def lastSectorPhys (χ : ℝ → ℝ) (t : ℝ) (i : Fin 3) (v : W.K.E) : x.H.E :=
  ∑ j : Fin 2, Y.emitted.bounded (fun u => lastTurn χ (t / period d) u i j)
    (W.empty.toContinuousLinearMap.adjoint (turnComponentPhys W χ t j v))

/-- Uniform comparison before postselection, with the same interpolation
ramp and emitted spectrum on both sides. -/
structure Close (m : ℕ) (χ : ℝ → ℝ) (bound δ : ℝ) : Prop where
  forward : ∀ v ∈ initialBall W m, ∀ n : ℕ, (n : ℝ) ≤ bound →
    ‖W.Uphys^[n] v - W.U^[n] v‖ ≤ δ
  reverse : ∀ v ∈ initialBall W m, ∀ n : ℕ, (n : ℝ) ≤ bound →
    ‖W.Uphys.symm^[n] v - W.U.symm^[n] v‖ ≤ δ
  turn : ∀ v ∈ initialBall W m, ∀ t : ℝ, |t| ≤ bound → ∀ i : Fin 2,
    ‖turnComponentPhys W χ t i v - W.turnComponent χ t i v‖ ≤ δ
  ongoing : ∀ v ∈ initialBall W m, ∀ t : ℝ, |t| ≤ bound → ∀ i : Fin 2,
    ‖ongoingPhys W χ t i v - W.ongoing χ t i v‖ ≤ δ
  lastSector : ∀ v ∈ initialBall W m, ∀ t : ℝ, |t| ≤ bound → ∀ i : Fin 3,
    ‖lastSectorPhys W χ t i v - W.lastSector χ t i v‖ ≤ δ

/-- The termination date tests the actual launched column. -/
def Finished (noSlots : ℕ) (δ : ℝ) (v : W.K.E) : Prop :=
  ‖W.outPhys v - W.out v‖ ≤ δ ∧ ∀ n ≥ noSlots,
    ‖(1 - projector W.empty) (W.U^[n] v)‖ ≤ δ ∧
    ‖(1 - projector W.empty) (W.Uphys^[n] v)‖ ≤ δ

end QG.Canonical.PartnerComparison
