import QG.Scalar.Integration.Shapes.RegisteredBankOpening
import QG.Scalar.Integration.ClockLines.RegisteredHalfEstimate
import QG.Scalar.Integration.Placement.RegisteredOpeningRamp
import QG.Scalar.Integration.Shapes.RegisteredSliceRead

/-! The signed read and the angle on the unreduced measured clock.
All inputs are on the original blocks or on a single positive key. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson Recognition
open Canonical.EmissionCovariance (Data)
open RegisteredEmission

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} (Z : RegisteredClockBlocks) (V : FactorMap (elementaryBoundary c))

theorem RegisteredClockBlocks.half_reduces (j : ℕ) (h : Z.s.floor ≤ j → Z.Reverses c j)
    {A : Op completedHilbert} (ha : Data (x := (elementaryInputs c).witness) A)
    (hp : Commute (Z.half V.map true j) A) : Commute (Z.Q V.map j) A := by
  let M := (elementaryInputs c).witness.θ.boundary.symmetry.mate
  have invol (v : completedHilbert.E) : M (M v) = v :=
    (elementaryInputs c).witness.θ.boundary.symmetry.involutive v
  have hm (v : completedHilbert.E) : A (M v) = M (A v) := ha.mate v
  have hn (v : completedHilbert.E) : Z.half V.map false j v =
      M (Z.half V.map true j (M v)) :=
    ((Z.half_mate V j h (M v)).trans (congrArg (Z.half V.map false j) (invol v))).symm
  rw [Z.half_sum V.map j]
  apply hp.add_left
  apply ContinuousLinearMap.ext
  intro v
  change Z.half V.map false j (A v) = A (Z.half V.map false j v)
  have comm (u : completedHilbert.E) : Z.half V.map true j (A u) = A (Z.half V.map true j u) :=
    DFunLike.congr_fun hp.eq u
  rw [hn, hn, hm, ← hm v]
  exact congrArg M (comm (M v))

namespace RegisteredEmission.RawCopies

variable {N : ℕ} {τ : ℝ}
    {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table sched N} {IZ : Iso completedHilbert completedHilbert}
    (D : RawCopies (elementaryInputs c).witness IZ (max 22 sched.C) N)
    (O : RegisteredReserveInputs (.marked T))
    (R : ℕ → Spectral completedHilbert QG.Scalar.Microscopic.PhysicalClockFactor.Label)

local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)

/-- Keep the generator sets of the actual slots at every depth.
The mixed shift acts on those same polygons. -/
theorem signed_bank_with_generators {K : ℝ} (hK : 17 ≤ K) (depths : AllDepths (max 22 sched.C) K N)
    (head : O.Q = Z.Q V.map) (reverse : ∀ j ≥ Z.s.floor, Z.Reverses c j)
    (one : Function.Injective D.s)
    (grid : ∀ key, let v := D.s key
      v.2.2 ≤ 1/16 ∧ (∃ n : ℤ, v.2.1 = n * weight Z.s v.1) ∧ ∃ m : ℕ, v.2.2 = m * Z.s.ζ v.1)
    (events : ∀ j U, MeasurableSet U → Data (x := X) ((R j).P U))
    (cuts : ∀ j U, MeasurableSet U → Commute (Z.half V.map true j) ((R j).P U))
    (labels : ∀ j v, ∀ᵐ y ∂(R j).law v, y.1.1 = j)
    (A : D.PositiveSlices R (Z.half V.map true)) :
    ∃ M : Marked.Opening O, ∃ copies : PolygonCopies M.generators (max 22 sched.C) N,
      M.generators.generators = D.waves ∧ M.Bounds ∧ M.angle = openingRampAt D.s ∧ M.resolution = R ∧
      (∀ j v, Z.half V.map true j v = v → HasSum (fun q => A.output j q v) (M.read.column j v)) ∧
      (∀ j v, ‖M.read.column j v‖ ≤ ‖O.Q j v‖) ∧
      (∀ d j v, v ∈ D.slots d j → M.bank.source.shift v = IZ v) ∧
      Function.Injective copies.s ∧
      (∀ key, let v := copies.s key
        v.2.2 ≤ 1/16 ∧ (∃ n : ℤ, v.2.1 = n * weight Z.s v.1) ∧ ∃ m : ℕ, v.2.2 = m * Z.s.ζ v.1) ∧
      (∀ key, uniformFrames (copies.μ key)) ∧
      (∀ key, (copies.chart key).pole = QG.Scalar.Microscopic.PhysicalPolygonPoles.pole) := by
  choose pos test using fun j => A.exists_positive (Z.half_project V.map true) cuts labels one j
  let column : ℕ → Op completedHilbert := fun j => paired X (pos j)
  have estimate (j : ℕ) := Z.half_estimate V j (reverse j) (pos j)
    (fun v => ((test j).1 v).2) (test j).2.1
  have support (j : ℕ) : column j * O.Q j = column j := by
    rw [head]
    exact (estimate j).1
  have hR (j : ℕ) (U) (hU : MeasurableSet U) : Commute (O.Q j) ((R j).P U) := by
    rw [head]
    exact Z.half_reduces V j (reverse j) (events j U hU) (cuts j U hU)
  have angular (j : ℕ) := angular_covariance (x := X) (O.Q j) (O.covariance j) (R j) (events j)
    (openingRampAt D.s) (openingRampAt_measurable D.s Z.s grid)
  let M := D.opening O column support (fun j => (estimate j).2.1)
    (fun j => (test j).2.2.1) R (openingRampAt D.s) (angular 0).1 (angular 0).2.1 hR
  have hM := M.bounds hK depths D.tuples (fun j => (test j).2.2.2)
    (fun j => (angular j).2.2.1) (fun j => (angular j).2.2.2)
  refine ⟨M, D.polygon O.initialSources, rfl, hM, rfl, rfl, ?_, ?_, D.mixed_shift O.initialSources,
    one, grid, D.uniform, D.pole⟩
  · intro j v hv
    have e : M.read.column j v = pos j v := (estimate j).2.2.1 v hv
    rw [e]
    exact ((test j).1 v).1
  · intro j v
    exact ((estimate j).2.2.2 v).trans_eq (congrArg (fun A => ‖A j v‖) head.symm)

/-- On this table the half, directions, positions, chart, reserve,
angle and full unused complement are all fixed before the two plans. -/
theorem signed_bank {K : ℝ} (hK : 17 ≤ K) (depths : AllDepths (max 22 sched.C) K N)
    (head : O.Q = Z.Q V.map) (reverse : ∀ j ≥ Z.s.floor, Z.Reverses c j)
    (one : Function.Injective D.s)
    (grid : ∀ key, let v := D.s key
      v.2.2 ≤ 1/16 ∧ (∃ n : ℤ, v.2.1 = n * weight Z.s v.1) ∧ ∃ m : ℕ, v.2.2 = m * Z.s.ζ v.1)
    (events : ∀ j U, MeasurableSet U → Data (x := X) ((R j).P U))
    (cuts : ∀ j U, MeasurableSet U → Commute (Z.half V.map true j) ((R j).P U))
    (labels : ∀ j v, ∀ᵐ y ∂(R j).law v, y.1.1 = j)
    (A : D.PositiveSlices R (Z.half V.map true)) :
    ∃ M : Marked.Opening O, ∃ copies : PolygonCopies M.generators (max 22 sched.C) N,
      M.Bounds ∧ M.angle = openingRampAt D.s ∧ M.resolution = R ∧
      (∀ j v, Z.half V.map true j v = v → HasSum (fun q => A.output j q v) (M.read.column j v)) ∧
      (∀ j v, ‖M.read.column j v‖ ≤ ‖O.Q j v‖) ∧
      (∀ d j v, v ∈ D.slots d j → M.bank.source.shift v = IZ v) ∧
      Function.Injective copies.s ∧
      (∀ key, let v := copies.s key
        v.2.2 ≤ 1/16 ∧ (∃ n : ℤ, v.2.1 = n * weight Z.s v.1) ∧ ∃ m : ℕ, v.2.2 = m * Z.s.ζ v.1) ∧
      (∀ key, uniformFrames (copies.μ key)) ∧
      (∀ key, (copies.chart key).pole = QG.Scalar.Microscopic.PhysicalPolygonPoles.pole) := by
  obtain ⟨M, copies, _, rest⟩ := D.signed_bank_with_generators Z V O R hK depths head reverse
    one grid events cuts labels A
  exact ⟨M, copies, rest⟩

end RegisteredEmission.RawCopies
end QG.Scalar.Integration
