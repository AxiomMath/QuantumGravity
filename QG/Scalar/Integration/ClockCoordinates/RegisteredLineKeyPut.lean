import QG.Scalar.Integration.ClockLines.RegisteredLineResolution
import QG.Scalar.Integration.Shapes.RegisteredSliceRead

/-! Assemble positive polygon slices from tests on the original own-key ranges. -/

noncomputable section

open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace SchwartzMap

namespace QG.Scalar.Integration.RegisteredEmission.RawCopies

open ScalarModel ScalarModel.BH Boson Witness Recognition
open RegisteredClockBlocks
open QG.Scalar.Microscopic.ClockAnalysisDilation (ClockLabel)
open QG.Scalar.Microscopic.PhysicalClockResolution (AngularActions)
open QG.Scalar.Microscopic.PhysicalPolygonRead (IsOccupied)
open private clockProjection_mul spectrumProject from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockHalves

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {c : Constants} {Z : RegisteredClockBlocks} {μ : Measure Front.Fine} [IsFiniteMeasure μ]
    {P : LineFlights (elementaryInputs c).witness Z.s}
    {A : ∀ j, Z.s.floor ≤ j → Z.LineSource P μ j}
    {g : 𝓢(ℝ, ℝ)} {hg : (∫ z : ℝ, (g z)^2) = 1} {b : ℝ}
    {V : FactorMap (elementaryBoundary c)}
    {IZ : Iso completedHilbert completedHilbert} {C : ℝ} {N : ℕ}
    (D : RawCopies (elementaryInputs c).witness IZ C N)
    (Y : LineResolution (Z := Z) (μ := μ) (P := P) A g hg b V)

local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)
local notation "slice[" q "]" => D.keyCut Y.σ (Z.half V.map true) (Prod.fst (D.s q)) q

/-- The measurable key event and the commuting positive half give the
orthogonal own-key projection, with its physical angular actions. -/
theorem lineKeyCut_laws (q : D.Key) :
    Body.project slice[q] ∧ AngularActions (x := X) slice[q] := by
  let j := (D.s q).1
  let U : Set ClockLabel := {D.s q} ×ˢ univ
  have hU : MeasurableSet U := (measurableSet_singleton _).prod MeasurableSet.univ
  change Body.project ((Y.σ j).P U * Z.half V.map true j) ∧
    AngularActions (x := X) ((Y.σ j).P U * Z.half V.map true j)
  refine ⟨clockProjection_mul (spectrumProject (Y.σ j) hU) (Z.half_project V.map true j)
    (Y.cuts j U hU).symm, ?_⟩
  have hHalf : AngularActions (x := X) (Z.half V.map true j) := by
    by_cases hj : Z.s.floor ≤ j
    · exact (A j hj).pairs.halfActions hj V
    · have hZero : Z.half V.map true j = 0 := ite_eq_right hj
      have hZeroActions : AngularActions (x := X) (0 : Op completedHilbert) :=
        ⟨fun _ _ => Commute.zero_left _, fun _ => (map_zero _).symm,
          fun _ _ _ => (map_zero _).symm⟩
      exact hZero.symm ▸ hZeroActions
  have hEvent := Y.events j U hU
  refine ⟨fun S hS => (hEvent.momentum S hS).mul_left (hHalf.momentum S hS), ?_, ?_⟩
  · intro v
    exact (congrArg ((Y.σ j).P U) (hHalf.scalar v)).trans (hEvent.scalar _)
  · intro R hR v
    exact (congrArg ((Y.σ j).P U) (hHalf.rotation R hR v)).trans (hEvent.rotation R hR _)

/-- Extend angular tests on each fixed slice to the put composed with its
key projection, keeping the supplied put as the slice map. -/
def linePositiveSlices (put : D.Key → Op (X).H)
    (hContract : ∀ q v, slice[q] v = v → ‖put q v‖ ≤ ‖v‖)
    (hRead : ∀ q v, slice[q] v = v →
      put q v ∈ closure (Submodule.span ℂ (D.waves 0 (D.s q).1) : Set (X).H.E))
    (hOccupied : ∀ q v, slice[q] v = v → IsOccupied (x := X) (D.chart q) (put q v))
    (hReflected : ∀ q u v, slice[q] u = u → slice[q] v = v →
      ⟪put q u, (X).θ.boundary.symmetry.mate (put q v)⟫_ℂ = 0)
    (hMomentum : ∀ q (U : Set Space3), MeasurableSet U → ∀ v, slice[q] v = v →
      put q ((X).F.charge.P (Prod.snd ⁻¹' U) v) = (X).F.charge.P (Prod.snd ⁻¹' U) (put q v))
    (hSign : ∀ q v, slice[q] v = v →
      put q ((X).θ.boundary.symmetry.sign v) = (X).θ.boundary.symmetry.sign (put q v))
    (hRotation : ∀ q (R : Lorentz), R.L (1, 0) = (1, 0) → ∀ v, slice[q] v = v →
      put q ((X).F.boost R v) = (X).F.boost R (put q v)) :
    D.PositiveSlices Y.σ (Z.half V.map true) := by
  refine ⟨put, hContract, hRead, hOccupied, hReflected, ?_⟩
  intro q
  let K : Op (X).H := slice[q]
  obtain ⟨hProject, hActions⟩ := D.lineKeyCut_laws Y q
  have hFixed (v : (X).H.E) : K (K v) = K v :=
    DFunLike.congr_fun hProject.2 v
  have commutePut (T : Op (X).H) (hCut : Function.Commute K T)
      (hPut : ∀ v, K v = v → put q (T v) = T (put q v)) :
      Function.Commute (put q * K) T :=
    fun v => (congrArg (put q) (hCut v)).trans (hPut (K v) (hFixed v))
  refine ⟨?_, ?_, ?_⟩
  · intro U hU
    exact ContinuousLinearMap.ext (commutePut ((X).F.charge.P (Prod.snd ⁻¹' U))
      (DFunLike.congr_fun (hActions.momentum U hU).eq) (hMomentum q U hU))
  · exact commutePut (unitaryOp (X).θ.boundary.symmetry.sign) hActions.scalar (hSign q)
  · intro R hR
    exact commutePut (unitaryOp ((X).F.boost R)) (hActions.rotation R hR) (hRotation q R hR)

end QG.Scalar.Integration.RegisteredEmission.RawCopies
