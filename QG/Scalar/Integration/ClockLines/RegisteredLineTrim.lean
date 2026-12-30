import QG.Scalar.Integration.ClockLines.RegisteredLineFlight
import QG.Scalar.Integration.ClockLines.RegisteredMarkedReadback

/-! The real age trim on the original signed stopped inputs. -/

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH
open Canonical.ReleasedColumn (ReleaseIndex)

set_option autoImplicit false
set_option maxHeartbeats 500000

variable {c : Constants} (x : Realized c) (μ : Measure Front.Fine)

local notation "release" => (μ.prod (volume : Measure (ℝ × Space3)))

/-- The common stop and real trim commute with the boundary mate when the
positive input is evaluated at the block reversal. -/
theorem lineFlightInput_mate (K : Hilbert) (s : Schedule) (j : ℕ)
    (inputMap : K.E →L[ℂ] Lp x.H.E 2 release)
    (blockMate : K.E →SL[starRingEnd ℂ] K.E) (stopped : ReleaseIndex → Op x.H)
    (hInput : ‖inputMap‖ ≤ 1) (hMate : ∀ v, ‖blockMate v‖ = ‖v‖)
    (hStopped : ∀ e z, ‖stopped e z‖ ≤ ‖z‖)
    (hmeas : ∀ (side : Bool) (v : K.E),
      AEStronglyMeasurable (lineFlightCoefficients x μ K s j side inputMap blockMate stopped v) release)
    (v : K.E) :
    lineFlightInput x μ K s j false inputMap blockMate stopped hInput hMate hStopped (hmeas false) v
      =ᵐ[release] fun e : ReleaseIndex => x.θ.boundary.symmetry.mate
        (lineFlightInput x μ K s j true inputMap blockMate stopped hInput hMate hStopped
          (hmeas true) (blockMate v) e) := by
  filter_upwards [lineFlightInput_ae x μ K s j false inputMap blockMate stopped
    hInput hMate hStopped (hmeas false) v, lineFlightInput_ae x μ K s j true inputMap blockMate stopped
      hInput hMate hStopped (hmeas true) (blockMate v)] with e hneg hpos
  rw [hneg, hpos]
  let t := QG.Scalar.Binding.OccupiedTrim.w s j e.2.1
  let y := stopped e (inputMap (blockMate v) e)
  let M := QG.Scalar.Binding.RowMate.mateOp x.θ.boundary.symmetry
  change t • M y = M (t • y)
  simp only [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal]

/-- An age read agreeing inside the trim absorbs the marked interval before
applying the stopped fibre on either original sign. -/
theorem lineFlightInput_project (Z : RegisteredClockBlocks) (j : ℕ) (side : Bool)
    (inputMap : (Z.H j).E →L[ℂ] Lp x.H.E 2 release)
    (blockMate : (Z.H j).E →SL[starRingEnd ℂ] (Z.H j).E) (stopped : ReleaseIndex → Op x.H)
    (hInput : ‖inputMap‖ ≤ 1) (hMate : ∀ v, ‖blockMate v‖ = ‖v‖)
    (hStopped : ∀ e z, ‖stopped e z‖ ≤ ‖z‖)
    (hmeas : ∀ v, AEStronglyMeasurable
      (lineFlightCoefficients x μ (Z.H j) Z.s j side inputMap blockMate stopped v) release)
    (v : (Z.H j).E)
    (hAge : ∀ᵐ e : ReleaseIndex ∂release, e.2.1 ∈ Ioo (4 * r j * Z.s.h j) (r j ^ 4) →
      inputMap (if side then Z.markedInterval ⟨j, side, false, 0⟩ v
        else blockMate (Z.markedInterval ⟨j, side, false, 0⟩ v)) e =
      inputMap (if side then v else blockMate v) e) :
    lineFlightInput x μ (Z.H j) Z.s j side inputMap blockMate stopped hInput hMate hStopped hmeas
        (Z.markedInterval ⟨j, side, false, 0⟩ v) =
      lineFlightInput x μ (Z.H j) Z.s j side inputMap blockMate stopped hInput hMate hStopped hmeas v := by
  apply Lp.ext
  filter_upwards [lineFlightInput_ae x μ (Z.H j) Z.s j side inputMap blockMate stopped
    hInput hMate hStopped hmeas (Z.markedInterval ⟨j, side, false, 0⟩ v),
    lineFlightInput_ae x μ (Z.H j) Z.s j side inputMap blockMate stopped hInput hMate hStopped hmeas v,
    hAge] with e hProjected hOriginal he
  rw [hProjected, hOriginal]
  by_cases hIn : e.2.1 ∈ Ioo (4 * r j * Z.s.h j) (r j ^ 4)
  · simp only [he hIn]
  · have hw := image_eq_zero_of_notMem_tsupport (f := QG.Scalar.Binding.OccupiedTrim.w Z.s j) (x := e.2.1)
      (fun h => hIn (QG.Scalar.Binding.OccupiedTrim.w_support Z.s j h))
    simp only [hw, zero_smul]

end QG.Scalar.Integration.RegisteredClockBlocks
