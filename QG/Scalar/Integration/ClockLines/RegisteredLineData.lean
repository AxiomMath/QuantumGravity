import QG.Scalar.Integration.ClockLines.RegisteredLineOptics
import QG.Scalar.Integration.Placement.RegisteredBlockHalves
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedScreen

/-! Use the original clock involution and the measured coefficient
with its unused summand. The row acts on the travelling leg. -/

noncomputable section

open MeasureTheory ContinuousLinearMap

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson
open Canonical.ReleasedColumn (ReleaseIndex JointIndex)
open QG.Scalar.Binding.OccupiedScreen (Carrier)
open private mate_norm from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedStopped

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

/-- The map on the original block before selecting a sign. The stored
summand accounts for the part outside the completed positive input. -/
structure LineData (H K : Hilbert) (μ : Measure Front.Fine) where
  coefficient : K.E →L[ℂ] Lp H.E 2 (μ.prod (volume : Measure (ℝ × Space3)))
  unused : Hilbert
  store : Between K unused
  square : ∀ v, ‖coefficient v‖ ^ 2 + ‖store v‖ ^ 2 = ‖v‖ ^ 2
  raw : ReleaseIndex → Op H
  contract : ∀ e z, ‖raw e z‖ ≤ ‖z‖
  measurable : ∀ z, AEStronglyMeasurable (fun e => raw e z)
    (μ.prod (volume : Measure (ℝ × Space3)))
  fourier : Bool → Lp H.E 2 (μ.prod (volume : Measure (ℝ × Space3))) →ₗᵢ[ℂ]
    Lp H.E 2 (μ.prod (volume : Measure (ℝ × ℝ × Space3)))

variable {c : Constants} {H K : Hilbert} {μ : Measure Front.Fine}

theorem LineData.norm_le (D : LineData H K μ) : ‖D.coefficient‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq (D.square v))

/-- Block reversal through the unplaced put, without a carrier extension. -/
def lineMate (x : Realized c) (put : Iso K x.H) : K.E →SL[starRingEnd ℂ] K.E :=
  put.toContinuousLinearMap.adjoint.comp
    ((QG.Scalar.Binding.RowMate.mateOp x.θ.boundary.symmetry).comp put.toContinuousLinearMap)

theorem lineMate_norm (x : Realized c) (put : Iso K x.H)
    (place : ∀ v, put (lineMate x put v) = x.θ.boundary.symmetry.mate (put v)) (v : K.E) :
    ‖lineMate x put v‖ = ‖v‖ := by
  rw [← put.norm_map (lineMate x put v), place, ← put.norm_map v]
  exact mate_norm (x := x) _

variable (x : Realized c) (D : LineData x.H K μ) (s : Schedule) (j : ℕ)
    (R : Split x.H x.H x.H) (G : Iso x.H x.H) (put : Iso K x.H)
    (place : ∀ v, put (lineMate x put v) = x.θ.boundary.symmetry.mate (put v))

/-- The inputs here do not depend on either of the last two maps.
The signed projection is applied separately by `orderedLine`. -/
def LineData.transform (side : Bool) : K.E →L[ℂ] Carrier x μ :=
  lineFlightTransform x μ K s j side D.coefficient (lineMate x put) (lineFibre x R G D.raw)
    D.norm_le (lineMate_norm x put place) (lineFibre_norm_le x R G D.raw D.contract)
    (lineFlightCoefficients_measurable x R G D.raw μ D.contract D.measurable K s j side
      D.coefficient (lineMate x put)) (D.fourier side)

theorem LineData.transform_le (side : Bool) (v : K.E) :
    ‖D.transform x s j R G put place side v‖ ≤ ‖v‖ :=
  lineFlightTransform_norm_le x μ K s j side D.coefficient (lineMate x put) (lineFibre x R G D.raw)
    D.norm_le (lineMate_norm x put place) (lineFibre_norm_le x R G D.raw D.contract)
    (lineFlightCoefficients_measurable x R G D.raw μ D.contract D.measurable K s j side
      D.coefficient (lineMate x put)) (D.fourier side) v

end QG.Scalar.Integration.RegisteredClockBlocks
