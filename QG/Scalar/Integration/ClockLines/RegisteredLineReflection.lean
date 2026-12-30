import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedOutput
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedStopped

/-! The negative Fourier column is determined by the positive one.
Reverse the centre momentum alone and take the physical mate at both ends. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH
open QG.Scalar.Binding.OccupiedOutput (reverseMomentum reverseMomentum_preserving)
open Canonical.ReleasedColumn (JointIndex ReleaseIndex)
open private mate_norm from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedStopped

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} (x : Realized c)

private def conjugateField {α : Type} [MeasurableSpace α] (ν : Measure α) :
    Lp x.H.E 2 ν →ₛₗᵢ[starRingEnd ℂ] Lp x.H.E 2 ν where
  toLinearMap := ((QG.Scalar.Binding.RowMate.mateOp x.θ.boundary.symmetry).compLpL 2 ν).toLinearMap
  norm_map' v := by
    let T := QG.Scalar.Binding.RowMate.mateOp x.θ.boundary.symmetry
    change ‖T.compLpL 2 ν v‖ = ‖v‖
    have h : ∀ᵐ p ∂ν, ‖T.compLpL 2 ν v p‖ = ‖v p‖ := by
      filter_upwards [T.coeFn_compLpL v] with p hp
      exact (congrArg norm hp).trans (mate_norm (x := x) _)
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ he => he.le))
      (Lp.norm_le_norm_of_ae_le (h.mono fun _ he => he.ge))

private theorem conjugateField_ae {α : Type} [MeasurableSpace α] (ν : Measure α)
    (v : Lp x.H.E 2 ν) :
    conjugateField x ν v =ᵐ[ν] fun p => x.θ.boundary.symmetry.mate (v p) :=
  (QG.Scalar.Binding.RowMate.mateOp x.θ.boundary.symmetry).coeFn_compLpL v

variable (μ : Measure Front.Fine) [IsFiniteMeasure μ]

local notation "ν" => μ.prod (volume : Measure (ℝ × Space3))
local notation "ρ" => μ.prod (volume : Measure (ℝ × ℝ × Space3))

/-- The double conjugation is complex-linear, including on unused input. -/
def reflectedLine (T : Lp x.H.E 2 ν →ₗᵢ[ℂ] Lp x.H.E 2 ρ) : Lp x.H.E 2 ν →ₗᵢ[ℂ] Lp x.H.E 2 ρ :=
  let R : Lp x.H.E 2 ρ →ₗᵢ[ℂ] Lp x.H.E 2 ρ :=
    Lp.compMeasurePreservingₗᵢ ℂ reverseMomentum (reverseMomentum_preserving μ)
  let A : Lp x.H.E 2 ν →ₛₗᵢ[starRingEnd ℂ] Lp x.H.E 2 ρ :=
    (R.comp T).comp (conjugateField x ν)
  (conjugateField x ρ).comp A

set_option maxHeartbeats 900000 in
theorem reflectedLine_ae (T : Lp x.H.E 2 ν →ₗᵢ[ℂ] Lp x.H.E 2 ρ) (v w : Lp x.H.E 2 ν)
    (h : v =ᵐ[ν] fun p => x.θ.boundary.symmetry.mate (w p)) :
    reflectedLine x μ T v =ᵐ[ρ] fun p : JointIndex =>
      x.θ.boundary.symmetry.mate (T w (p.1,p.2.1,p.2.2.1,-p.2.2.2)) := by
  have eq : conjugateField x ν v = w := by
    apply Lp.ext
    refine (conjugateField_ae x ν v).trans ?_
    filter_upwards [h] with p he
    exact (congrArg x.θ.boundary.symmetry.mate he).trans
      (x.θ.boundary.symmetry.involutive (w p))
  change conjugateField x ρ (Lp.compMeasurePreserving reverseMomentum
    (reverseMomentum_preserving μ) (T (conjugateField x ν v))) =ᵐ[ρ] _
  rw [eq]
  refine (conjugateField_ae x ρ _).trans ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving (T w) (reverseMomentum_preserving μ)] with p hp
  exact congrArg x.θ.boundary.symmetry.mate hp

end QG.Scalar.Integration.RegisteredClockBlocks
