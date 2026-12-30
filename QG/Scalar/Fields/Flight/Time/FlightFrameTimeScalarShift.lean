import QG.Scalar.Fields.Slices.SliceSourcedSpacetime
import QG.Scalar.Geometry.ForwardRates.PositionInput

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open Filter MeasureTheory
open scoped InnerProductSpace

open private stationaryGraph_tangent_translate from QG.Scalar.Fields.Slices.SliceSourcedSpacetime

set_option autoImplicit false

def flightFrameTimeScalar (i : Component ⊕ AuxiliarySlot)
    (D : Phase →L[ℝ] Auxiliary 2) : Phase →L[ℝ] ScalarCompletion 2 :=
  match i with
  | .inl j => positionInput j
  | .inr j => slot j ∘L D

theorem flight_frame_time_scalar_shift {c : Constants} (E : StationaryEnergy c)
    {y v : Amp} (hy : inBall E.radius y) (hv : SmoothEnergy v)
    (i : Component ⊕ AuxiliarySlot) (a : Axis) (x : Space3) :
    let P := fun y v => flightFrameTimeScalar i (fderiv ℝ E.w (coordinates 2 y)) (coordinates 2 v)
    let L := scalarDerivativeL2 [a] (by simp) (by simp)
    L (P y (DS.translate x v)) =
      realL2Shift (-x) (L (P (DS.translate (-x) y) v)) := by
  dsimp only
  cases i with
  | inl j =>
    simp only [flightFrameTimeScalar]
    let L := scalarDerivativeL2 [a] (by simp) (by simp)
    have hPull := (measurePreserving_add_right volume (-x)).quasiMeasurePreserving.ae
      (positionInput_derivative_ae hv j [a] (by simp) (by simp))
    apply Lp.ext
    filter_upwards [positionInput_derivative_ae (smoothEnergy_translate hv x) j [a] (by simp) (by simp),
      realL2Shift_ae (-x) (L (positionInput j (coordinates 2 v))), hPull] with r hMoved hShift hOriginal
    rw [hMoved, hShift, hOriginal]
    have hPosition : position (DS.translate x v) j = fun s => position v j (s + -x) := by
      simpa only [neg_neg] using funext (position_translate_neg v j (-x))
    rw [hPosition]
    change fderiv ℝ (fun s : Space3 => position v j (s + -x)) r (axis a) =
      fderiv ℝ (position v j) (r + -x) (axis a)
    rw [fderiv_comp_add_right]
  | inr j =>
    have hy' : inBall E.radius (DS.translate (-x) y) := by
      refine ⟨X_translate hy.1 _, ?_⟩
      rw [xNorm_translate]
      exact hy.2
    have hCancel : DS.translate x (DS.translate (-x) y) = y := by
      funext k
      simp only [DS.translate, inner_neg_right, neg_neg, smul_smul]
      rw [cis, cis, ← Complex.exp_add]
      simp
    have hTangent := stationaryGraph_tangent_translate E hy' (hv 2) (-x)
    rw [neg_neg, hCancel] at hTangent
    simp only [flightFrameTimeScalar, ContinuousLinearMap.comp_apply]
    rw [hTangent, slot_shift, scalarDerivativeL2_shift]

end QG.Scalar.Fields
