import QG.Scalar.Fields.Flight.Ward.FlightFrameWardSum
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardIntegral

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192


variable {ι : Type} {D : FlightFrameWardField ι}
  {f g : ι → ModeIndex → Label → QuotientPoint → ℝ}


theorem FlightFrameWardField.entry (D : FlightFrameWardField ι)
    {x : Param} (hx : x ∈ D.K) (w : Label) (l : Option (Index × Index)) (a : Option ScalarModel.Four)
    {q : QuotientPoint} (hq : q ∈ D.U) (n : Space3) :
    ContDiffAt ℝ ∞ (fun y : QuotientPoint × Space3 =>
      flightFrameWardEntry (D.field x w) l a (D.point (x,y))) (q,n) := by
  let P (y : QuotientPoint × Space3) := D.point (x,y)
  have hP : ContDiffAt ℝ ∞ P (q,n) :=
    (D.smooth x hx q hq n).comp (q,n) (contDiffAt_const.prodMk contDiffAt_id)
  have hF := D.regular x hx q hq n w l
  cases a with
  | none => exact hF.comp (q,n) hP
  | some d =>
    exact ((hF.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := d))).comp (q,n) hP

theorem FlightFrameWardSum.smooth (hf : FlightFrameWardSum D f)
    (i : ι) (j : ModeIndex) (w : Label) {q : QuotientPoint} (hq : q ∈ D.U) :
    ContDiffAt ℝ ∞ (f i j w) q := by
  induction hf with
  | zero => exact contDiffAt_const
  | @entry E _ _ K hK p hp G hG l a d A m C hC hA =>
    let J (y : QuotientPoint × Space3) :=
      G (p i j,y) *
        flightFrameWardEntry (D.field (D.mark i) w) l a (D.point (D.mark i,y))
    have hJ (b : Angle) : ContDiffAt ℝ ∞ J (q,b.val) :=
      ((hG (p i j) (hp i j) q hq b.val).comp (q,b.val)
        (contDiffAt_const.prodMk contDiffAt_id)).mul
        (D.entry (D.site i) w l a hq b.val)
    exact contDiffAt_const.mul
      (flight_frame_ward_integral hJ (flight_frame_ward_harmonic j d).1).1
  | add _ _ ih jh => exact ih.add jh

theorem FlightFrameWardSum.homogeneous (hf : FlightFrameWardSum D f)
    (h : ∀ x w l a r p, flightFrameWardEntry (D.field x (r • w)) l a p =
        r * flightFrameWardEntry (D.field x w) l a p)
    (i : ι) (j : ModeIndex) (w : Label) (r : ℝ) (q : QuotientPoint) :
    f i j (r • w) q = r * f i j w q := by
  induction hf with
  | zero => exact (mul_zero r).symm
  | @entry E _ _ K hK p hp G hG l a d A m C hC hA =>
    let J (y : Label) (b : Angle) :=
      G (p i j,q,b.val) *
        flightFrameWardEntry (D.field (D.mark i) y) l a (D.point (D.mark i,q,b.val)) *
        flightFrameWardHarmonic j d b.val
    change A j * (∫ b : Angle, J (r • w) b ∂solid) =
      r * (A j * ∫ b : Angle, J w b ∂solid)
    have hJ (b : Angle) : J (r • w) b = r * J w b := by
      dsimp only [J]
      rw [h]
      ring
    simp_rw [hJ, integral_const_mul, mul_left_comm (A j) r]
  | add _ _ ih jh =>
    exact (congrArg₂ (· + ·) ih jh).trans (mul_add _ _ _).symm

end QG.Scalar.Fields
