import QG.Scalar.Fields.Flight.Time.FlightFrameTimeVector

/-! Joint smoothness of the time vector in the quotient and spatial coordinates. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Classical ContDiff

namespace QG.Scalar.Fields

open QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem flight_frame_time_smooth {h : Metric4} {p : QuotientPoint}
    (hh : ∀ (x : Space3) i j, ContDiffAt ℝ ∞ (fun z => h z i j) (p.1,x))
    {a b d : QuotientPoint → ℝ} (ha : ContDiffAt ℝ ∞ a p)
    (hb : ContDiffAt ℝ ∞ b p) (hd : ContDiffAt ℝ ∞ d p)
    (i : Axis) (x : Space3) :
    ContDiffAt ℝ ∞ (fun q : QuotientPoint × Space3 =>
      flightFrameTimeVector h q.1 (a q.1) (b q.1) (d q.1) i q.2) (p,x) := by
  let y (q : QuotientPoint × Space3) : Four := (q.1.1,q.1.2 • q.2)
  have hy : ContDiff ℝ ∞ y :=
    contDiff_fst.fst.prodMk (contDiff_fst.snd.smul contDiff_snd)
  have hEntry (j k : Index) : ContDiffAt ℝ ∞ (fun z => h z j k) (y (p,x)) :=
    hh (p.2 • x) j k
  have hValue (j k : Index) : ContDiffAt ℝ ∞ (fun q => h (y q) j k) (p,x) :=
    (hEntry j k).comp (p,x) hy.contDiffAt
  have hDeriv (j k : Index) :
      ContDiffAt ℝ ∞ (fun q => fderiv ℝ (fun z => h z j k) (y q)) (p,x) :=
    ((hEntry j k).fderiv_right (m := ∞) (by simp)).comp (p,x) hy.contDiffAt
  have hCoord (j : Axis) :
      ContDiffAt ℝ ∞ (fun q : QuotientPoint × Space3 => q.2 j) (p,x) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp (p,x) contDiffAt_snd
  have hRadial : ContDiffAt ℝ ∞
      (fun q : QuotientPoint × Space3 => ∑ j : Axis, h (y q) j.succ i.succ * q.2 j) (p,x) :=
    ContDiffAt.sum fun j _ => (hValue j.succ i.succ).mul (hCoord j)
  have hRadialDeriv : ContDiffAt ℝ ∞ (fun q : QuotientPoint × Space3 =>
      ∑ j : Axis, fderiv ℝ (fun z => h z j.succ i.succ) (y q) (1,0) * q.2 j) (p,x) :=
    ContDiffAt.sum fun j _ =>
      ((hDeriv j.succ i.succ).clm_apply contDiffAt_const).mul (hCoord j)
  have hTemporalDeriv : ContDiffAt ℝ ∞ (fun q : QuotientPoint × Space3 =>
      fderiv ℝ (fun z => h z 0 i.succ) (y q) (0,q.2)) (p,x) :=
    (hDeriv 0 i.succ).clm_apply (contDiffAt_const.prodMk contDiffAt_snd)
  change ContDiffAt ℝ ∞ (fun q : QuotientPoint × Space3 =>
    a q.1 * h (y q) 0 i.succ - b q.1 * (∑ j : Axis, h (y q) j.succ i.succ * q.2 j) +
      d q.1 * ((∑ j : Axis, fderiv ℝ (fun z => h z j.succ i.succ) (y q) (1,0) * q.2 j) -
        fderiv ℝ (fun z => h z 0 i.succ) (y q) (0,q.2))) (p,x)
  exact (((ha.comp (p,x) contDiffAt_fst).mul (hValue 0 i.succ)).sub
    ((hb.comp (p,x) contDiffAt_fst).mul hRadial)).add
    ((hd.comp (p,x) contDiffAt_fst).mul (hRadialDeriv.sub hTemporalDeriv))

end QG.Scalar.Fields
