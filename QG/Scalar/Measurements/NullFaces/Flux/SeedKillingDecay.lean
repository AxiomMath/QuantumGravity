import QG.Scalar.Fields.Peierls.WaitCausalGaugeRestoration
import QG.Scalar.Geometry.Dirichlet.RateRealization

/-! Decay of the actual restoring gauge on each fixed leaf of a signed wait. -/

noncomputable section

open Bornology Filter QG.ScalarModel QG.Scalar.Fields QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Geometry (auxiliarySlot_mem)
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- At a fixed interior date the flat-gauge correction vanishes at
spatial infinity. Each correction slot has an order-two Dirichlet
representative. The actual stationary lift has lapse tending to one
and shift tending to zero on the same leaf. -/
theorem wait_flatGaugeCorrectionVector_tendsto_cobounded
    {c : Constants} {x : Realized c} (e : QG.Canonical.Background x)
    {d : History} {i : ℕ} (hd : QG.Canonical.Regular e d) (hi : i < d.length)
    {t : ℝ} (ht : t ∈ interior d i) (u : ℝ → Potential 2) :
    Tendsto (fun y => wait_flatGaugeCorrectionVector e d i u (t,y))
      (cobounded Space3) (𝓝 0) := by
  let a := e.lift (QG.Canonical.segment e d i t)
  let p : Auxiliary 2 := (0,u t)
  have hStat := (segment_branch e hd hi ht).stationary
  have hLapseAux : Tendsto a.2.1 (cobounded Space3) (𝓝 0) :=
    (hStat.regular a.2.1 (auxiliarySlot_mem a (true,none))).2.1
  have hLapse : Tendsto (fun y => waitLapse e d i (t,y)) (cobounded Space3) (𝓝 1) := by
    simpa only [waitLapse, a, add_zero] using hLapseAux.const_add 1
  have hShift (k : Axis) : Tendsto (fun y => waitShift e d i (t,y) k)
      (cobounded Space3) (𝓝 0) :=
    (hStat.regular (a.2.2 k) (auxiliarySlot_mem a (true,some k))).2.1
  have hNormal : Tendsto (realizeAux p).2.1 (cobounded Space3) (𝓝 0) :=
    scalarValue_tendsto (slot (true,none) p)
  have hTangential (k : Axis) : Tendsto ((realizeAux p).2.2 k) (cobounded Space3) (𝓝 0) :=
    scalarValue_tendsto (slot (true,some k) p)
  let rate (y : Space3) := (realizeAux p).2.1 y / waitLapse e d i (t,y)
  have hRate : Tendsto rate (cobounded Space3) (𝓝 0) := by
    simpa only [rate, Pi.div_def, zero_div] using hNormal.div hLapse one_ne_zero
  have hCoords : Tendsto
      (fun y k => (realizeAux p).2.2 k y - rate y * waitShift e d i (t,y) k)
      (cobounded Space3) (𝓝 (0 : Axis → ℝ)) := by
    apply tendsto_pi_nhds.mpr
    intro k
    simpa only [Pi.zero_apply, zero_mul, sub_zero] using
      (hTangential k).sub (hRate.mul (hShift k))
  have hSpatial : Tendsto
      (fun y => WithLp.toLp 2 (fun k => (realizeAux p).2.2 k y - rate y * waitShift e d i (t,y) k))
      (cobounded Space3) (𝓝 (0 : Space3)) :=
    ((PiLp.continuous_toLp 2 _).tendsto _).comp hCoords
  exact hRate.prodMk_nhds hSpatial

end QG.Scalar.Measurements.Stations
