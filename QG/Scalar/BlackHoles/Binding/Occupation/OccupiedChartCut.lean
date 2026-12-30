import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedChartSum
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedReserveMeasurements

/-! The spectral projections on the physical moving output in joint coordinates. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Cell)
open QG.Canonical.ReleasedColumn (JointIndex)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.OccupiedChartCut

open GlobalTableSpectrum (floor)
open OccupiedWorking (reserveWorking cells mem_cells)
open OccupiedChart (row extend row_ae)
open OccupiedChartSum (term term_apply chart chart_ae output output_read)
open OccupiedOutput (joint)
open OccupiedBaseCut (input curry_input)
open OccupiedSynthesis (E)

set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
    {n : ℕ} {C τ : ℝ} (D : OccupiedReserve x p n C τ)
    (μ : Measure Front.Fine) [IsFiniteMeasure μ] (S : Split x.H x.H x.H)
    (G : OccupiedAnalysis.Ordered x.H μ n) (R : ℝ) (ready : Prop)
    {Z : Set (ℝ × Space3)} (hZ : MeasurableSet Z)

local notation "J[" a "]" => OccupiedReserve.attachment D a
local notation "read[" a "]" => ContinuousLinearMap.adjoint (LinearIsometry.toContinuousLinearMap J[a])
local notation "mesh" => cells (floor n) R ready true

theorem row_cut (a : Cell) (ha : floor n ≤ a.scaleIndex ∧ a.band.Nonempty)
    (phase : ℝ) (v : (E c n a).E) :
    ∀ᵐ y ∂joint μ, row μ S G a ha phase (input hZ v) y =
      if (y.2.1, y.2.2.2) ∈ Z then row μ S G a ha phase v y else 0 := by
  let _ : MeasurableSpace x.H.E := borel x.H.E
  let _ : BorelSpace x.H.E := ⟨rfl⟩
  let T := row μ S G a ha phase
  have hz : MeasurableSet {y : JointIndex | (y.2.1, y.2.2.2) ∈ Z} :=
    (measurable_snd.fst.prodMk measurable_snd.snd.snd) hZ
  have hm : Measurable fun y : JointIndex =>
      if (y.2.1, y.2.2.2) ∈ Z then T v y else 0 :=
    Measurable.ite hz (Lp.stronglyMeasurable (T v)).measurable measurable_const
  apply (OccupiedReindex.ae_joint_iff μ
    (measurableSet_eq_fun (Lp.stronglyMeasurable (T (input hZ v))).measurable hm).nullMeasurableSet).mpr
  filter_upwards [row_ae μ S G a ha phase (input hZ v), row_ae μ S G a ha phase v,
    curry_input x hZ v] with z hcut hv hc
  filter_upwards [hcut, hv, Lp.coeFn_zero x.H.E 2 (μ.prod (volume : Measure ℝ))] with e he hu h0
  change T (input hZ v) (e.1,z.1,e.2,z.2) =
    if z ∈ Z then T v (e.1,z.1,e.2,z.2) else 0
  unfold T
  rw [he, hc, hu]
  split_ifs
  · rfl
  · rw [map_zero, h0, Pi.zero_apply, smul_zero]

/-- Extend the intertwining on each physical attachment to the working
projection and to multiplication on the full coefficient representation. -/
theorem output_cut (hμ : μ ≠ 0) (T : Op x.H)
    (hT : ∀ a ∈ mesh, Commute (projector J[a]) T ∧ ∀ v, read[a] (T v) = input hZ (read[a] v)) :
    Commute (reserveWorking D R ready true) T ∧ ∀ v,
      (output D μ S G R ready hμ).read (T (reserveWorking D R ready true v)) =ᵐ[joint μ]
        fun y => if (y.2.1, y.2.2.2) ∈ Z then
          (output D μ S G R ready hμ).read (reserveWorking D R ready true v) y else 0 := by
  have hcomm : Commute (reserveWorking D R ready true) T := by
    change (∑ a ∈ mesh, projector J[a]) * T = T * ∑ a ∈ mesh, projector J[a]
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a ha => (hT a ha).1.eq
  refine ⟨hcomm, fun v => ?_⟩
  have he : T (reserveWorking D R ready true v) = reserveWorking D R ready true (T v) :=
    DFunLike.congr_fun hcomm.eq.symm v
  rw [he]
  have hrow (a : ↥mesh) : ∀ᵐ y ∂joint μ, term D μ S G a (T v) y =
      if (y.2.1, y.2.2.2) ∈ Z then term D μ S G a v y else 0 := by
    obtain ⟨_, _, hfirst, hb, _⟩ := mem_cells.mp a.property
    have ha : floor n ≤ a.val.scaleIndex ∧ a.val.band.Nonempty := ⟨hfirst,hb⟩
    rw [term_apply _ _ _ _ _ ha, term_apply _ _ _ _ _ ha, (hT a a.property).2]
    exact row_cut μ S G hZ a ha b.b _
  filter_upwards [output_read D μ S G R ready hμ (T v), output_read D μ S G R ready hμ v,
    chart_ae D μ S G R ready true (T v), chart_ae D μ S G R ready true v,
    ae_all_iff.mpr hrow] with y hy hv hz hu hall
  rw [hy, hv, hz, hu]
  split_ifs with h
  · exact Finset.sum_congr rfl fun a ha => (hall ⟨a,ha⟩).trans (ite_eq_left h)
  · exact Finset.sum_eq_zero fun a ha => (hall ⟨a,ha⟩).trans (ite_eq_right h)

variable (X : Charges x) (hμ : μ ≠ 0)

local notation "W" => reserveWorking D R (OccupiedSeparation.Ready X.edge R) true
local notation "A" => output D μ S G R (OccupiedSeparation.Ready X.edge R) hμ

/-- The ordinary scalar hard-energy projection is the d-coordinate cut. -/
theorem hard (U : Set ℝ) (hU : MeasurableSet U) :
    Commute W (X.hard.P U) ∧ ∀ v, (A).read (X.hard.P U (W v)) =ᵐ[joint μ]
      fun y => if y.2.1 ∈ U then (A).read (W v) y else 0 := by
  refine output_cut D μ S G R _ (measurable_fst hU) hμ (X.hard.P U) ?_
  intro a ha
  obtain ⟨hr, hactive, hfirst, hb, _⟩ := mem_cells.mp ha
  exact D.hard_cut a X hr hactive hfirst hb hU

/-- The ordinary momentum on the complement of the travelling band is
multiplication by the physical centre-coordinate event. -/
theorem momentum (U : Set Space3) (hU : MeasurableSet U) :
    Commute W (OccupiedCharges.cut x R U) ∧ ∀ v,
      (A).read (OccupiedCharges.cut x R U (W v)) =ᵐ[joint μ]
        fun y => if y.2.2.2 ∈ U then (A).read (W v) y else 0 := by
  refine output_cut D μ S G R _ (measurable_snd hU) hμ (OccupiedCharges.cut x R U) ?_
  intro a ha
  obtain ⟨hr, hactive, hfirst, hb, _⟩ := mem_cells.mp ha
  exact D.momentum_cut a X hr hactive hfirst hb hU

end QG.Scalar.Binding.OccupiedChartCut
