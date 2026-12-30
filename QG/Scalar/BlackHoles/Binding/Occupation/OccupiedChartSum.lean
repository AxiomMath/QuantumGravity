import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedWorking
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedChart
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedOutput

/-! The actual working coefficients on the finite moving mesh, before
selection of the occupied factor and the common installation. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Cell)
open QG.Canonical.ReleasedColumn (JointIndex Coefficients)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.OccupiedChartSum

open GlobalTableSpectrum (floor)
open OccupiedWorking (reserveWorking cells mem_cells working_norm_sq working_project)
open OccupiedChart (row)
open OccupiedOutput (joint)

set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
    {n : ℕ} {C τ : ℝ} (D : OccupiedReserve x p n C τ)
    (μ : Measure Front.Fine) [IsFiniteMeasure μ] (S : Split x.H x.H x.H)
    (G : OccupiedAnalysis.Ordered x.H μ n) (R : ℝ) (ready : Prop) (side : Bool)

local notation "J[" a "]" => OccupiedReserve.attachment D a
local notation "read[" a "]" => ContinuousLinearMap.adjoint (LinearIsometry.toContinuousLinearMap J[a])
local notation "mesh" => cells (floor n) R ready side

/-- The coefficient of an attached row, including the signed hard phase. -/
def term (a : Cell) : x.H.E →L[ℂ] Lp x.H.E 2 (joint μ) :=
  if ha : floor n ≤ a.scaleIndex ∧ a.band.Nonempty then
    (row μ S G a ha b.b).toContinuousLinearMap.comp read[a]
  else 0

theorem term_apply (a : Cell) (ha : floor n ≤ a.scaleIndex ∧ a.band.Nonempty) (v : x.H.E) :
    term D μ S G a v = row μ S G a ha b.b (read[a] v) := by
  rw [term, dite_eq_left ha]
  rfl

/-- All active rows of a single clock sign on the original release space. -/
def chart : x.H.E →L[ℂ] Lp x.H.E 2 (joint μ) := ∑ a ∈ mesh, term D μ S G a

theorem chart_apply (v : x.H.E) :
    chart D μ S G R ready side v = ∑ a ∈ mesh, term D μ S G a v := by
  rw [chart, sum_apply]

theorem chart_ae (v : x.H.E) :
    ∀ᵐ z ∂joint μ, chart D μ S G R ready side v z = ∑ a ∈ mesh, term D μ S G a v z := by
  rw [chart_apply]
  filter_upwards [Lp.coeFn_finsetSum mesh (fun a => term D μ S G a v)] with z hz
  rw [hz, Finset.sum_apply]

theorem chart_norm (v : x.H.E) :
    ‖chart D μ S G R ready side v‖ = ‖reserveWorking D R ready side v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [working_norm_sq, chart_apply, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
    sum_inner, RCLike.re_to_complex, Complex.re_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨_, _, hfirst, hb, hs⟩ := mem_cells.mp ha
  rw [inner_sum, Finset.sum_eq_single_of_mem a ha]
  · rw [← RCLike.re_to_complex, ← InnerProductSpace.norm_sq_eq_re_inner, term_apply _ _ _ _ _ ⟨hfirst,hb⟩,
      LinearIsometry.norm_map]
  · intro z hz hne
    obtain ⟨_, _, hfirst', hb', hs'⟩ := mem_cells.mp hz
    rw [term_apply _ _ _ _ _ ⟨hfirst,hb⟩, term_apply _ _ _ _ _ ⟨hfirst',hb'⟩]
    exact OccupiedChart.orthogonal μ S G a _ b.b z _ (hs.trans hs'.symm) hne.symm _ _

theorem chart_support (v : x.H.E) :
    ∀ᵐ z ∂joint μ, chart D μ S G R ready side v z ≠ 0 → 0 < z.2.1 := by
  have hrow (a : ↥mesh) : ∀ᵐ z ∂joint μ, term D μ S G a v z ≠ 0 → 0 < z.2.1 := by
    obtain ⟨_, _, hfirst, hb, _⟩ := mem_cells.mp a.property
    rw [term_apply _ _ _ _ _ ⟨hfirst,hb⟩]
    filter_upwards [OccupiedChart.row_supported μ S G a ⟨hfirst,hb⟩ b.b (read[a] v)] with z hz h
    exact (hz h).1
  filter_upwards [chart_ae D μ S G R ready side v, ae_all_iff.mpr hrow] with z hz hall h
  by_contra hbad
  exact h (hz.trans (Finset.sum_eq_zero fun a ha => not_not.mp (mt (hall ⟨a,ha⟩) hbad)))

/-- Full output with the complement of the working mesh at negative d. -/
def output (hμ : μ ≠ 0) : Coefficients (x := x) x.H JointIndex (joint μ) :=
  OccupiedOutput.output μ hμ (reserveWorking D R ready true) (working_project D R ready true)
    (chart D μ S G R ready true) (chart_norm D μ S G R ready true)
    (chart_support D μ S G R ready true)

theorem output_read (hμ : μ ≠ 0) (v : x.H.E) :
    (output D μ S G R ready hμ).read (reserveWorking D R ready true v) =ᵐ[joint μ]
      chart D μ S G R ready true v :=
  OccupiedOutput.output_read_project μ hμ (reserveWorking D R ready true) (working_project D R ready true)
    (chart D μ S G R ready true) (chart_norm D μ S G R ready true)
    (chart_support D μ S G R ready true) v

end QG.Scalar.Binding.OccupiedChartSum
