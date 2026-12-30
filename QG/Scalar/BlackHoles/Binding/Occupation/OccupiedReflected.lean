import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedWorking
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedChartSum
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedChartMate

/-! Reflection of the finite moving-row chart and of the positive output. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Cell)
open scoped Classical

namespace QG.Scalar.Binding.OccupiedReflected

open GlobalTableSpectrum (floor)
open OccupiedWorking (reserveWorking cells mem_cells mate_mem_cells)
open OccupiedChartSum (term term_apply chart chart_ae output output_read)
open OccupiedMateAxes (Positive ordered)
open OccupiedOutput (joint reverseMomentum reverseMomentum_preserving)

set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
    {n : ℕ} {C τ : ℝ} (D : OccupiedReserve x p n C τ)

local notation "attach[" a "]" => OccupiedReserve.attachment D a
local notation "read[" a "]" => ContinuousLinearMap.adjoint (LinearIsometry.toContinuousLinearMap attach[a])
local notation "mate" => x.θ.boundary.symmetry.mate

private theorem adjoint_mate (a : Cell) (v : x.H.E) :
    read[a.mate] (mate v) = MovingCellMate.input (read[a] v) := by
  apply attach[a.mate].injective
  change projector attach[a.mate] (mate v) = attach[a.mate] (MovingCellMate.input (read[a] v))
  exact (OccupiedWorking.reflected D a v).symm.trans
    (D.mate_attachment a (read[a] v)).symm

private theorem mate_mate (a : Cell) : a.mate.mate = a := by
  cases a
  simp [Cell.mate]

variable (μ : Measure Front.Fine) [IsFiniteMeasure μ] (S : Split x.H x.H x.H)
    (G : Positive x.H μ n)
    (hpair : ∀ (u t : x.H.E), x.θ.boundary.symmetry.mate (S.pair u t) =
      S.pair (x.θ.boundary.symmetry.mate u) (x.θ.boundary.symmetry.mate t))

local notation "axes" => ordered x μ G

include hpair

private theorem term_mate (a : Cell) (ha : floor n ≤ a.scaleIndex ∧ a.band.Nonempty) (v : x.H.E) :
    ∀ᵐ q ∂joint μ, term D μ S axes a.mate (mate v) q =
      mate (term D μ S axes a v (reverseMomentum q)) := by
  have ha' : floor n ≤ a.mate.scaleIndex ∧ a.mate.band.Nonempty := ha
  rw [term_apply D μ S axes a.mate ha', term_apply D μ S axes a ha]
  filter_upwards [OccupiedChartMate.row_mate x μ G S hpair a ha b.b (read[a] v)] with q hq
  exact (congrArg (fun u : (OccupiedSynthesis.E c n a.mate).E =>
    OccupiedChart.row μ S axes a.mate ha' b.b u q) (adjoint_mate D a v)).trans hq

variable (R : ℝ) (ready : Prop)

/-- On the working mesh the opposite chart is the physical mate with momentum reversed. -/
theorem chart_mate (side : Bool) (v : x.H.E) :
    ∀ᵐ q ∂joint μ, chart D μ S axes R ready (!side) (mate v) q =
      mate (chart D μ S axes R ready side v (reverseMomentum q)) := by
  let mesh := cells (floor n) R ready side
  have hterm (a : ↥mesh) : ∀ᵐ q ∂joint μ, term D μ S axes (a : Cell).mate (mate v) q =
      mate (term D μ S axes a v (reverseMomentum q)) := by
    obtain ⟨_, _, hfirst, hb, _⟩ := mem_cells.mp a.property
    exact term_mate D μ S G hpair a ⟨hfirst,hb⟩ v
  filter_upwards [chart_ae D μ S axes R ready (!side) (mate v),
    (reverseMomentum_preserving μ).quasiMeasurePreserving.ae (chart_ae D μ S axes R ready side v),
    ae_all_iff.mpr hterm] with q hL hR ht
  let M := RowMate.mateOp x.θ.boundary.symmetry
  change chart D μ S axes R ready (!side) (mate v) q =
    M (chart D μ S axes R ready side v (reverseMomentum q))
  rw [hL, hR, map_sum]
  symm
  apply Finset.sum_bij (fun a _ => a.mate)
  · intro a ha
    exact (mate_mem_cells (side := side)).mpr ha
  · intro a _ z _ he
    simpa only [mate_mate] using congrArg Cell.mate he
  · intro z hz
    refine ⟨z.mate, ?_, mate_mate z⟩
    simpa only [Bool.not_not] using (mate_mem_cells (side := !side)).mpr hz
  · intro a ha
    exact (ht ⟨a,ha⟩).symm

/-- The reflected full output reads the opposite chart on its working projection. -/
theorem reflected_read (hμ : μ ≠ 0) (v : x.H.E) :
    (OccupiedOutput.reflected μ (output D μ S axes R ready hμ)).read
        (reserveWorking D R ready false v) =ᵐ[joint μ]
      chart D μ S axes R ready false v := by
  have hv : mate (mate v) = v := x.θ.boundary.symmetry.involutive v
  have hw : mate (reserveWorking D R ready false v) = reserveWorking D R ready true (mate v) := by
    have h := OccupiedWorking.reserveWorking_mate D R ready (mate v)
    rw [hv] at h
    exact (congrArg mate h.symm).trans (x.θ.boundary.symmetry.involutive _)
  filter_upwards [(reverseMomentum_preserving μ).quasiMeasurePreserving.ae
      (output_read D μ S axes R ready hμ (mate v)),
    chart_mate D μ S G hpair R ready true (mate v)] with q hread hchart
  change mate ((output D μ S axes R ready hμ).read
    (mate (reserveWorking D R ready false v)) (reverseMomentum q)) =
      chart D μ S axes R ready false v q
  rw [hw]
  refine (congrArg mate hread).trans ?_
  have hc : chart D μ S axes R ready false v q =
      mate (chart D μ S axes R ready true (mate v) (reverseMomentum q)) :=
    (congrArg (fun u : x.H.E => chart D μ S axes R ready false u q) hv.symm).trans hchart
  exact hc.symm

end QG.Scalar.Binding.OccupiedReflected
