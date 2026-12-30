import QG.Scalar.Measurements.Stations.StationHessianGroups
import QG.Scalar.Measurements.Stations.Cells.StationSourceTransport

/-! Regularity on the selected and corrected lists. Every linear
combination is taken on a single date, before returning the group. -/

noncomputable section
open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares QG.Boson Canonical.Stations Canonical.StationFlags
open Canonical.StationSources QG.Scalar.Geometry
open ScalarModel.Stations (Record)
open private smoothEnergy_congr from QG.Scalar.Geometry.Spacetime.Restart
open private stationEnergy_congr from QG.Scalar.Measurements.Stations.Cells.StationSourceTransport
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 3072

variable {c : Constants} {x : Realized c} {F : EinsteinFlow c}
  {e : Canonical.Background x} {S : History → Tangent} {w : Field x}
  {χ : Test} {b L σ C : ℝ} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {k : Scale N} {A : Slots P k} {T : PilotPlan w P N L C}
  {ι : Type} [Fintype ι]

private theorem stationColumn_sum (a : ι → ℝ) (u : ι → Amp)
    (hs : ∀ i, SmoothEnergy (toEnergy c (dilate L⁻¹ (u i)))) :
    SmoothEnergy (toEnergy c (dilate L⁻¹ (∑ i, a i • u i))) := by
  have he : toEnergy c (dilate L⁻¹ (∑ i, a i • u i)) =
      ∑ i, a i • toEnergy c (dilate L⁻¹ (u i)) := by
    funext p j
    simp only [dilate, toEnergy, weightedAmp, Finset.sum_apply, Pi.smul_apply,
      Complex.real_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he]
  exact fun m => (coordinates_sum Finset.univ (fun i => x_smul (a i) (hs i m))).1

theorem stationCorrected_regular (hL : 0 < L) {ε : ℝ}
    {ideal raw installed : AxisIndex ι → Amp} (h : corrected b L ε ideal raw installed)
    (hs : ∀ i, SmoothEnergy (toEnergy c (dilate L⁻¹ (raw i)))) (j : AxisIndex ι) :
    SmoothEnergy (toEnergy c (dilate L⁻¹ (installed j))) := by
  obtain ⟨B,_,_,hB⟩ := h.2.2
  have he := stationEnergy_congr c (dilate_congr_amp (inv_pos.mpr hL) (hB j))
  exact (smoothEnergy_congr he).mpr (stationColumn_sum (fun i => B i j) raw hs)

/-- Mixing and skew correction preserve the regularity of the
writer's compact axes at the stationary mark. -/
theorem stationWriterColumns_regular (hF : QG.Scalar.Integration.PilotBounds F e S) (θ : P.box)
    (hU : Nonempty (StationEquatorFamily (P.D θ.val))) (hL : 0 < L)
    (ht : 2*σ ∈ Icc 0 P.time) (X : OscFrame w k.Ports)
    (sources : A.layout.Ports → Bool →
      Canonical.StationPlacement.CompactAxis (P.D θ.val) S L (2*σ) σ)
    {ε : ℝ} {ideal : AxisIndex k.Ports → Amp}
    (h : corrected b L ε ideal
      (fun i => A.layout.selected (fun j => (sources j i.2).axis) i.1) (axis X)) :
    ∀ j, SmoothEnergy (stationColumnEnergy L X j) := by
  refine stationCorrected_regular hL h (fun i => ?_)
  exact stationColumn_sum _ _ (fun _ => stationCompactAxis_regular hF θ hU hL ht _)

/-- The corrected row of the receiver uses only compact axes on
its fitted geometry and at its one reserved date. -/
theorem stationReaderColumns_regular (hF : QG.Scalar.Integration.PilotBounds F e S) (hL : 0 < L)
    (r : Record) (hU : Nonempty (StationEquatorFamily (P.D (T.estimate r).val)))
    (date : Record → Canonical.StationRows.Group k A.layout.rows → ℝ)
    (i : Canonical.StationRows.Group k A.layout.rows) (ht : date r i ∈ Icc 0 P.time)
    (X : OscFrame w A.layout.Ports) (sources : RowSources A S T date σ)
    {ε : ℝ} {ideal : AxisIndex ↥(A.layout.group i) → Amp}
    (h : corrected b L ε ideal (fun j => (sources r i j.1 j.2).axis)
      (fun j => if j.2 then X.p j.1 else X.q j.1)) :
    ∀ j : AxisIndex ↥(A.layout.group i), SmoothEnergy (stationColumnEnergy L X (j.1.val,j.2)) :=
  stationCorrected_regular hL h (fun j =>
    stationCompactAxis_regular hF (T.estimate r) hU hL ht (sources r i j.1 j.2))

end QG.Scalar.Measurements.Stations
