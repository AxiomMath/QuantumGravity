import QG.Scalar.Measurements.Stations.Cells.StationCellPatch
import QG.Scalar.Measurements.Stations.AngularModes.StationOddShift

/-! Install the raw and selected odd lists on the programmed physical grid. -/

noncomputable section

open Set Metric QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open QG.Canonical.Stations QG.Canonical.StationPlacement QG.Canonical.StationRows
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 950000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ C y : ℝ} {u : Param} {I : Band}
  {ρ : Type} {n : ℕ} {W : StationCellPoint → Matrix ρ (Fin n × Bool) ℝ}
  {U : Set StationCellPoint} {N : ℕ} {k : Scale N}

/-- Closed radial cells are separated in the reverse of the temporal order. -/
theorem stationCellOrder_disjoint {m : ℕ} {cell : Fin m → Cell}
    (hOrder : ∀ i j, i < j → (cell j).upper < (cell i).lower)
    (i j : Fin m) (hij : i ≠ j) : Disjoint (cell i).range (cell j).range := by
  have hd (p q : Fin m) (hpq : p < q) : Disjoint (cell p).range (cell q).range :=
    Set.disjoint_left.mpr fun _ hp hq => (hOrder p q hpq).not_ge (hp.1.trans hq.2)
  rcases lt_or_gt_of_ne hij with h | h
  · exact hd i j h
  · exact (hd j i h).symm

/-- Use the placed profiles of the same moment kernel at every mark.
The dates are the nominal ADM hits of these cells, including the unused
rows. Both shift identities use the actual right inverse of the prior. -/
theorem SeedBox.station_odd_slots (B : SeedBox e hχ b τ u)
    (hτ : 0 < τ) (hTime : 4*b < τ)
    (V : ∀ θ ∈ closedBall u B.r, Canonical.Null.Inverse Barriers.modes (B.D θ) true C)
    (hI : StationCellPatch b y B.r I) (T : StationCellChoice W U c.G b u y B.r)
    (F : StationCellBasis n) (A : Layout k)
    (M : StationOddMenu k (B.prior hτ V I hI.top).disks)
    (cell : Fin A.rows → Cell)
    (hIn : ∀ i, (cell i).range ⊆ I.range)
    (hMid : ∀ i, (cell i).lower + (cell i).upper = 2*(cell i).center)
    (hOrder : ∀ i j, i < j → (cell j).upper < (cell i).lower) :
    let P := B.prior hτ V I hI.top
    let f := fun (θ : P.box) i s => T.placed F s (stationCellCoord b θ.val (cell i))
    ∃ (hf : ∀ θ i s, ContDiff ℝ ∞ (f θ i s) ∧ tsupport (f θ i s) ⊆ P.layer.range)
      (hit t : Fin A.rows → ℝ) (ht : ∀ i, t i ∈ Ioo 0 P.time) (ho : StrictMono t),
      let S : Slots P k := M.slots (A := A) f hf t ht ho
      (∀ i, StationReservedCentre (P.D P.center) (cell i) (hit i) ∧
        S.date i = date (P.D P.center) (hit i)) ∧
      ∀ θ : P.box,
        let v := P.right θ.val θ.property
        Shift (fun i => v.f (S.rowSample θ i false)) (fun i => v.f (S.rowSample θ i true)) ∧
        Shift (fun i => v.f (S.sample θ i false)) (fun i => v.f (S.sample θ i true)) := by
  intro P f
  have pair (θ : P.box) (i : Fin A.rows) :=
    hI.pair T F θ.property (hIn i) (hMid i) (B.rim_lower (B.covers θ.property))
  have hs (θ : P.box) (i : Fin A.rows) (s : Bool) :
      tsupport (f θ i s) ⊆ (cell i).range :=
    ((pair θ i).1 s).2.1.trans Ioo_subset_Icc_self
  have hf (θ : P.box) (i : Fin A.rows) (s : Bool) :
      ContDiff ℝ ∞ (f θ i s) ∧ tsupport (f θ i s) ⊆ P.layer.range :=
    ⟨((pair θ i).1 s).1,(hs θ i s).trans (hIn i)⟩
  obtain ⟨hit,t,hh,hd,ht,ho⟩ := B.station_nominal_dates hτ hTime V I hI.top cell hIn
    (fun i j hij => (hOrder i j hij).le)
  refine ⟨hf,hit,t,ht,ho,fun i => ⟨hh i,hd i⟩,?_⟩
  intro θ
  have h := M.shift (A := A) f hf θ (fun i j hij s t =>
    (stationCellOrder_disjoint hOrder i j hij).mono (hs θ i s) (hs θ j t))
    (fun i => (pair θ i).2)
  exact ⟨h,stationSlots_selected_shift (M.slots (A := A) f hf t ht ho) θ h⟩

end QG.Scalar.Measurements.Stations
