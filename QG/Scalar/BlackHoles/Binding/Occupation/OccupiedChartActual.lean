import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedChartSum
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedInstalledRead
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedReleaseAxes

/-! The actual two-parity reconstruction on the physical working output. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Cell ReleaseCoordinates)
open QG.Canonical.ReleasedColumn (JointIndex Placement)
open scoped Classical

namespace QG.Scalar.Binding.OccupiedChartActual

open OccupiedWorking (reserveWorking cells mem_cells)
open OccupiedChartSum (term term_apply chart chart_ae)
open OccupiedAnalysis (Ordered)
open OccupiedReleaseAxes (reserveCoordinates)
open OccupiedInstalledRead.Reserve (adjoint_working fibre_zero)
open OccupiedOutput (joint)
open GlobalTableSpectrum (floor)
open MovingDigitSupply (digits_pos)

set_option maxHeartbeats 1500000

private theorem select {H : Hilbert} (s : Finset Cell) (q : Front.Fine) (η : ℝ)
    (side : Bool) (f : Cell → H.E)
    (h : ∀ a ∈ s, f a ≠ 0 → q.1.1 = a.dyad ∧ η ∈ a.band ∧ a.positive = side) :
    ∑ a ∈ s, f a = ∑ t : Bool, if Cell.fromRead q η side t ∈ s then
      f (Cell.fromRead q η side t) else 0 := by
  calc
    _ = ∑ a ∈ s, ∑ t : Bool, if Cell.fromRead q η side t = a then f a else 0 := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.sum_eq_single_of_mem a.parity (Finset.mem_univ _)]
      · by_cases hz : f a = 0
        · simp only [hz, ite_self]
        obtain ⟨hd, hb, hs⟩ := h a ha hz
        have hi := (MovingMesh.mem_band_iff.mp hb).2
        rw [ite_eq_left (show Cell.fromRead q η side a.parity = a by
          rw [Cell.fromRead, hd, hi, ← hs])]
      · intro i _ hi
        exact ite_eq_right fun he => hi (congrArg Cell.parity he)
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq]

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {B : Canonical.BH.System w f J F}
    (I : Canonical.BH.Inputs B)
    (common : ∀ R, (I.released.placement R).labelMeasure =
      (I.released.placement (r 0)).labelMeasure)
    {n : ℕ} (G : Ordered x.H (I.released.placement (r 0)).labelMeasure n)
    {b : Radius} {p : Body.Calibration b} {C τ : ℝ}
    (D : OccupiedReserve x p n C τ) (K : FixedCompression.Completion D.fixed f)
    (hC : 0 < C) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 2048))
    (R : ℝ) (ready : Prop) (side : Bool)

local notation "P" => (I.released.placement R)
local notation "labels" => Placement.labelMeasure P
local notation "base" => (volume : Measure (ℝ × Space3))
local notation "fibre" => (Measure.prod labels (volume : Measure ℝ))
local notation "mesh" => cells (floor n) R ready side
local notation "A₀" => OccupiedReserve.product D K hC hτ
local notation "W" => reserveWorking D R ready side
local notation "Z" => reserveCoordinates I common G D K hC hτ R

/-- Read the one set of axes on the canonical measure at a release radius. -/
def atRadius : Ordered x.H labels n :=
  fun a hp hf hb => (common R).symm ▸ G a hp hf hb

variable [IsFiniteMeasure (I.released.placement R).labelMeasure]

local notation "Y" => atRadius I common G R
local notation "piece[" a "]" => term D labels (Placement.residual P) Y a
local notation "Ysum" => chart D labels (Placement.residual P) Y R ready side

private theorem cell (a : Cell) (v : x.H.E) :
    ∀ᵐ z ∂base, ∀ᵐ e ∂fibre,
      (if a ∈ mesh then piece[a] v (e.1,z.1,e.2,z.2) else 0) =
        a.phase b.b z.1 • (Z).fibre a (((A₀).row a).product.fibre
          (((A₀).row a).attach.toContinuousLinearMap.adjoint (W v)) z.1 z.2) e := by
  rw [adjoint_working D K hC hτ R ready side a v]
  by_cases ha : a ∈ mesh
  · obtain ⟨_, hR, hf, hb, _⟩ := mem_cells.mp ha
    let u := (D.attachment a).toContinuousLinearMap.adjoint v
    simp only [ite_eq_left ha, term_apply D labels (P).residual Y a ⟨hf,hb⟩]
    filter_upwards [OccupiedChart.row_ae labels (P).residual Y a ⟨hf,hb⟩ b.b u,
      MovingSectionSupport.product_fibre_ae x (digits_pos _) u,
      OccupiedReleaseAxes.fibre_ae I common G D K hC hτ R a hR ⟨hf,hb⟩ u] with z hz hu he
    rw [he, hu]
    exact hz
  · filter_upwards with z
    simp only [ite_eq_right ha]
    have hv := (congrArg ((Z).fibre a) (fibre_zero D K hC hτ a z.1 z.2)).trans
      (map_zero ((Z).fibre a))
    filter_upwards [Lp.coeFn_zero x.H.E 2 fibre] with e h0
    exact (smul_zero _).symm.trans (congrArg (a.phase b.b z.1 • ·)
      ((congrArg (fun r : Lp x.H.E 2 fibre => r e) hv).trans h0).symm)

theorem actual (v : x.H.E) :
    ∀ᵐ z ∂base, ∀ᵐ e ∂fibre, Ysum v (e.1,z.1,e.2,z.2) =
      ∑ t : Bool, let a := Cell.fromRead e.1 e.2 side t
        a.phase b.b z.1 • (Z).fibre a (((A₀).row a).product.fibre
          (((A₀).row a).attach.toContinuousLinearMap.adjoint (W v)) z.1 z.2) e := by
  let _ : Countable Cell := Function.Injective.countable
    (f := fun a : Cell => (a.dyad, a.positive, a.parity, a.index)) (by
      rintro ⟨j,s,t,i⟩ ⟨k,r,u,l⟩ h
      simpa using h)
  have hs (a : ↥mesh) : ∀ᵐ y ∂joint labels, piece[a] v y ≠ 0 →
      y.1.1.1 = a.val.dyad ∧ y.2.2.1 ∈ a.val.band ∧ a.val.positive = side := by
    obtain ⟨_, _, hf, hb, hside⟩ := mem_cells.mp a.property
    rw [term_apply D labels (P).residual Y a ⟨hf,hb⟩]
    filter_upwards [OccupiedChart.row_supported labels (P).residual Y a ⟨hf,hb⟩ b.b
      ((D.attachment a).toContinuousLinearMap.adjoint v)] with y hy hn
    exact ⟨(hy hn).2.1, (hy hn).2.2, hside⟩
  have hj := Measure.ae_ae_of_ae_prod ((OccupiedReindex.reorder_measurePreserving labels).quasiMeasurePreserving.ae
     ((chart_ae D labels (P).residual Y R ready side v).and
      (ae_all_iff.mpr hs)))
  filter_upwards [hj, ae_all_iff.mpr fun a => cell I common G D K hC hτ R ready side a v]
    with z hz hc
  filter_upwards [hz, ae_all_iff.mpr hc] with e he hall
  refine he.1.trans ?_
  rw [select (H := x.H) mesh e.1 e.2 side _ (fun a ha => he.2 ⟨a,ha⟩)]
  exact Finset.sum_congr rfl fun t _ => hall (Cell.fromRead e.1 e.2 side t)

/-- Both assigned signs on the common placement. The two reads are
compared as joint L² classes before iterating the coordinate identity. -/
def releaseCoordinates
    (hw : (P).working = reserveWorking D R ready true)
    (hradius : (P).shear = b.b)
    (hread : ∀ side : Bool, ∀ v : x.H.E,
      (if side then (P).output else (P).reflected).read (reserveWorking D R ready side v)
        =ᵐ[joint labels] chart D labels (P).residual Y R ready side v) :
    ReleaseCoordinates (A₀) P := by
  refine (Z).toReleaseCoordinates ?_ ?_ hradius
  · intro v s
    let mate := x.θ.boundary.symmetry.mate
    have hw' : (if s then (P).working v else mate ((P).working (mate v))) =
        reserveWorking D R ready s v := by
      rw [hw]
      cases s
      · exact (OccupiedWorking.reserveWorking_mate D R ready (mate v)).trans
          (congrArg (reserveWorking D R ready false) (x.θ.boundary.symmetry.involutive v))
      · rfl
    have he := Measure.ae_ae_of_ae_prod
      ((OccupiedReindex.reorder_measurePreserving labels).quasiMeasurePreserving.ae (hread s v))
    filter_upwards [he, actual I common G D K hC hτ R ready s v] with z hz ha
    filter_upwards [hz, ha] with e h h'
    dsimp only
    rw [hw']
    exact h.trans h'
  · rw [hw]
    exact OccupiedWorking.moving_working D R ready true

end QG.Scalar.Binding.OccupiedChartActual
