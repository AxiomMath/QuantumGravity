import QG.Scalar.Measurements.Stations.Cells.StationAffineGrid
import QG.Scalar.Measurements.Stations.Cells.StationCellProfiles

/-! Place the smooth row family inside the fixed affine band used for reservation. -/

noncomputable section

open Set QG.ScalarModel.Null QG.Canonical.StationPlacement
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {b y r : ℝ} {u : ℝ × ℝ} {I : Band}

/-- One band at the selected centre, with room for the full widths in
the parameter box of the kernel selection. -/
structure StationCellPatch (b y r : ℝ) (I : Band) : Prop where
  positive : 0 < b
  centre : I.center = b*y
  narrow : 2 * I.width ≤ b*r
  top : I.B ≤ 7*b/8

theorem stationCellPatch (hb : 0 < b) (hy : y ∈ Ioo (0:ℝ) (7/8)) (hr : 0 < r) :
    ∃ I : Band, StationCellPatch b y r I := by
  have hY := mul_pos hb hy.1
  have hg : 0 < 7*b/8 - b*y := by linarith only [mul_lt_mul_of_pos_left hy.2 hb]
  obtain ⟨d,hd,h⟩ := exists_between (lt_min (lt_min hY hg) (half_pos (mul_pos hb hr)))
  obtain ⟨⟨hy',hg'⟩,hr'⟩ := (show (d < b*y ∧ d < 7*b/8 - b*y) ∧ d < b*r/2 by
    simpa only [lt_min_iff] using h)
  refine ⟨⟨b*y,d,hd,hy'⟩,hb,rfl,?_,?_⟩
  · change 2*d ≤ b*r
    linarith only [hr']
  · change b*y + d ≤ 7*b/8
    linarith only [hg']

/-- The affine tile is independent of the programmed member. -/
def stationCellCoord (b : ℝ) (θ : ℝ × ℝ) (J : Cell) : StationCellPlace :=
  (θ, J.center / b, (J.upper-J.lower) / b)

theorem StationCellPatch.coord (hI : StationCellPatch b y r I)
    {θ : ℝ × ℝ} (hθ : θ ∈ Metric.closedBall u r) {J : Cell} (hJ : J.range ⊆ I.range) :
    stationCellCoord b θ J ∈ stationCellRegion u y r := by
  have hl : b*y - I.width < J.lower := by
    rw [← hI.centre]
    exact (hJ (left_mem_Icc.mpr (J.ordered.1.trans J.ordered.2).le)).1
  have hr : J.upper < b*y + I.width := by
    rw [← hI.centre]
    exact (hJ (right_mem_Icc.mpr (J.ordered.1.trans J.ordered.2).le)).2
  have hn := hI.narrow
  have hw := I.inside.1
  have h := J.ordered
  refine ⟨hθ,⟨(le_div_iff₀ hI.positive).2 ?_,(div_le_iff₀ hI.positive).2 ?_⟩,
    (le_div_iff₀ hI.positive).2 ?_,(div_le_iff₀ hI.positive).2 ?_⟩ <;>
    linarith only [hl,hr,hn,hw,h.1,h.2]

/-- Both selected profiles are strictly supported in the physical row
and have the signed face pairing on every programmed interval. -/
theorem StationCellPatch.pair {ρ : Type} {n : ℕ} {G : ℝ}
    {M : StationCellPoint → Matrix ρ (Fin n × Bool) ℝ} {U : Set StationCellPoint}
    (hI : StationCellPatch b y r I) (T : StationCellChoice M U G b u y r)
    (F : StationCellBasis n) {θ : ℝ × ℝ} (hθ : θ ∈ Metric.closedBall u r)
    {J : Cell} (hJ : J.range ⊆ I.range) (hMid : J.lower + J.upper = 2*J.center)
    {B : ℝ} (hB : 7*b/8 < B) :
    let p := stationCellCoord b θ J
    let f := T.placed F false p
    let g := T.placed F true p
    (∀ s, ContDiff ℝ ∞ (T.placed F s p) ∧
      tsupport (T.placed F s p) ⊆ Ioo J.lower J.upper ∧
      (M (stationCellParam G b p)).mulVec (T.weight s p) = 0) ∧
    -(∫ t in (0 : ℝ)..B, f t * deriv g t - deriv f t * g t) = 1 := by
  intro p f g
  have hp := hI.coord hθ hJ
  have hc : b*p.2.1 = J.center := mul_div_cancel₀ _ hI.positive.ne'
  have hw : b*p.2.2 = J.upper-J.lower := mul_div_cancel₀ _ hI.positive.ne'
  have hd := J.ordered.1.trans J.ordered.2
  have hl : 0 < J.lower := (sub_pos.mpr I.inside.2).trans
    (hJ (left_mem_Icc.mpr hd.le)).1
  have hu : J.upper < B := (hJ (right_mem_Icc.mpr hd.le)).2.trans_le (hI.top.trans hB.le)
  have hsub : Ioo (b*p.2.1 - b*p.2.2/3) (b*p.2.1 + b*p.2.2/3) ⊆ Ioo J.lower J.upper :=
    Ioo_subset_Ioo (by linarith only [hc,hw,hMid,hd]) (by linarith only [hc,hw,hMid,hd])
  obtain ⟨hSupport,hSkew⟩ := T.placed_pair F (B := B) hp (by rw [hw]; exact sub_pos.mpr hd)
    (by linarith only [hc,hw,hMid,hd,hl]) (by linarith only [hc,hw,hMid,hd,hu])
  exact ⟨fun s => ⟨(hSupport s).1,(hSupport s).2.trans hsub,T.constraints s hp⟩,hSkew⟩

end QG.Scalar.Measurements.Stations
