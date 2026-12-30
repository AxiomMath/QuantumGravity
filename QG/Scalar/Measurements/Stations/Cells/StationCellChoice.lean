import QG.Scalar.Measurements.Stations.Cells.CellSelection
import QG.Scalar.Measurements.Stations.Cells.StationCellKernel
import QG.Scalar.Measurements.Stations.Cells.StationCellParam
import QG.Scalar.Measurements.Stations.Cells.StationCellStack

/-! One frequent radius for both affine profiles on the prescribed prior. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Normalized affine centre, shape, radius and amplitude, followed by
the relative width. -/
abbrev StationCellPoint := (ℝ × ℝ × ℝ × ℝ) × ℝ

/-- Physical parameters, normalized affine centre and relative width. -/
abbrev StationCellPlace := (ℝ × ℝ) × ℝ × ℝ

/-- The analytic extension is used at shape and amplitude zero. The
radius remains positive. -/
def stationCellDomain (Y : Set ℝ) (A B E R : ℝ) : Set StationCellPoint :=
  (Y ×ˢ Ico 0 A ×ˢ Ioo 0 B ×ˢ Ico 0 E) ×ˢ Ioo (-R) R

def stationCellRegion (u : ℝ × ℝ) (y r : ℝ) : Set StationCellPlace :=
  Metric.closedBall u r ×ˢ Icc (y-r) (y+r) ×ˢ Icc (-r) r

variable {ρ : Type} {n : ℕ}

/-- The two kernel vectors use the same smooth coefficients on the
entire closed box and all the cell centres, including width zero. -/
structure StationCellChoice (M : StationCellPoint → Matrix ρ (Fin n × Bool) ℝ)
    (U : Set StationCellPoint) (G b : ℝ) (u : ℝ × ℝ) (y r : ℝ) where
  coeff : StationCellPlace → Fin n × Bool → ℝ
  inside : MapsTo (stationCellParam G b) (stationCellRegion u y r) U
  smooth : ∃ O : Set StationCellPlace, IsOpen O ∧ stationCellRegion u y r ⊆ O ∧
    ∀ i, ContDiffOn ℝ ∞ (fun z => coeff z i) O
  unit : ∀ p ∈ stationCellRegion u y r, ∑ i, (coeff p i)^2 = 1
  kernel : ∀ p ∈ stationCellRegion u y r,
    (M (stationCellParam G b p)).mulVec (coeff p) = 0 ∧
    (M (stationCellParam G b p)).mulVec (stationCellQuarter (coeff p)) = 0

/-- Stack before taking the maximal minor. The shape, radius and
amplitude filters are applied once, followed by an arbitrarily small
box around exactly the prescribed centre. -/
theorem stationCellChoice [Fintype ρ] {G A B E R : ℝ} {Y : Set ℝ}
    (hG : 0 < G) (hY : IsOpen Y) (hY' : Y.Nonempty)
    (hA : 0 < A) (hB : 0 < B) (hE : 0 < E) (hR : 0 < R)
    (M : StationCellPoint → Matrix ρ (Fin n × Bool) ℝ) (hDim : Fintype.card ρ < n)
    (hM : ∀ i j, AnalyticOnNhd ℝ (fun p => M p i j) (stationCellDomain Y A B E R)) :
    ∃ y ∈ Y, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ᶠ b in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ᶠ r in 𝓝[>] (0 : ℝ), Nonempty (StationCellChoice M (stationCellDomain Y A B E R)
        G b (Real.pi*G*η^2,a) y r) := by
  let U := Y ×ˢ Ioo 0 A ×ˢ Ioo 0 B ×ˢ Ioo 0 E
  let U' := Y ×ˢ Ico 0 A ×ˢ Ioo 0 B ×ˢ Ico 0 E
  have ho : IsOpen U := hY.prod (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo))
  have hn : U.Nonempty := hY'.prod ((nonempty_Ioo.mpr hA).prod
    ((nonempty_Ioo.mpr hB).prod (nonempty_Ioo.mpr hE)))
  have hs : U ⊆ U' := fun _ hp => ⟨hp.1,Ioo_subset_Ico_self hp.2.1,hp.2.2.1,
    Ioo_subset_Ico_self hp.2.2.2⟩
  have hc : Fintype.card (ρ × Bool) < Fintype.card (Fin n × Bool) := by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
  obtain ⟨g,hg,⟨⟨y,a₀,b₀,η₀⟩,⟨hy,ha₀,hb₀,hη₀⟩,h₀⟩,hChoose⟩ :=
    stationCellKernel ho hn hs hR (fun p => stationCellStack (M p)) hc (stationCellStack_analytic M hM)
  have ha (b : ℝ) (hb : b ∈ Ioo 0 B) (η : ℝ) (hη : η ∈ Ioo 0 E) :
      AnalyticOnNhd ℝ (fun a => g (y,a,b,η)) (Ico 0 A) := by
    intro a ha
    exact (hg (y,a,b,η) ⟨hy,ha,hb,Ioo_subset_Ico_self hη⟩).fun_comp
      (f := fun x : ℝ => (y,x,b,η)) (analyticAt_const.prod (analyticAt_id.prod analyticAt_const))
  have hb (a : ℝ) (ha : a ∈ Ioo 0 A) (η : ℝ) (hη : η ∈ Ioo 0 E) :
      AnalyticOnNhd ℝ (fun b => g (y,a,b,η)) (Ioo 0 B) := by
    intro b hb
    exact (hg (y,a,b,η) (hs ⟨hy,ha,hb,hη⟩)).fun_comp (f := fun x : ℝ => (y,a,x,η))
      (analyticAt_const.prod (analyticAt_const.prod (analyticAt_id.prod analyticAt_const)))
  have he (a : ℝ) (ha : a ∈ Ioo 0 A) (b : ℝ) (hb : b ∈ Ioo 0 B) :
      AnalyticOnNhd ℝ (fun η => g (y,a,b,η)) (Ico 0 E) := by
    intro η hη
    exact (hg (y,a,b,η) ⟨hy,Ioo_subset_Ico_self ha,hb,hη⟩).fun_comp (f := fun x : ℝ => (y,a,b,x))
      (analyticAt_const.prod (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)))
  have hRadius := cellRadius (g := fun a b η => g (y,a,b,η)) ha hb he
    ⟨a₀,ha₀,b₀,hb₀,η₀,hη₀,h₀⟩
  refine ⟨y,hy,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hA,hRadius] with a ha hr
  refine (hr.and_eventually (Ioo_mem_nhdsGT hB)).mono ?_
  rintro b ⟨hb,hb'⟩
  filter_upwards [Ioo_mem_nhdsGT hE,hb] with η hη hne
  obtain ⟨V,hV,hv,hVU,w,hw,hKer⟩ := hChoose (y,a,b,η) ⟨hy,ha,hb',hη⟩ hne
  obtain ⟨d,hd,hBox⟩ := stationCellParam_box hG hη.1 hV hv
  filter_upwards [Ioo_mem_nhdsGT hd] with r hrd
  have hPlace (p) (hp : p ∈ stationCellRegion (Real.pi*G*η^2,a) y r) :
      stationCellParam G b p ∈ V ∧ ContDiffAt ℝ ∞ (stationCellParam G b) p :=
    hBox p.1 (Metric.closedBall_subset_closedBall hrd.2.le hp.1)
      p.2.1 (Icc_subset_Icc (sub_le_sub_left hrd.2.le _) (add_le_add_right hrd.2.le _) hp.2.1)
      p.2.2 (Icc_subset_Icc (neg_le_neg hrd.2.le) hrd.2.le hp.2.2)
  refine ⟨⟨fun p => w (stationCellParam G b p),?_,?_,?_,?_⟩⟩
  · intro p hp
    have h := hVU (hPlace p hp).1
    exact ⟨hs h.1,h.2⟩
  · refine ⟨Metric.ball (Real.pi*G*η^2,a) d ×ˢ Ioo (y-d) (y+d) ×ˢ Ioo (-d) d,
      Metric.isOpen_ball.prod (isOpen_Ioo.prod isOpen_Ioo),?_,?_⟩
    · intro p hp
      exact ⟨Metric.closedBall_subset_ball hrd.2 hp.1,
        ⟨(sub_lt_sub_left hrd.2 y).trans_le hp.2.1.1,
          hp.2.1.2.trans_lt (by linarith [hrd.2])⟩,
        (neg_lt_neg hrd.2).trans_le hp.2.2.1,hp.2.2.2.trans_lt hrd.2⟩
    intro i p hp
    have h := hBox p.1 (Metric.ball_subset_closedBall hp.1)
      p.2.1 (Ioo_subset_Icc_self hp.2.1) p.2.2 (Ioo_subset_Icc_self hp.2.2)
    exact (((hw i).contDiffAt (hV.mem_nhds h.1)).comp p h.2).contDiffWithinAt
  · exact fun p hp => (hKer _ (hPlace p hp).1).2
  · exact fun p hp => stationCellStack_ker _ _ (hKer _ (hPlace p hp).1).1

end QG.Scalar.Measurements.Stations
