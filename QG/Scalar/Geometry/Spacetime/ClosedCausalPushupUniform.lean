import QG.Scalar.Geometry.Spacetime.CausalClockReach
import QG.Scalar.Geometry.Spacetime.BoundaryVerticalAccess
import QG.Scalar.Geometry.Spacetime.ClosedCausalPredecessors

/-! Strict endpoint stability for a closed causal relation. All approximating
finite chains share one clock displacement on their compact prism. -/

noncomputable section
open Filter Set Metric
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment QG.Scalar.Fields

/-- The graph of the finite future causal chains in the original strip. -/
def futureReachGraph (A : Wait) : Set (Four × Four) :=
  {z | Reaches A.metric A.times z.1 z.2}

private theorem closed_futureReachGraph_order {A : Wait} {C : ℝ}
    (hSpeed : CausalSpeedBound A C) {r p : Four} (hp : (r,p) ∈ closure (futureReachGraph A)) :
    r.1 ≤ p.1 := by
  have hSub : futureReachGraph A ⊆ {z : Four × Four | z.1.1 ≤ z.2.1} := by
    intro z hz
    exact (reaches_of_speed_bound hSpeed (show Reaches A.metric A.times z.1 z.2 from hz)).1
  exact closure_minimal hSub (isClosed_le continuous_fst.fst continuous_snd.fst) hp

private theorem exists_prism_dates {I : Set ℝ} (hI : IsOpen I) (hOrd : OrdConnected I)
    {r p : ℝ} (hr : r ∈ I) (hp : p ∈ I) :
    ∃ a b ρ : ℝ, a < r ∧ p < b ∧ 0 < ρ ∧ Icc (a-ρ) (b+ρ) ⊆ I := by
  obtain ⟨R,hR,hRB⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds hr)
  obtain ⟨P,hP,hPB⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds hp)
  let ρ := min R P / 4
  have hρ : 0 < ρ := div_pos (lt_min hR hP) (by norm_num)
  have hρR : 2*ρ < R := by
    dsimp only [ρ]
    linarith only [min_le_left R P,hR]
  have hρP : 2*ρ < P := by
    dsimp only [ρ]
    linarith only [min_le_right R P,hP]
  have ha : (r-ρ)-ρ ∈ I := hRB (by
    rw [mem_ball,Real.dist_eq,show (r-ρ)-ρ-r = -(2*ρ) by ring,abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ 2*ρ)]
    exact hρR)
  have hb : p+ρ+ρ ∈ I := hPB (by
    rw [mem_ball,Real.dist_eq,show p+ρ+ρ-p = 2*ρ by ring,abs_of_nonneg (by positivity : 0 ≤ 2*ρ)]
    exact hρP)
  exact ⟨r-ρ,p+ρ,ρ,sub_lt_self _ hρ,lt_add_of_pos_right _ hρ,hρ,hOrd.out ha hb⟩

/-- A closed future pair becomes stable under ordinary finite causal
reachability after delaying the terminal point or advancing the initial
point at fixed spatial coordinates. Both endpoints then admit open
perturbations. -/
theorem eventually_reaches_of_closed_future_clock {c : Constants} {A : Wait}
    (hS : SolvedWait c A) (hI : OrdConnected A.times) {C κ : ℝ}
    (hC₀ : 0 ≤ C) (hC : C ≤ 9) (hκ : 0 < κ) (hSpeed : CausalSpeedBound A C)
    (hVert : ∀ p : Four, p.1 ∈ A.times → metricPair (A.metric p) (1,0) (1,0) < 0)
    (hMixed : VerticalConeMargin A C κ)
    {r p : Four} (hr : r.1 ∈ A.times) (hp : p.1 ∈ A.times)
    (hClosed : (r,p) ∈ closure (futureReachGraph A))
    {s t : ℝ} (hs : s ∈ A.times) (ht : t ∈ A.times)
    (hPush : (s = r.1 ∧ p.1 < t) ∨ (s < r.1 ∧ t = p.1)) :
    ∀ᶠ z : Four × Four in 𝓝 ((s,r.2),(t,p.2)), Reaches A.metric A.times z.1 z.2 := by
  have hrp := closed_futureReachGraph_order hSpeed hClosed
  obtain ⟨a,b,ρ,har,hpb,hρ,hT⟩ := exists_prism_dates hS.times_open hI hr hp
  have hrab : r.1 ∈ Ioo a b := ⟨har,hrp.trans_lt hpb⟩
  have hpab : p.1 ∈ Ioo a b := ⟨har.trans_le hrp,hpb⟩
  let K : Set Four := Icc (a-ρ) (b+ρ) ×ˢ closedBall r.2 (1+C*(b-a))
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hConv : Convex ℝ K := (convex_Icc _ _).prod (convex_closedBall _ _)
  obtain ⟨L,hL,hMod⟩ := hS.exists_entry_modulus hK hConv (fun _ hz => ⟨hT hz.1,mem_univ _⟩)
  have hChoose : ∃ δ ν : ℝ → ℝ, ContDiff ℝ 1 δ ∧ (∀ u, HasDerivAt δ (ν u) u) ∧
      s < r.1+δ r.1 ∧ p.1+δ p.1 < t ∧
      ∀ u ∈ Icc a b, |δ u| ≤ ρ ∧ 0 ≤ ν u ∧ (1296*L) * |δ u| ≤ κ * ν u := by
    have hL' : 0 ≤ 1296*L := by positivity
    rcases hPush with ⟨rfl,hLess⟩ | ⟨hLess,rfl⟩
    · let ε := min ρ ((t-p.1)/2)
      have hε : 0 < ε := lt_min hρ (half_pos (sub_pos.mpr hLess))
      obtain ⟨δ,ν,hδ,hDer,hSign,hPrice⟩ :=
        exists_signed_clock_displacement (a := a) (b := b) hε hL' hκ true
      have hδp := (hPrice _ (Ioo_subset_Icc_self hpab)).1
      have hBound : δ p.1 ≤ (t-p.1)/2 :=
        (le_abs_self _).trans (hδp.trans (min_le_right _ _))
      exact ⟨δ,ν,hδ,hDer,lt_add_of_pos_right _ (hSign _),
        by linarith only [hBound,hLess],
        fun u hu => ⟨((hPrice u hu).1).trans (min_le_left _ _),(hPrice u hu).2⟩⟩
    · let ε := min ρ ((r.1-s)/2)
      have hε : 0 < ε := lt_min hρ (half_pos (sub_pos.mpr hLess))
      obtain ⟨δ,ν,hδ,hDer,hSign,hPrice⟩ :=
        exists_signed_clock_displacement (a := a) (b := b) hε hL' hκ false
      have hδr := (hPrice _ (Ioo_subset_Icc_self hrab)).1
      have hBound : -δ r.1 ≤ (r.1-s)/2 :=
        (neg_le_abs _).trans (hδr.trans (min_le_right _ _))
      exact ⟨δ,ν,hδ,hDer,by linarith only [hBound,hLess],
        add_lt_of_neg_right _ (hSign _),
        fun u hu => ⟨((hPrice u hu).1).trans (min_le_left _ _),(hPrice u hu).2⟩⟩
  obtain ⟨δ,ν,hδ,hDer,hStart,hEnd,hPrice⟩ := hChoose
  let D := displaceCausalClock δ
  have hD : Continuous D := (continuous_fst.add (hδ.continuous.comp continuous_fst)).prodMk continuous_snd
  have hTime {x : Four} (hx : x.1 ∈ Icc a b) : (D x).1 ∈ A.times := by
    have hBound := abs_le.mp (hPrice _ hx).1
    apply hT
    change a-ρ ≤ x.1+δ x.1 ∧ x.1+δ x.1 ≤ b+ρ
    exact ⟨by linarith only [hx.1,hBound.1],by linarith only [hx.2,hBound.2]⟩
  have hIn := eventually_causalPiece_of_vertical_timelike hS hI hVert hs
    (hTime (Ioo_subset_Icc_self hrab)) hStart r.2
  have hOut := eventually_causalPiece_of_vertical_timelike hS hI hVert
    (hTime (Ioo_subset_Icc_self hpab)) ht hEnd p.2
  obtain ⟨U,hU,V,hV,hSub₁⟩ := mem_nhds_prod_iff.mp hIn
  obtain ⟨W,hW,Z,hZ,hSub₂⟩ := mem_nhds_prod_iff.mp hOut
  obtain ⟨x,hx,hxLim⟩ := mem_closure_iff_seq_limit.mp hClosed
  have hxR := hxLim.fst_nhds
  have hxP := hxLim.snd_nhds
  have heR : ∀ᶠ n in atTop, (x n).1.1 ∈ Ioo a b :=
    hxR.fst_nhds.eventually (isOpen_Ioo.mem_nhds hrab)
  have heP : ∀ᶠ n in atTop, (x n).2.1 ∈ Ioo a b :=
    hxP.fst_nhds.eventually (isOpen_Ioo.mem_nhds hpab)
  have hSpace : ∀ᶠ n in atTop, (x n).1.2 ∈ ball r.2 1 :=
    hxR.snd_nhds.eventually (ball_mem_nhds _ zero_lt_one)
  have hStartV := (hD.continuousAt.tendsto.comp hxR).eventually hV
  have hEndW := (hD.continuousAt.tendsto.comp hxP).eventually hW
  obtain ⟨n,hnR,hnP,hnSpace,hnV,hnW⟩ :=
    (heR.and (heP.and (hSpace.and (hStartV.and hEndW)))).exists
  have hReach := reaches_of_clock_displacement hρ.le hC₀ hC hL hSpeed
    (fun q hq => (hVert q hq).le) hMixed hT hMod hδ hDer hPrice
    (Ioo_subset_Icc_self hnR) (ball_subset_closedBall hnSpace)
    (Ioo_subset_Icc_self hnP) (hx n)
  refine Filter.mem_of_superset (prod_mem_nhds hU hZ) fun z hz => ?_
  have hFirst : causalPiece A.metric A.times z.1 (D (x n).1) :=
    hSub₁ (show (z.1,D (x n).1) ∈ U ×ˢ V from ⟨hz.1,hnV⟩)
  have hLast : causalPiece A.metric A.times (D (x n).2) z.2 :=
    hSub₂ (show (D (x n).2,z.2) ∈ W ×ˢ Z from ⟨hnW,hz.2⟩)
  exact (hReach.head hFirst).tail hLast

end QG.Scalar.Geometry
