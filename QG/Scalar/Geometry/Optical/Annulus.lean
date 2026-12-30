import QG.Scalar.Geometry.Optical.StationGerms

/-! A single open subannulus and one analytic station core before the
shape, frequent radius, small marked strength and box radius are chosen. -/

noncomputable section
open Set Filter Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open QG.Scalar.Measurements.Stations
open scoped Topology

namespace QG.Scalar.Geometry.Optical

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ : ℝ} {Z : StationCellCore}

private theorem site_domain (h : ∀ᶠ z in 𝓝 ((0 : ℝ × ℝ × ℝ),(5:ℝ)/6),
    0 < z.1.2.1 → Site e hχ τ Z z) :
    ∃ (Y : Set ℝ) (d : ℝ), IsOpen Y ∧ (5:ℝ)/6 ∈ Y ∧ Y ⊆ Ioo 0 (7/8) ∧ 0 < d ∧
      ∀ p ∈ stationCellDomain Y d d d d, ∀ ξ ∈ StationCellInterval,
        Site e hχ τ Z (stationCellSite p ξ) := by
  obtain ⟨δ,hδ,hNear⟩ := Metric.eventually_nhds_iff.mp h
  let d := min (δ/2) (1/48)
  have hd : 0 < d := by unfold d; positivity
  have hSmall : d ≤ δ/2 := min_le_left _ _
  have hAnn : d ≤ 1/48 := min_le_right _ _
  let Y := Ioo (5/6 - d) (5/6 + d)
  refine ⟨Y,d,isOpen_Ioo,⟨by linarith,by linarith⟩,?_,hd,?_⟩
  · intro y hy
    obtain ⟨hl,hr⟩ := hy
    exact ⟨by linarith,by linarith⟩
  rintro ⟨⟨y,a,b,η⟩,r⟩ ⟨⟨hy,ha,hb,hη⟩,hr⟩ ξ hξ
  have hξ' : |ξ| ≤ 1 := abs_le.mpr ⟨by linarith [hξ.1],by linarith [hξ.2]⟩
  have hr' : |r * ξ| < d := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hξ').trans_lt (abs_lt.mpr hr)
  have hCenter : |y + r*ξ - 5/6| < δ := by
    obtain ⟨hl,hu⟩ := abs_lt.mp hr'
    exact abs_lt.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
  apply hNear (y := ((a,b,η),y+r*ξ)) _ hb.1
  rw [Prod.dist_eq,dist_zero_right,Prod.norm_def,Prod.norm_def,Real.dist_eq]
  simp only [Real.norm_eq_abs,abs_of_nonneg ha.1,abs_of_nonneg hb.1.le,abs_of_nonneg hη.1,
    max_lt_iff]
  exact ⟨⟨by linarith [ha.2],by linarith [hb.2],by linarith [hη.2]⟩,hCenter⟩

private theorem site_optical {U : Set StationCellPoint}
    (h : ∀ p ∈ U, ∀ ξ ∈ StationCellInterval, Site e hχ τ Z (stationCellSite p ξ))
    {b ε cap : ℝ} {O : Set Param} {Q : Param × QuotientPoint → QuotientPoint}
    {u : Param} {B : SeedBox e hχ b τ u} (pair : StationOpticalPair B (2*b) ε cap O Q)
    {y : ℝ} {I : Band} (hI : StationCellPatch b y B.r I)
    (hT : MapsTo (stationCellParam c.G b) (stationCellRegion u y B.r) U) : Z.optical B I Q := by
  intro θ hθ X f k
  let z (s : ℝ) : StationCellAxis := ((θ.2,b,Real.sqrt (θ.1/(Real.pi*c.G))),s/b)
  have hSite (s : ℝ) (hs : s ∈ Icc I.A I.B) : Site e hχ τ Z (z s) := by
    have hWidth : I.width ≤ b*B.r := by linarith only [hI.narrow,I.inside.1]
    have hBand : I.center-I.width ≤ s ∧ s ≤ I.center+I.width := hs
    rw [hI.centre] at hBand
    have hRegion : (θ,s/b,(0:ℝ)) ∈ stationCellRegion u y B.r := by
      refine ⟨hθ,⟨(le_div_iff₀ hI.positive).mpr ?_,(div_le_iff₀ hI.positive).mpr ?_⟩,
        neg_nonpos.mpr B.positive.1.le,B.positive.1.le⟩
      · linarith only [hBand.1,hWidth]
      · linarith only [hBand.2,hWidth]
    have hZero : (0:ℝ) ∈ StationCellInterval := by norm_num [StationCellInterval]
    simpa only [stationCellSite,stationCellParam,zero_mul,add_zero,z] using h _ (hT hRegion) 0 hZero
  have hDate (s : ℝ) (hs : s ∈ Icc I.A I.B) : X s ∈ Ioo 0 b := (hSite s hs).interior
  constructor
  · intro s hs
    refine ⟨hDate s hs,?_⟩
    exact ((hSite s hs).reads pair θ hθ rfl).1.trans (mul_div_cancel₀ _ hI.positive.ne')
  intro r hr
  have hAB : I.A ≤ I.B := by unfold Band.A Band.B; linarith [I.inside.1]
  have hA := left_mem_Icc.mpr hAB
  have hB := right_mem_Icc.mpr hAB
  have hr' : r ∈ Icc 0 b :=
    ⟨(hDate _ hA).1.le.trans hr.1.le,hr.2.le.trans (hDate _ hB).2.le⟩
  exact ((hSite _ hA).reads pair θ hθ rfl).2 r hr'

/-- Volume III smoothcell and jetcell on the original Einstein flow.
Every choice of the later physical optical pair in the common domain
uses this same analytic core. -/
theorem annulus (hχ : Completion χ) (G : EinsteinFlow c)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift) (τ : ℝ) :
    Nonempty (Annulus e hχ τ) := by
  obtain ⟨Z,hZ⟩ := local_core hχ G hFlow hLift τ
  obtain ⟨Y,d,ho,hy,hY,hd,hs⟩ := site_domain hZ
  refine ⟨⟨Z,Y,d,d,d,d,ho,hy,hY,⟨hd,hd,hd,hd⟩,fun _ hp _ hξ => (hs _ hp _ hξ).regular,?_⟩⟩
  intro b ε cap O Q u B pair y I hI hT
  exact site_optical hs pair hI hT

end QG.Scalar.Geometry.Optical
