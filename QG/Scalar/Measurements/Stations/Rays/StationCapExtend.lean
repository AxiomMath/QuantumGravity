import QG.Scalar.Measurements.Stations.Rays.StationCapProfile
import QG.Scalar.Measurements.Stations.Optics.StationRankPatch
import QG.Scalar.Measurements.Stations.Optics.StationOpticalCoordinate
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Extend a smooth affine cap trace through the rim. -/

noncomputable section

open Filter Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Scalar.Fields

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

open private seedDiamond_integralClock from QG.Scalar.Measurements.NullFaces.Charts.SeedDiamondAssembly

/-- A smooth affine trace supported away from the tip has a smooth areal extension. -/
theorem StationRankBox.capExtend (R : StationRankBox D B) (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    (G : ℝ → ℝ) (hG : ContDiff ℝ ∞ G) (hOff : ∃ d > (0:ℝ), ∀ s < d, G s = 0) :
    let E := C.P.realize hχ C.hz
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∃ δ > (0:ℝ), ∀ x < δ, g x = 0) ∧
      (∀ s ∈ Icc 0 E.B, g (C.X s) = G s) ∧ g b = G E.B := by
  intro E
  have hb := C.P.radius_pos
  obtain ⟨Ω,ho,hΩ,hQ,_,_⟩ := R.patch hb hθ
  let cap (x : ℝ) : QuotientPoint := (b-x,x)
  let V := cap ⁻¹' Ω
  let radius (x : ℝ) := (D.bondi θ b (cap x)).2
  let clock (x : ℝ) := E.affine (radius x)
  have hCap : ContDiff ℝ ∞ cap := (contDiff_const.sub contDiff_id).prodMk contDiff_id
  have hV : IsOpen V := ho.preimage hCap.continuous
  have hCapV : Icc 0 b ⊆ V := fun x hx =>
    hΩ (cap x) (sub_nonneg.mpr hx.2) (by simp [cap]) hx.1
  have hRadius : ContDiffOn ℝ ∞ radius V :=
    (hQ.comp hCap.contDiffOn (fun _ hx => hx)).snd
  have hX : ContinuousOn C.X (Icc 0 E.B) :=
    fun s hs => (C.cone.smooth s hs).continuousAt.continuousWithinAt
  have hImage : C.X '' Ioo 0 E.B = Ioo 0 b := by
    simpa only [C.cone.tip,C.cone.rim,sub_zero] using
      hX.image_Ioo_of_strictMonoOn C.cone.length.le C.cone.coord
  have hRead (s : ℝ) (hs : s ∈ Ioo 0 E.B) :
      radius (C.X s) ∈ Ioo 0 E.rim ∧ clock (C.X s) = s := by
    obtain ⟨_,r,hr,ha,hR⟩ := C.cap s hs
    simpa only [radius,cap,clock,hR] using And.intro hr ha
  have hRadiusOpen : MapsTo radius (Ioo 0 b) (Ioo 0 E.rim) := by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := hImage.symm ▸ hx
    exact (hRead s hs).1
  have hRadiusClosed : MapsTo radius (Icc 0 b) (Icc 0 E.rim) := by
    have hClosure := hRadiusOpen.closure_of_continuousOn (by
      rw [closure_Ioo hb.ne]
      exact hRadius.continuousOn.mono hCapV)
    have hRimPos : 0 < E.rim := C.P.rim_pos
    rwa [closure_Ioo hb.ne, closure_Ioo hRimPos.ne] at hClosure
  let U := V ∩ radius ⁻¹' C.P.S
  have hU : IsOpen U := hRadius.continuousOn.isOpen_inter_preimage hV C.P.open_s
  have hCapU : Icc 0 b ⊆ U := fun x hx => ⟨hCapV hx,C.P.arc (hRadiusClosed hx)⟩
  have hClockRate : ContDiffOn ℝ ∞ (fun r => E.k (0,r)) C.P.S :=
    C.P.fields.smooth.1.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ hr => ⟨C.P.zero_u,hr⟩)
  have hClockDeriv (r : ℝ) (hr : r ∈ C.P.S) : HasDerivAt E.affine (E.k (0,r)) r :=
    (seedDiamond_integralClock C.P.open_s C.P.convex_s C.P.zero_u C.P.rim_pos C.P.arc
      C.P.fields.smooth.1 C.P.fields.k_pos).2.2.2 r hr
  have hAffine : ContDiffOn ℝ ∞ E.affine C.P.S :=
    (contDiffOn_infty_iff_deriv_of_isOpen C.P.open_s).2
      ⟨fun r hr => (hClockDeriv r hr).differentiableAt.differentiableWithinAt,
        hClockRate.congr fun r hr => (hClockDeriv r hr).deriv⟩
  have hClock : ContDiffOn ℝ ∞ clock U :=
    hAffine.comp (hRadius.mono inter_subset_left) (fun _ hx => hx.2)
  have hXMaps : MapsTo C.X (Icc 0 E.B) (Icc 0 b) := by
    simpa only [sub_zero] using C.cone.maps
  have hTraceOpen : EqOn (clock ∘ C.X) id (Ioo 0 E.B) := fun s hs => (hRead s hs).2
  have hTraceClosed : EqOn (clock ∘ C.X) id (Icc 0 E.B) :=
    hTraceOpen.of_subset_closure (hClock.continuousOn.comp hX (hXMaps.mono_right hCapU))
      continuousOn_id Ioo_subset_Icc_self (by rw [closure_Ioo C.cone.length.ne])
  have hClockZero : clock 0 = 0 := by
    simpa only [Function.comp_apply,C.cone.tip,id_eq] using
      hTraceClosed (show 0 ∈ Icc 0 E.B from ⟨le_rfl,C.cone.length.le⟩)
  obtain ⟨d,hd,hOff⟩ := hOff
  have hNear : clock ⁻¹' Iio d ∈ 𝓝 0 :=
    (hClock.contDiffAt (hU.mem_nhds (hCapU ⟨le_rfl,hb.le⟩))).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (hClockZero.symm ▸ hd))
  obtain ⟨ε,hε,hεNear⟩ := Metric.mem_nhds_iff.mp hNear
  let δ := ε/2
  have hδ : 0 < δ := half_pos hε
  let O := U ∩ Ioi (δ/2)
  have hInside : Icc δ b ⊆ O := fun x hx =>
    ⟨hCapU ⟨hδ.le.trans hx.1,hx.2⟩,(half_lt_self hδ).trans_le hx.1⟩
  obtain ⟨K,hK,hKInterior,hKO⟩ := exists_compact_between isCompact_Icc
    (hU.inter isOpen_Ioi) hInside
  obtain ⟨η,hη,_,hSupp,hOne⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) isOpen_interior isClosed_Icc hKInterior
  have hSupport : tsupport η ⊆ O := by
    change closure (Function.support η) ⊆ O
    rw [hSupp]
    exact (closure_minimal interior_subset hK.isClosed).trans hKO
  let g (x : ℝ) := η x * G (clock x)
  have hg : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport η
    · have hc := hClock.contDiffAt (hU.mem_nhds (hSupport hx).1)
      exact hη.contDiffAt.mul (hG.contDiffAt.comp x hc)
    · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport η).isOpen_compl.eventually_mem hx] with y hy
      change η y * G (clock y) = 0
      rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
  have hgOff (x : ℝ) (hx : x < δ/2) : g x = 0 := by
    have hOut : x ∉ tsupport η := fun h => hx.not_gt (hSupport h).2
    change η x * G (clock x) = 0
    rw [image_eq_zero_of_notMem_tsupport hOut,zero_mul]
  have hgRead (x : ℝ) (hx : x ∈ Icc 0 b) : g x = G (clock x) := by
    change η x * G (clock x) = _
    by_cases hxd : δ ≤ x
    · rw [(hOne x).mp ⟨hxd,hx.2⟩,one_mul]
    · have hxBall : x ∈ ball 0 ε := by
        rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hx.1]
        exact (lt_of_not_ge hxd).trans (half_lt_self hε)
      rw [hOff _ (hεNear hxBall),mul_zero]
  have hTrace (s : ℝ) (hs : s ∈ Icc 0 E.B) : g (C.X s) = G s :=
    (hgRead _ (hXMaps hs)).trans (congrArg G (hTraceClosed hs))
  refine ⟨g,hg,⟨δ/2,half_pos hδ,hgOff⟩,hTrace,?_⟩
  have hXB : C.X E.B = b := C.cone.rim.trans (sub_zero b)
  simpa only [hXB] using hTrace E.B ⟨C.cone.length.le,le_rfl⟩

end QG.Scalar.Measurements.Stations
