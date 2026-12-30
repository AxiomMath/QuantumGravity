import QG.Scalar.Measurements.Area.Focusing.AreaFocusingMatchedAngular
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingSignedScreenTransport

/-! The signed radius chart and exact focusing for the original matched sky. -/

noncomputable section

open Filter Metric Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

/-- The signed extension fixes the original physical sky on a positive
collar beyond the marked stop, with the same angular Gram and affine dates. -/
structure MatchedSkyFocusingChart (c : Constants) (g : ℝ → Metric4) (φ : ℝ → Function4)
    (U : ℝ → Rays) (B : ℝ) where
  amplitudeHalfWidth : ℝ
  amplitudeHalfWidth_pos : 0 < amplitudeHalfWidth
  buffer : ℝ
  buffer_pos : 0 < buffer
  collar : Set Space3
  collar_open : IsOpen collar
  sphere_subset : sphere (0 : Space3) 1 ⊆ collar
  collar_nonzero : collar ⊆ {n | 0 < ‖n‖}
  signedRay : ℝ → Rays
  radius : ((ℝ × Space3) × ℝ) → ℝ
  inverse : ((ℝ × Space3) × ℝ) → ℝ
  geometry :
    let A := Ioo (-amplitudeHalfWidth) amplitudeHalfWidth
    let P := A ×ˢ collar
    let I := Ioo (-buffer) (B+buffer)
    let J := Ioo (-(buffer/2)) (B+buffer/2)
    ContDiffOn ℝ 5 (fun p : (ℝ × Space3) × ℝ => signedRay p.1.1 p.1.2 p.2) (P ×ˢ I) ∧
      (∀ a ∈ A, ∀ n ∈ sphere (0 : Space3) 1, ∀ t ∈ Icc 0 (B+buffer),
        signedRay a n t = U a n t ∧ screenMetric (g a) (signedRay a) t n =
          screenMetric (g a) (U a) t n) ∧
      ContDiffOn ℝ 3 radius (P ×ˢ I) ∧ ContDiffOn ℝ 3 inverse (P ×ˢ J) ∧
      (∀ p ∈ P ×ˢ J, inverse p ∈ I ∧ radius (p.1,inverse p) = p.2 ∧
        (∀ t ∈ I, radius (p.1,t) = p.2 → inverse p = t) ∧
        HasDerivAt (fun s => inverse (p.1,s))
          (deriv (fun s => radius (p.1,s)) (inverse p))⁻¹ p.2) ∧
      (∀ a ∈ A, ∀ n ∈ sphere (0 : Space3) 1,
        let ρ := fun t => Real.sqrt (radiusSq (g a) (U a) t n)
        let F := rayFocusingDensity c (g a) (φ a) (U a) n
        ρ 0 = 0 ∧ HasDerivWithinAt ρ 1 (Icc 0 B) 0 ∧ inverse ((a,n),0) = 0 ∧
        HasDerivAt (fun r => inverse ((a,n),r)) 1 0 ∧
        (∀ t ∈ I, 0 ≤ t → radius ((a,n),t) = ρ t) ∧
        (∀ r ∈ J, 0 ≤ r → 0 ≤ inverse ((a,n),r) ∧ ρ (inverse ((a,n),r)) = r) ∧
        ContDiffOn ℝ 2 ρ (Icc 0 B) ∧
        ∀ t ∈ Ioc 0 B, 0 < ρ t ∧ iteratedDeriv 2 ρ t = -4 * Real.pi * c.G * ρ t * F t) ∧
      ∀ n ∈ sphere (0 : Space3) 1,
        (∀ t ∈ I, radius ((0,n),t) = t) ∧ ∀ r ∈ J, inverse ((0,n),r) = r

set_option maxHeartbeats 1800000 in
/-- Construct the signed affine and parallel-screen extensions from the
same launch data, then use them to focus the original matched rays. -/
theorem matchedSky_physicalFocusing_of_signedFields {c : Constants} {g : ℝ → Metric4}
    {φ : ℝ → Function4} {U : ℝ → Rays} {tip : Four}
    (hSky : QG.Canonical.AreaSource.MatchedSky g tip U)
    (hVacRay : ∀ n t, U 0 n t = tip + t • ((-1 : ℝ),n))
    {B b : ℝ} (hB : 0 < B) (hBb : B < b)
    (hGeo : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ n ∈ sphere (0 : Space3) 1,
      geodesic (g a) (U a n) (Icc 0 b))
    {V : Set (ℝ × Four)} (hV : IsOpen V)
    (hg : ∀ i j, ContDiffOn ℝ 6 (fun p : ℝ × Four => g p.1 p.2 i j) V)
    (hSym : ∀ p ∈ V, (g p.1 p.2).IsSymm)
    (hInv : ∀ p ∈ V, (g p.1 p.2).det ≠ 0)
    (hField : ∀ p ∈ V, fieldEq c (g p.1) (φ p.1) p.2 = 0 ∧ DifferentiableAt ℝ (φ p.1) p.2)
    (hVac : g 0 = fun _ => assemble 1 1 0)
    (hTube : ∀ n ∈ sphere (0 : Space3) 1, ∀ t ∈ Icc 0 b,
      (0,tip + t • ((-1,n) : Four)) ∈ V) :
    Nonempty (MatchedSkyFocusingChart c g φ U B) := by
  have hb := hB.trans hBb
  have hOldTube := matchedSky_eventually_mem_spacetimeTube hSky hVacRay hV hb hTube
  obtain ⟨r,hr,hNear⟩ := Metric.eventually_nhds_iff_ball.mp (hGeo.and hOldTube)
  obtain ⟨E,hE₀,S₀,hSkyData⟩ := hSky
  obtain ⟨ε,hε,hOldReg,hOldLaunch⟩ := hSkyData b hb
  let σ := min ε r
  let J := Ioo (-σ) σ
  have hσ : 0 < σ := lt_min hε hr
  have hJ₀ : (0 : ℝ) ∈ J := ⟨neg_lt_zero.mpr hσ,hσ⟩
  have hJOld : J ⊆ Ioo (-ε) ε := fun _ ha =>
    ⟨(neg_le_neg (min_le_left ε r)).trans_lt ha.1,ha.2.trans_le (min_le_left ε r)⟩
  have hJBall : J ⊆ ball (0 : ℝ) r := fun a ha => by
    rw [Real.ball_eq_Ioo,zero_sub,zero_add]
    exact ⟨(neg_le_neg (min_le_right ε r)).trans_lt ha.1,ha.2.trans_le (min_le_right ε r)⟩
  have hMetric6 (i j : Index) :
      ContDiffOn ℝ ((5+1 : ℕ) : ℕ∞ω) (fun p : ℝ × Four => g p.1 p.2 i j) V := hg i j
  have hE : ContDiffOn ℝ 5 E J := ((hOldReg 5).1).mono hJOld
  obtain ⟨α,hα,δ,hδ,N,hN,hNS,_,X,W,hX,hW,hInit,hODE,hReference⟩ :=
    signedGeodesic_affine_slab (m := 5) (by decide) hV hMetric6 hInv hVac tip hb hTube hE₀ hσ hE
  let A₁ := Ioo (-α) α
  let I₁ := Ioo (-δ) (b+δ)
  let D₁ := (A₁ ×ˢ N) ×ˢ I₁
  have hOldStop₁ : Icc 0 b ⊆ I₁ := fun _ ht =>
    ⟨(neg_lt_zero.mpr hδ).trans_le ht.1,ht.2.trans_lt (lt_add_of_pos_right _ hδ)⟩
  have hD₁ : IsOpen D₁ := (isOpen_Ioo.prod hN).prod isOpen_Ioo
  have hCore : (({0} : Set ℝ) ×ˢ sphere (0 : Space3) 1) ×ˢ Icc 0 b ⊆ D₁ := by
    rintro ⟨⟨a,n⟩,t⟩ ⟨⟨ha,hn⟩,ht⟩
    have h0 : a = 0 := ha
    subst a
    exact ⟨⟨⟨neg_lt_zero.mpr hα,hα⟩,hNS hn⟩,hOldStop₁ ht⟩
  obtain ⟨β,hβ,η,hη,M,hM,hMS,_,S,hAJ,hDom,_,hS0,hS,_⟩ :=
    signedScreen_affine_slab (m := 5) (by decide) hV hMetric6 hInv hVac hb
      isOpen_Ioo hJ₀ hE₀ hE hD₁ hCore hX hW
      (fun p hp => ⟨(hODE p.1.1 hp.1.1 p.1.2 hp.1.2 p.2 hp.2).1,
        (hODE p.1.1 hp.1.1 p.1.2 hp.1.2 p.2 hp.2).2.1⟩)
  let A := Ioo (-β) β
  let I₂ := Ioo (-η) (b+η)
  let I := Ioo (-η) b
  let D := (A ×ˢ M) ×ˢ I
  have hA₀ : (0 : ℝ) ∈ A := ⟨neg_lt_zero.mpr hβ,hβ⟩
  have hOldStop : Icc 0 b ⊆ I₂ := fun _ ht =>
    ⟨(neg_lt_zero.mpr hη).trans_le ht.1,ht.2.trans_lt (lt_add_of_pos_right _ hη)⟩
  have hTime : I ⊆ I₂ := fun _ ht => ⟨ht.1,ht.2.trans (lt_add_of_pos_right _ hη)⟩
  have hBox : D ⊆ D₁ := fun p hp => hDom ⟨hp.1,hTime hp.2⟩
  have hW₂ := ((hW.mono hBox).of_le (by decide : (2 : ℕ∞ω) ≤ 5))
  have hX₅ := hX.mono hBox
  have hReach (a : ℝ) (ha : a ∈ A) (n : Space3) (hn : n ∈ M) (t : ℝ) (ht : t ∈ I₂) :=
    let hp := hDom (show ((a,n),t) ∈ (A ×ˢ M) ×ˢ I₂ from ⟨⟨ha,hn⟩,ht⟩)
    hODE a hp.1.1 n hp.1.2 t hp.2
  have hLaunch (a : ℝ) (ha : a ∈ A) (n : Space3) (hn : n ∈ M) :=
    let hp := hDom (show ((a,n),0) ∈ (A ×ˢ M) ×ˢ I₂ from
      ⟨⟨ha,hn⟩,hOldStop ⟨le_rfl,hb.le⟩⟩)
    hInit a hp.1.1 n hp.1.2
  have hNewVac (n : Space3) (hn : n ∈ M) (t : ℝ) (ht : t ∈ I) : W 0 n t = (-1,n) :=
    let hp := hBox (show ((0,n),t) ∈ D from ⟨⟨hA₀,hn⟩,ht⟩)
    (hReference n hp.1.2 t hp.2).2
  let O (a : ℝ) := (fun p : Four => (a,p)) ⁻¹' V
  have hO (a : ℝ) : IsOpen (O a) := hV.preimage (continuous_const.prodMk continuous_id)
  have hGa (a : ℝ) : ContDiffOn ℝ 2 (g a) (O a) := by
    intro p hp
    apply ContDiffAt.contDiffWithinAt
    refine QG.Scalar.Geometry.ADM.contDiffAt_metric_iff.mpr fun i j => ?_
    exact (((hg i j).of_le (by decide : (2 : ℕ∞ω) ≤ 6)).contDiffAt (hV.mem_nhds hp)).comp p
      (contDiff_const.prodMk contDiff_id).contDiffAt
  let sample (p : (ℝ × Space3) × ℝ) : ℝ × Four := (p.1.1,X p.1.1 p.1.2 p.2)
  have hSample : ContDiffOn ℝ 3 sample D :=
    contDiffOn_fst.fst.prodMk (hX₅.of_le (by decide : (3 : ℕ∞ω) ≤ 5))
  have hSampleIn : MapsTo sample D V :=
    fun p hp => (hReach p.1.1 hp.1.1 p.1.2 hp.1.2 p.2 (hTime hp.2)).1
  have hPull (i j : Index) : ContDiffOn ℝ 3
      (fun p : (ℝ × Space3) × ℝ => g p.1.1 (X p.1.1 p.1.2 p.2) i j) D :=
    ((hg i j).of_le (by decide : (3 : ℕ∞ω) ≤ 6)).comp hSample hSampleIn
  obtain ⟨a₀,ha₀,d,hd,C,hC,hCS,hCNonzero,R,τ,hRefine,hR,hτ,hInvChart,hRead,hVacChart⟩ :=
    signedScreen_physicalRadius_focusing tip isOpen_Ioo hA₀ hM hMS (neg_lt_zero.mpr hη) hB hBb
      (fun a _ => hO a) (fun a _ p hp => hSym (a,p) hp)
      (fun a _ p hp => isUnit_iff_ne_zero.mpr (hInv (a,p) hp))
      (fun a _ => hGa a) hX₅ hW₂ hPull
      (fun a ha n hn t ht => hReach a ha n hn t (hTime ht)) hLaunch
      (fun a ha => (hOldLaunch a (hJOld (hAJ ha))).2.1) hVac hNewVac
      (fun a ha n hn => hS0 a ha n (hMS hn))
      (fun a ha n hn t ht v => (hS a ha n (hMS hn) t (hTime ht) v).1)
      (fun a ha n hn t ht => hField (a,X a n t)
        (hReach a ha n (hMS hn) t (hOldStop ⟨ht.1.le,ht.2.trans hBb.le⟩)).1)
  let A' := Ioo (-a₀) a₀
  let P := A' ×ˢ C
  let I' := Ioo (-d) (B+d)
  have hSub : P ×ˢ I' ⊆ D := fun _ hp => hRefine ⟨hp.1,Ioo_subset_Icc_self hp.2⟩
  have hOldMatch (a : ℝ) (ha : a ∈ A) (n : Space3) (hn : n ∈ sphere (0 : Space3) 1) :
      EqOn (U a n) (X a n) (Icc 0 b) := by
    have haJ := hAJ ha
    have haOld := hJOld haJ
    have hAll := hNear a (hJBall haJ)
    have hTip := (hOldLaunch a haOld).2.2 n (mem_sphere_zero_iff_norm.mp hn)
    refine signedRay_eq_of_forwardLaunch hV (fun i j => (hg i j).of_le (by decide : (2 : ℕ∞ω) ≤ 6))
      hInv hb (hAll.1 n hn) (hAll.2 n hn)
      (fun t ht => hReach a ha n (hMS hn) t (hOldStop ht)) ?_ ?_
    · exact hTip.1.trans (hLaunch a ha n (hMS hn)).1.symm
    · exact (hLaunch a ha n (hMS hn)).2.symm ▸ hTip.2.1
  have hMatch (a : ℝ) (ha : a ∈ A') (n : Space3) (hn : n ∈ sphere (0 : Space3) 1)
      (t : ℝ) (ht : t ∈ Icc 0 (B+d)) :
      X a n t = U a n t ∧ screenMetric (g a) (X a) t n = screenMetric (g a) (U a) t n := by
    have hp := hRefine (show ((a,n),t) ∈ P ×ˢ Icc (-d) (B+d) from
      ⟨⟨ha,hCS hn⟩, (neg_nonpos.mpr hd.le).trans ht.1,ht.2⟩)
    have htb : t ∈ Icc 0 b := ⟨ht.1,hp.2.2.le⟩
    have hSame (m : Space3) (hm : m ∈ sphere (0 : Space3) 1) :
        X a m t = U a m t := (hOldMatch a hp.1.1 m hm htb).symm
    have hDX : DifferentiableAt ℝ (fun m => X a m t) n := by
      have hs : ContDiff ℝ 5 (fun m : Space3 => ((a,m),t)) :=
        (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
      exact (((hX₅.comp hs.contDiffOn (fun _ hm => ⟨⟨hp.1.1,hm⟩,hp.2⟩)).contDiffAt
        (hM.mem_nhds hp.1.2)).differentiableAt (by decide))
    have hDU : DifferentiableAt ℝ (fun m => U a m t) n := by
      let Q : Set Space3 := {m | 0 < ‖m‖}
      have hQ : IsOpen Q := isOpen_lt continuous_const continuous_norm
      have hnQ : n ∈ Q := by change 0 < ‖n‖; rw [mem_sphere_zero_iff_norm.mp hn]; norm_num
      have hs : ContDiff ℝ 5 (fun m : Space3 => (a,m,t)) :=
        contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
      exact ((((hOldReg 5).2.1.comp hs.contDiffOn
        (fun _ hm => ⟨hJOld (hAJ hp.1.1),hm,htb⟩)).contDiffAt (hQ.mem_nhds hnQ)).differentiableAt
          (by decide))
    exact ⟨hSame n hn,screenMetric_congr_unitSky hSame ⟨n,hn⟩ hDX hDU⟩
  refine ⟨⟨a₀,ha₀,d,hd,C,hC,hCS,hCNonzero,X,R,τ,?_⟩⟩
  refine ⟨hX₅.mono hSub,hMatch,hR,hτ,hInvChart,?_,hVacChart⟩
  intro a ha n hn
  let ρ (t : ℝ) := Real.sqrt (radiusSq (g a) (U a) t n)
  let ρX (t : ℝ) := Real.sqrt (radiusSq (g a) (X a) t n)
  have hClose : Icc 0 B ⊆ Icc 0 (B+d) := Icc_subset_Icc_right (le_add_of_nonneg_right hd.le)
  have hOrigin : (0 : ℝ) ∈ Icc 0 B := ⟨le_rfl,hB.le⟩
  have hρ : EqOn ρ ρX (Icc 0 (B+d)) := by
    intro t ht
    change Real.sqrt (radiusSq (g a) (U a) t n) =
      Real.sqrt (radiusSq (g a) (X a) t n)
    rw [radiusSq,radiusSq,(hMatch a ha n hn t ht).2]
  obtain ⟨h0,hSlope,hτ0,hτSlope,hRX,hτX,hρX,hFocusX⟩ := hRead a ha n hn
  refine ⟨(hρ (hClose hOrigin)).trans h0,hSlope.congr_of_mem (hρ.mono hClose) hOrigin,
    hτ0,hτSlope,?_,?_,hρX.congr (hρ.mono hClose),?_⟩
  · intro t ht ht₀
    exact (hRX t ht ht₀).trans (hρ ⟨ht₀,ht.2.le⟩).symm
  · intro r hr hr₀
    obtain ⟨ht₀,hρτ⟩ := hτX r hr hr₀
    have ht := (hInvChart ((a,n),r) ⟨⟨ha,hCS hn⟩,hr⟩).1
    exact ⟨ht₀,(hρ ⟨ht₀,ht.2.le⟩).trans hρτ⟩
  · intro t ht
    have htn : t ∈ Ioo 0 (B+d) := ⟨ht.1,ht.2.trans_lt (lt_add_of_pos_right _ hd)⟩
    have hNear : ∀ᶠ s in 𝓝 t, s ∈ Icc 0 (B+d) :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds htn) Ioo_subset_Icc_self
    have he : ρ =ᶠ[𝓝 t] ρX := hNear.mono fun _ hs => hρ hs
    have hD := rayFocusingDensity_congr_originalRay (c := c) (g := g a) (φ := φ a)
      (hNear.mono fun s hs => (hMatch a ha n hn s hs).1.symm)
      (hNear.mono fun s hs => (hMatch a ha n hn s hs).2.symm)
    have hEq := (he.iteratedDeriv 2).self_of_nhds
    change 0 < ρ t ∧
      iteratedDeriv 2 ρ t = -4 * Real.pi * c.G * ρ t * rayFocusingDensity c (g a) (φ a) (U a) n t
    rw [he.self_of_nhds, hEq, hD]
    exact hFocusX t ht

end QG.Scalar.Laboratory
