import QG.Scalar.Measurements.Area.Focusing.AreaFocusingExtendedRayArea
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingReflectedSky

/-! Sourced area from regularity of the sampled fields on the original forward chart. -/

noncomputable section
open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Recognition QG.Canonical.AreaSource
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

set_option maxHeartbeats 700000 in
/-- Joint regularity of the sampled metric and scalar on the closed
forward affine interval suffices for the sourced comparison. The ray
regularity is supplied by the original MatchedSky. -/
theorem areaSource_focusing_of_oneSided_rays_canonical {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {I : Band} {Y : Profile} {S : Set Species}
    (B : QG.Canonical.Null.FlatInverse e QG.Scalar.Barriers.modes I)
    (w : Field x) (hY : B.Admitted Y)
    (hS : chosen S Y) {factors : Factors x} (hAssigned : Assigned x factors)
    (a : Shear c) (T : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary T b)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    {N : Set Space3} (hN : IsOpen N) (hSphere : Metric.sphere (0 : Space3) 1 ⊆ N)
    (hSub : N ⊆ {n | 0 < ‖n‖}) :
    let y := toEnergy c (B.test Y)
    let U := B.bundle Y
    let g := fun v : ℝ => metricPath c e.lift (e.flow (v • y))
    let φ := fun v : ℝ => scalarPath (e.flow (v • y))
    let D := QG.Canonical.Null.loss e I (B.test Y) U
    let V := (Ioo (-δ) δ ×ˢ N) ×ˢ Icc 0 (I.B + 2 * η)
    (∀ i j, ContDiffOn ℝ 3 (fun p : (ℝ × Space3) × ℝ => g p.1.1 (U p.1.1 p.1.2 p.2) i j) V) →
    ContDiffOn ℝ 3 (fun p : (ℝ × Space3) × ℝ => φ p.1.1 (U p.1.1 p.1.2 p.2)) V →
    Sourced w I S Y B.test ∧ ContDiffAt ℝ 2 D 0 ∧
      iteratedDeriv 2 D 0 / 2 = coefficient c I Y ∧
      Tendsto (B.areaLoss Y) atTop (𝓝 (coefficient c I Y)) ∧
      ∃ K > (0 : ℝ), Remainder D (coefficient c I Y) K ∧
        ∀ᶠ L : ℝ in atTop, |B.areaLoss Y L - coefficient c I Y| ≤ K/L := by
  intro y U g φ D V hMetric hScalar
  let d := I.B + 2 * η
  have hd : 0 < d := by dsimp [d, Band.B]; linarith [I.inside.1,I.inside.2]
  have hBundle : QG.Canonical.Null.WeakBundle e QG.Scalar.Barriers.modes I Y (B.test Y) U :=
    B.traces Y hY.1 hY.2
  obtain ⟨β,hβ,hRegular⟩ := matchedSky_reflected_rays hBundle.2.1 hd
  let r := min δ β
  let ε := r/2
  have hr : 0 < r := lt_min hδ hβ
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hεr : ε < r := by dsimp [ε]; linarith
  let O := (Ioo (-r) r ×ˢ N) ×ˢ Ioo (-d/6) d
  have hO : IsOpen O := (isOpen_Ioo.prod hN).prod isOpen_Ioo
  have hBox (v : ℝ) (hv : v ∈ Icc (-ε) ε) (n : Angle) (t : ℝ) (ht : t ∈ Icc 0 (I.B+η)) :
      ((v,n.val),t) ∈ O :=
    ⟨⟨⟨(neg_lt_neg hεr).trans_le hv.1,hv.2.trans_lt hεr⟩,hSphere n.property⟩,
      by dsimp [d] at hd ⊢; linarith [ht.1], by dsimp [d]; linarith [ht.2]⟩
  let F := focusingRayReflection (fun p : (ℝ × Space3) × ℝ => U p.1.1 p.1.2 p.2)
  let G (p : (ℝ × Space3) × ℝ) := Matrix.of fun i j =>
    focusingRayReflection (fun q : (ℝ × Space3) × ℝ => g q.1.1 (U q.1.1 q.1.2 q.2) i j) p
  let Q (p : ℝ × Space3 × ℝ) : (ℝ × Space3) × ℝ := ((p.1,p.2.1),p.2.2)
  let s := focusingRayReflection (fun q : (ℝ × Space3) × ℝ => φ q.1.1 (U q.1.1 q.1.2 q.2))
  have hSubDomain : (Ioo (-r) r ×ˢ N) ×ˢ Icc 0 d ⊆ V := by
    intro p hp
    have h := min_le_left δ β
    exact ⟨⟨⟨(neg_le_neg h).trans_lt hp.1.1.1,hp.1.1.2.trans_le h⟩,hp.1.2⟩,hp.2⟩
  have hG (i j : Index) : ContDiffOn ℝ 3 (fun p => G p i j) O :=
    focusingRayReflection_contDiffOn (isOpen_Ioo.prod hN) hd (n := 3) (by decide)
      ((hMetric i j).mono hSubDomain)
  have hs : ContDiffOn ℝ 3 s O :=
    focusingRayReflection_contDiffOn (isOpen_Ioo.prod hN) hd (n := 3) (by decide)
      (hScalar.mono hSubDomain)
  have hQ : ContDiff ℝ 3 Q :=
    (contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd
  have hExt (p : ℝ × Space3 × ℝ)
      (hp : p ∈ Icc (-ε) ε ×ˢ Metric.sphere (0 : Space3) 1 ×ˢ Icc 0 I.B) :
      ContDiffAt ℝ 3 (s ∘ Q) p :=
    (hs.contDiffAt (hO.mem_nhds (hBox p.1 hp.1 ⟨p.2.1,hp.2.1⟩ p.2.2
      ⟨hp.2.2.1, hp.2.2.2.trans (le_add_of_nonneg_right hη.le)⟩))).comp p hQ.contDiffAt
  refine areaSource_focusing_of_extended_rays_canonical B w hY hS hAssigned a T b hBoundary
    hε hη hO hBox (F := F) (G := G) (s ∘ Q) hExt
    (hRegular r hr (min_le_right _ _) N hN hSub) ?_ ?_ hG ?_ ?_
  · intro p _ hp
    exact focusingRayReflection_of_nonneg hp.le
  · intro v _ n
    exact focusingRayReflection_of_nonneg (x := ((v,n.val),0)) le_rfl
  · intro v _ n t ht
    apply Matrix.ext
    intro i j
    exact focusingRayReflection_of_nonneg
      (f := fun q : (ℝ × Space3) × ℝ => g q.1.1 (U q.1.1 q.1.2 q.2) i j)
      (x := ((v,n.val),t)) ht.1.le
  · intro v _ n t ht
    exact focusingRayReflection_of_nonneg
      (f := fun q : (ℝ × Space3) × ℝ => φ q.1.1 (U q.1.1 q.1.2 q.2))
      (x := ((v,n.val),t)) ht.1.le

end QG.Scalar.Laboratory
