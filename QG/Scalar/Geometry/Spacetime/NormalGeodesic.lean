import QG.Scalar.Geometry.Spacetime.Development
import QG.Scalar.Fields.Reconstruction.CausalCone
import QG.Scalar.Fields.Reconstruction.CausalNormal

/-! Signed unit-normal geodesic germs at marked slices of the actual solved wait. -/

noncomputable section
open Filter Matrix Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical QG.Canonical.CommonDevelopment QG.Scalar.Fields

/-- The future unit normal in ADM coordinate components. -/
def admUnitNormal (N : ℝ) (V : Space3) : Four := (N⁻¹, -(N⁻¹ • V))

theorem admUnitNormal_pair {h : Mat3} (hh : h.IsSymm) {N : ℝ} (hN : 0 < N) (V : Space3)
    (w : Four) : metricPair (assemble h N (fun i => V i)) (admUnitNormal N V) w = -N * w.1 := by
  rw [adm_metricPair h N _ hh]
  have hzero : (fun j => (admUnitNormal N V).2 j) +
      (admUnitNormal N V).1 • (fun j => V j) = 0 := by
    funext j
    simp [admUnitNormal]
  rw [hzero]
  simp only [admSpatialPair, zero_dotProduct, add_zero, admUnitNormal]
  field_simp [hN.ne']

theorem admUnitNormal_unit {h : Mat3} (hh : h.IsSymm) {N : ℝ} (hN : 0 < N) (V : Space3) :
    metricPair (assemble h N (fun i => V i)) (admUnitNormal N V) (admUnitNormal N V) = -1 := by
  rw [admUnitNormal_pair hh hN]
  change -N * N⁻¹ = -1
  rw [neg_mul, mul_inv_cancel₀ hN.ne']

/-- The genuine Christoffel spray gives a two-sided geodesic germ with
future unit velocity for every future unit tangent in an open regular metric. -/
theorem exists_future_unit_geodesic {U : Set Four} (hU : IsOpen U)
    {g : Metric4} (hs : ∀ p ∈ U, (g p).IsSymm)
    (hg : ∀ i j, ContDiffOn ℝ 2 (fun p => g p i j) U)
    (hn : ∀ p ∈ U, (g p).det ≠ 0) {p v : Four} (hp : p ∈ U)
    (hv : 0 < v.1) (hunit : metricPair (g p) v v = -1) :
    ∃ ε > 0, ∃ Z : ℝ → Four × Four, Z 0 = (p,v) ∧
      ∀ s ∈ Ioo (-ε) ε, (Z s).1 ∈ U ∧ 0 < (Z s).2.1 ∧
        HasDerivAt Z (geodesicSpray g (Z s)) s ∧
        metricPair (g (Z s).1) (Z s).2 (Z s).2 = -1 := by
  have hsmooth : ContDiffAt ℝ 1 (geodesicSpray g) (p,v) :=
    (geodesicSpray_contDiffOn hU hg hn (p,v) ⟨hp, mem_univ _⟩).contDiffAt
      ((hU.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)
  obtain ⟨Z, hZ, T, hT, hODE⟩ :=
    hsmooth.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  simp only [zero_sub, zero_add] at hODE
  have ht₀ : (0 : ℝ) ∈ Ioo (-T) T := ⟨neg_lt_zero.mpr hT,hT⟩
  have hcont := (hODE 0 ht₀).continuousAt
  have hP : ∀ᶠ s in 𝓝 0, (Z s).1 ∈ U :=
    hcont.fst.tendsto.eventually (hU.mem_nhds (by rw [hZ]; exact hp))
  have hV : ∀ᶠ s in 𝓝 0, 0 < (Z s).2.1 :=
    hcont.snd.fst.tendsto.eventually ((isOpen_Ioi : IsOpen (Ioi (0 : ℝ))).mem_nhds (by rw [hZ]; exact hv))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hP.and hV).and (isOpen_Ioo.mem_nhds ht₀))
  have hnear (s : ℝ) (hs : s ∈ Ioo (-ε) ε) :
      ((Z s).1 ∈ U ∧ 0 < (Z s).2.1) ∧ s ∈ Ioo (-T) T := hball (by
    rw [dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact hs)
  let L := fun s => metricPair (g (Z s).1) (Z s).2 (Z s).2
  have hD (s : ℝ) (hs' : s ∈ Ioo (-ε) ε) : HasDerivAt L 0 s := by
    obtain ⟨⟨hpos,_⟩,ht⟩ := hnear s hs'
    exact geodesicSpray_metric_derivative_zero hU (fun x hx => (hs x hx).eq)
      hpos (isUnit_iff_ne_zero.mpr (hn _ hpos))
      (fun i j => ((hg i j _ hpos).contDiffAt (hU.mem_nhds hpos)).differentiableAt (by norm_num))
      (hODE s ht)
  have hL (s : ℝ) (hs' : s ∈ Ioo (-ε) ε) : L s = L 0 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
      (fun t ht => (hD t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hD t ht).deriv) hs' ⟨neg_lt_zero.mpr hε,hε⟩
  refine ⟨ε,hε,Z,hZ,fun s hs' => ?_⟩
  obtain ⟨⟨hpos,hfuture⟩,ht⟩ := hnear s hs'
  exact ⟨hpos,hfuture,hODE s ht,(hL s hs').trans (by simpa only [L, hZ] using hunit)⟩

/-- Each marked point in an actual comparison wait has a future-oriented
signed geodesic started orthogonally to the marked spatial slice. -/
theorem comparisonWait_unit_normal_geodesic {c : Constants} {x : Realized c} (e : QG.Canonical.Background x)
    {y : Amp} {δ t : ℝ} (hy : SmoothEnergy y) (hsize : xNorm 6 y ≤ δ)
    (hδ : δ ∈ Ioc 0 e.small) (ht : t ∈ comparisonTimes e δ) (r : Space3) :
    let A := comparisonWait e y δ t ht
    let a := e.lift (e.flow y t)
    let N := 1 + a.2.1 r
    let V : Space3 := WithLp.toLp 2 (fun j => a.2.2 j r)
    ∃ ε > 0, ∃ Z : ℝ → Four × Four, Z 0 = ((t,r), admUnitNormal N V) ∧
      ∀ s ∈ Ioo (-ε) ε, (Z s).1.1 ∈ A.times ∧ 0 < (Z s).2.1 ∧
        HasDerivAt Z (geodesicSpray A.metric (Z s)) s ∧
        metricPair (A.metric (Z s).1) (Z s).2 (Z s).2 = -1 := by
  intro A a N V
  have hA := comparisonWait_solved e hy hsize hδ ht
  obtain ⟨hflow,_,_⟩ := e.evolution y δ hy hsize hδ
  have hmargin (p : Four) (hpt : p.1 ∈ A.times) :=
    let ⟨hb,hs,_⟩ := hflow.2 p.1 (Ioo_subset_Icc_self hpt)
    (e.constrained _ hb hs).1.margins p.2
  have hsym (p : Four) (hp : p ∈ A.times ×ˢ (univ : Set Space3)) : (A.metric p).IsSymm :=
    ADM.assemble_symm _ _ _ (isHermitian_iff_isSymm.mp (hmargin p hp.1).1.1)
  have hnon (p : Four) (hp : p ∈ A.times ×ˢ (univ : Set Space3)) : (A.metric p).det ≠ 0 :=
    (hA.margins p hp.1).2.2.ne
  have hn : 0 < N := (hmargin (t,r) ht).2.1
  have huu : metricPair (A.metric (t,r)) (admUnitNormal N V) (admUnitNormal N V) = -1 :=
    admUnitNormal_unit (isHermitian_iff_isSymm.mp (hmargin (t,r) ht).1.1) hn V
  obtain ⟨ε,hε,Z,hZ,h⟩ := exists_future_unit_geodesic (hA.times_open.prod isOpen_univ)
    hsym (fun i j => (hA.metric_smooth i j).of_le (by simp)) hnon (p := (t,r)) ⟨ht, mem_univ _⟩
    (inv_pos.mpr hn) huu
  exact ⟨ε,hε,Z,hZ,fun s hs => ⟨(h s hs).1.1,(h s hs).2⟩⟩

end QG.Scalar.Geometry
