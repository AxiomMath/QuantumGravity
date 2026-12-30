import QG.Scalar.Measurements.Area.Traces.Matched
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingCanonicalBackground

/-! The matched ray on the actual canonical flow. The spacetime domain
uses every finite date, with a locally chosen signed amplitude collar. -/

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Area.Sky

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Geometry
open private vacuum_metric_of_ae from QG.Scalar.Measurements.Area.VacuumArea

variable {c : Constants} {x : Realized c} (e : Canonical.Background x) {y : Amp}

def metric (y : Amp) (a : ℝ) := metricPath c e.lift (e.flow (a • y))
def scalar (y : Amp) (a : ℝ) := scalarPath (e.flow (a • y))

private def regular (y : Amp) (p : ℝ × Four) : Prop :=
  (∀ i j, ContDiffAt ℝ ∞ (fun q : ℝ × Four => metric e y q.1 q.2 i j) p) ∧
    (metric e y p.1 p.2).IsSymm ∧ (metric e y p.1 p.2).det ≠ 0 ∧
    fieldEq c (metric e y p.1) (scalar e y p.1) p.2 = 0 ∧
    DifferentiableAt ℝ (scalar e y p.1) p.2

set_option maxHeartbeats 550000 in
private theorem regular_near (hy : SmoothEnergy y) (q : Four) :
    ∀ᶠ p in 𝓝 ((0 : ℝ),q), regular e y p := by
  let M := |q.1| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let δ := min e.small (e.time / M)
  have hd : 0 < δ := lt_min e.positive.2.1 (div_pos e.positive.2.2.1 hM)
  have hδ : δ ∈ Ioc 0 e.small := ⟨hd,min_le_left _ _⟩
  have hLong : M ≤ e.time / δ := by
    rw [le_div_iff₀ hd,mul_comm]
    exact (le_div_iff₀ hM).mp (min_le_right _ _)
  obtain ⟨A,hA,hZero,hMetric⟩ := canonical_ray_metric_contDiffOn e hy hM
  let D := {p : ℝ × Four | p.1 ∈ A ∧ p.2.1 ∈ Ioo (-M) M}
  have hD : IsOpen D := (hA.preimage continuous_fst).inter
    (isOpen_Ioo.preimage continuous_snd.fst)
  have hq : ((0 : ℝ),q) ∈ D := ⟨hZero,abs_lt.mp (lt_add_of_pos_right _ zero_lt_one)⟩
  have hsmall : ∀ᶠ p in 𝓝 ((0 : ℝ),q), |p.1| * xNorm 6 y < δ :=
    (continuous_fst.abs.mul continuous_const).continuousAt.eventually_lt continuousAt_const
      (by simpa using hd)
  filter_upwards [hD.mem_nhds hq,hsmall] with p hp hscale
  have hscaled : SmoothEnergy (p.1 • y) := fun m => x_smul p.1 (hy m)
  have hs : xNorm 6 (p.1 • y) ≤ δ := by rw [xNorm_smul p.1 (hy 6)]; exact hscale.le
  have ht : |p.2.1| ≤ e.time / δ := ((abs_lt.mpr hp.2).le.trans hLong)
  have ht' := abs_le.mp ht
  obtain ⟨hSol,_,hEq⟩ := e.evolution _ δ hscaled hs hδ
  obtain ⟨hBall,hSmooth,_⟩ := hSol.2 p.2.1 ht'
  have hMargins := (e.constrained _ hBall hSmooth).1.margins p.2.2
  obtain ⟨D',hD',hDates,hS⟩ := (e.regularSlices _ δ hscaled hs hδ).smooth
  refine ⟨fun i j => (hMetric i j).contDiffAt (hD.mem_nhds hp),
    ADM.assemble_symm _ _ _ (Matrix.isHermitian_iff_isSymm.mp hMargins.1.1),
    ?_,(hEq p.2.1 ht).2.2.2 p.2.2,?_⟩
  · simpa only [metric,metricPath,Pi.zero_apply,add_zero] using hMargins.2.2.2.ne
  · exact (hS.scalar.contDiffAt ((hD'.prod isOpen_univ).mem_nhds
      ⟨hDates ht',mem_univ _⟩)).differentiableAt (by simp)

theorem evolution_domain (hy : SmoothEnergy y) :
    ∃ V, MetricDomain (metric e y) V ∧
      ∀ p ∈ V, fieldEq c (metric e y p.1) (scalar e y p.1) p.2 = 0 ∧
        DifferentiableAt ℝ (scalar e y p.1) p.2 := by
  let D := {p | regular e y p}
  have h (p : ℝ × Four) (hp : p ∈ interior D) : regular e y p := (show interior D ⊆ D from interior_subset) hp
  exact ⟨interior D,⟨vacuum_metric_of_ae e (by rw [zero_smul]),isOpen_interior,
    fun q => mem_interior_iff_mem_nhds.mpr (regular_near e hy q),
    fun i j p hp => ((h p hp).1 i j).contDiffWithinAt,
    fun p hp => (h p hp).2.1,fun p hp => (h p hp).2.2.1⟩,
    fun p hp => (h p hp).2.2.2⟩

theorem scaled_inBall (hy : SmoothEnergy y) :
    ∀ᶠ a : ℝ in 𝓝 0, inBall e.radius (a • y) := by
  have h : ∀ᶠ a : ℝ in 𝓝 0, |a| * xNorm 2 y < e.radius :=
    (continuous_id'.abs.mul continuous_const).continuousAt.eventually_lt continuousAt_const
      (by simpa using e.positive.1)
  filter_upwards [h] with a ha
  exact ⟨x_smul a (hy 2),by rw [xNorm_smul a (hy 2)]; exact ha⟩

/-- All clauses of a weak bundle except the individual trace equalities. -/
def Geometric (y : Amp) (tip : Four) (U : ℝ → Rays) : Prop :=
  (∀ n t, U 0 n t = tip + t • ((-1,n) : Four)) ∧
    Canonical.AreaSource.MatchedSky (metric e y) tip U ∧
    ∀ B > (0 : ℝ), ∀ᶠ a in 𝓝 (0 : ℝ), inBall e.radius (a • y) ∧
      coneCondition c (metric e y a) (scalar e y a) tip B (U a)

set_option maxHeartbeats 650000 in
theorem geometric_rays (hy : SmoothEnergy y) {tip : Four} {E : Frame} {r : ℝ}
    (hE : Vertex (metric e y) tip E r) :
    Geometric e y tip (rays (metric e y) tip E) := by
  obtain ⟨V,h,hF⟩ := evolution_domain e hy
  let U := rays (metric e y) tip E
  have h0 := rays_vacuum h hE
  have hSky := matched h hE
  refine ⟨h0,hSky,fun B hB => ?_⟩
  have hge : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ n ∈ sphere (0 : Space3) 1,
      geodesic (metric e y a) (U a n) (Icc 0 (B+1)) :=
    (affine_rays h hE (add_pos hB zero_lt_one)).mono fun _ ha n hn =>
      ha n (mem_sphere_zero_iff_norm.mp hn)
  obtain ⟨F⟩ := matchedSky_physicalFocusing_of_signedFields hSky h0 hB
    (lt_add_of_pos_right _ zero_lt_one) hge h.domain (fun i j => (h.smooth i j).of_le (by simp))
    h.symm h.det hF h.flat (fun _ _ _ _ => h.zero _)
  obtain ⟨_,_,_,_,_,hR,_⟩ := F.geometry
  obtain ⟨ε,hε,d,hd,he,z⟩ := slab_exists h hE hB
  filter_upwards [scaled_inBall e hy,Ioo_mem_nhds (neg_lt_zero.mpr hε) hε,
    Ioo_mem_nhds (neg_lt_zero.mpr F.amplitudeHalfWidth_pos) F.amplitudeHalfWidth_pos]
      with a hBall ha ha'
  refine ⟨hBall,(E a).toLinearMap, hE.gram a (he ha), ?_, ?_, ?_⟩
  · obtain ⟨ν,hν,hv⟩ := hE.time a (he ha)
    change 0 < (E a (1,0)).1
    rw [hv]
    simpa using hν
  · intro m
    let φ (p : Space3 × ℝ) := ((a,p.1),p.2)
    have hφ : ContDiff ℝ m φ := (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
    exact ((z.ray.of_le (by simp)).comp hφ.contDiffOn)
      (fun _ hp => ⟨⟨ha,mem_univ _⟩,buffer hd hp.2⟩)
  intro n hn
  have hs := mem_sphere_zero_iff_norm.mpr hn
  have hn' := sphere_collar hs
  obtain ⟨ht,hv⟩ := z.launch a ha n hn'
  have hDer := (z.evolve _ ha _ hn' _ (buffer (B := B) hd (left_mem_Icc.mpr hB.le))).2.1
  refine ⟨ht,hDer.deriv.trans hv,z.geodesic isOpen_Ioo (buffer hd) ha hn',?_⟩
  intro t ht'
  obtain ⟨hp,heq⟩ := (hR _ ha' n hs).2.2.2.2.2.2.2 t ht'
  exact ⟨Real.sqrt_pos.mp hp,heq⟩

/-- Select one launch frame from the metric germ, before specifying
a stop, an observation angle or a harmonic. -/
def observer (g : ℝ → Metric4) (tip : Four) : Frame :=
  Classical.epsilon (fun E => ∃ r, Vertex g tip E r)

theorem observer_vertex {g : ℝ → Metric4} {V : Set (ℝ × Four)} (h : MetricDomain g V)
    (tip : Four) : ∃ r, Vertex g tip (observer g tip) r :=
  Classical.epsilon_spec (h.vertex tip)

def bundle (y : Amp) (tip : Four) := rays (metric e y) tip (observer (metric e y) tip)

theorem geometric_bundle (hy : SmoothEnergy y) (tip : Four) :
    Geometric e y tip (bundle e y tip) := by
  obtain ⟨_,h,_⟩ := evolution_domain e hy
  obtain ⟨_,hE⟩ := observer_vertex h tip
  exact geometric_rays e hy hE

end QG.Scalar.Measurements.Area.Sky
