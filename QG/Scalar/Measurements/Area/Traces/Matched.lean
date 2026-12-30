import QG.Scalar.Measurements.Area.Traces.Rays
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingPhysicalRadiusChart
import QG.Canonical.FlatCone

/-! The affine equations, parallel screen and physical vertex slope on one sky. -/

noncomputable section
open Filter Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Area.Sky

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory Fields Geometry.Gauge

variable {g : ℝ → Metric4} {V : Set (ℝ × Four)} {tip : Four} {E : Frame} {r : ℝ}
  {A T : Set ℝ} {U W : ℝ → Rays} {S : Screen} {B : ℝ}

theorem Slab.geodesic (z : Slab g V tip E U W S A T) (hT : IsOpen T)
    (hI : Icc 0 B ⊆ T) {a : ℝ} (ha : a ∈ A) {n : Space3} (hn : n ∈ collar) :
    ScalarModel.Null.geodesic (g a) (U a n) (Icc 0 B) := by
  constructor
  · intro m
    exact (z.ray.of_le (by simp)).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn
      (f := fun t => ((a,n),t)) (fun _ ht => ⟨⟨ha,mem_univ _⟩,hI ht⟩)
  intro t ht i
  have he : deriv (U a n) =ᶠ[𝓝 t] W a n := by
    filter_upwards [hT.mem_nhds (hI ht)] with s hs
    exact (z.evolve a ha n hn s hs).2.1.deriv
  rw [show iteratedDeriv 2 (U a n) = deriv (deriv (U a n)) by
    rw [iteratedDeriv_succ,iteratedDeriv_one], he.deriv_eq,he.self_of_nhds,
    (z.evolve a ha n hn t (hI ht)).2.2.deriv, ← connectionAlong_entries]
  simp only [← coordinate_apply,map_neg,neg_add_cancel]

theorem Slab.metric (z : Slab g V tip E U W S A T) (h : MetricDomain g V) (i j : Index) :
    ContDiffOn ℝ 3 (fun p : (ℝ × Space3) × ℝ => g p.1.1 (U p.1.1 p.1.2 p.2) i j)
      ((A ×ˢ collar) ×ˢ T) :=
  ((h.smooth i j).of_le (by simp)).comp
    (contDiff_fst.fst.contDiffOn.prodMk ((z.ray.of_le (by simp)).mono
      (fun _ hp => ⟨⟨hp.1.1,mem_univ _⟩,hp.2⟩)))
    (fun _ hp => (z.evolve _ hp.1.1 _ hp.1.2 _ hp.2).1)

theorem Slab.ray_regular (z : Slab g V tip E U W S A T) :
    ContDiffOn ℝ 5 (fun p : (ℝ × Space3) × ℝ => U p.1.1 p.1.2 p.2)
      ((A ×ˢ collar) ×ˢ T) :=
  (z.ray.of_le (by simp)).mono fun _ hp => ⟨⟨hp.1.1,mem_univ _⟩,hp.2⟩

theorem buffer {d : ℝ} (hd : 0 < d) : Icc 0 B ⊆ Ioo (-d) (B+d) :=
  fun _ ht => ⟨(neg_lt_zero.mpr hd).trans_le ht.1, ht.2.trans_lt (lt_add_of_pos_right _ hd)⟩

theorem affine_rays (h : MetricDomain g V) (e : Vertex g tip E r) (hB : 0 < B) :
    ∀ᶠ a in 𝓝 (0 : ℝ), ∀ n : Space3, ‖n‖ = 1 →
      geodesic (g a) (rays g tip E a n) (Icc 0 B) := by
  obtain ⟨ε,hε,d,hd,_,z⟩ := slab_exists h e hB
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε) hε] with a ha
  exact fun _ hn => z.geodesic isOpen_Ioo (buffer hd) ha
    (sphere_collar (mem_sphere_zero_iff_norm.mpr hn))

set_option maxHeartbeats 700000 in
theorem matched (h : MetricDomain g V) (e : Vertex g tip E r) :
    Canonical.AreaSource.MatchedSky g tip (rays g tip E) := by
  refine ⟨E,e.id,fun a n t v => screen g tip E a n t v,?_⟩
  intro B hB
  obtain ⟨ε,hε,d,hd,ha,z⟩ := slab_exists h e hB
  let A := Ioo (-ε) ε
  let T := Ioo (-d) (B+d)
  have hA : (0 : ℝ) ∈ A := ⟨neg_lt_zero.mpr hε,hε⟩
  have hT : Icc 0 B ⊆ T := buffer hd
  obtain ⟨δ,hδ,_,_,_,_,_,_,_,_,_,_,_,_,hR,_⟩ :=
    physicalRadius_common_chart tip isOpen_Ioo hA isOpen_ball sphere_collar
      (neg_lt_zero.mpr hd) hB (lt_add_of_pos_right _ hd) z.ray_regular (z.metric h)
      (fun a h₁ n h₂ t h₃ => (z.evolve a h₁ n h₂ t h₃).2.1)
      z.launch (fun _ h₁ => e.gram _ (ha h₁)) h.flat
      (fun n hn t _ => speed_vacuum h e n hn t)
  let J := Ioo (-(min ε δ)) (min ε δ)
  let D := J ×ˢ ({n : Space3 | 0 < ‖n‖} ×ˢ Icc 0 B)
  have hJA : J ⊆ A :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hJδ : J ⊆ Ioo (-δ) δ :=
    Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  let q (p : ℝ × Space3 × ℝ) := ((p.1,p.2.1),p.2.2)
  have hq : ContDiff ℝ ∞ q := (contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd
  have hMap : MapsTo q D ((A ×ˢ (univ : Set Space3)) ×ˢ T) :=
    fun _ hp => ⟨⟨hJA hp.1,mem_univ _⟩,hT hp.2.2⟩
  refine ⟨min ε δ,lt_min hε hδ,?_,?_⟩
  · intro m
    have hS := (z.frame.comp hq.contDiffOn hMap).comp
      (contDiff_fst.contDiffOn (s := D ×ˢ (univ : Set Space3))) (fun _ hp => hp.1)
    exact ⟨(e.smooth.mono (hJA.trans ha)).of_le (by simp),
      (z.ray.comp hq.contDiffOn hMap).of_le (by simp),
      (hS.clm_apply contDiff_snd.contDiffOn).of_le (by simp)⟩
  intro a ha'
  have haA := hJA ha'
  refine ⟨e.time _ (ha haA),e.gram _ (ha haA),?_⟩
  intro n hn
  have hns := mem_sphere_zero_iff_norm.mpr hn
  have hn' := sphere_collar hns
  obtain ⟨htip,hv⟩ := z.launch a haA n hn'
  have hd0 := (z.evolve _ haA _ hn' _ (hT (left_mem_Icc.mpr hB.le))).2.1.hasDerivWithinAt
    (s := Icc 0 B)
  rw [hv] at hd0
  obtain ⟨hr,hr',_⟩ := hR _ (hJδ ha') n hns
  refine ⟨htip,hd0,hr,hr',fun v _ => ⟨z.screen _ haA _ hn' v,?_⟩⟩
  intro t ht i
  have ht' := hT (Ioo_subset_Icc_self ht)
  rw [(z.parallel _ haA _ hn' t ht' v).deriv,
    (z.evolve _ haA _ hn' t ht').2.1.deriv,← connectionAlong_entries]
  simp only [← coordinate_apply,map_neg,neg_add_cancel]

end QG.Scalar.Measurements.Area.Sky
