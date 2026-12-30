import QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitGraphCore

/-! The closed scalar Tomita graph in angular-frequency coordinates. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null Set
open scoped ComplexConjugate ContDiff Topology

namespace QG.Scalar.Laboratory

open private lp_sq graphLp_sq graphDensity_measurable from
  QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitGraphCore

/-- The one-particle scalar covariance measure in the logit representation. -/
def areaMonopoleLogitMeasure (c : Constants) : Measure ℝ :=
  volume.withDensity (fun p => ENNReal.ofReal (areaMonopoleLogitWeight c p))

/-- Frequency reflection and conjugation in the scalar logit representation. -/
def areaMonopoleLogitTomita (v : ℝ → ℂ) (p : ℝ) : ℂ := conj (v (-p))

private theorem density_measurable (c : Constants) :
    Measurable (fun p => ENNReal.ofReal (areaMonopoleLogitWeight c p)) :=
  (areaMonopoleLogitWeight_continuous c).measurable.ennreal_ofReal

private theorem volume_ac (c : Constants) :
    (volume : Measure ℝ) ≪ areaMonopoleLogitMeasure c :=
  withDensity_absolutelyContinuous' (density_measurable c).aemeasurable
    (ae_of_all _ fun p => (ENNReal.ofReal_pos.2 (areaMonopoleLogitWeight_pos c p)).ne')

private theorem volume_ac_graph (c : Constants) :
    (volume : Measure ℝ) ≪ areaMonopoleLogitGraphMeasure c :=
  withDensity_absolutelyContinuous' (graphDensity_measurable c).aemeasurable
    (ae_of_all _ fun p => (ENNReal.ofReal_pos.2 (areaMonopoleLogitGraphWeight_pos c p)).ne')

private theorem measure_ac_volume (c : Constants) :
    areaMonopoleLogitMeasure c ≪ (volume : Measure ℝ) := withDensity_absolutelyContinuous _ _

private theorem graph_ac_volume (c : Constants) :
    areaMonopoleLogitGraphMeasure c ≪ (volume : Measure ℝ) := withDensity_absolutelyContinuous _ _

private theorem tomita_aemeasurable {v : ℝ → ℂ} (hv : AEStronglyMeasurable v volume) :
    AEStronglyMeasurable (areaMonopoleLogitTomita v) volume :=
  Complex.continuous_conj.comp_aestronglyMeasurable
    (hv.comp_measurePreserving (Measure.measurePreserving_neg volume))

private theorem tomita_congr {v u : ℝ → ℂ} (h : v =ᵐ[volume] u) :
    areaMonopoleLogitTomita v =ᵐ[volume] areaMonopoleLogitTomita u := by
  filter_upwards [(Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
    (f := Neg.neg) h] with p hp
  exact congrArg conj hp

private theorem logitMemLp_iff (c : Constants) {v : ℝ → ℂ}
    (hv : AEStronglyMeasurable v volume) :
    MemLp v 2 (areaMonopoleLogitMeasure c) ↔
      Integrable (fun p => areaMonopoleLogitWeight c p * ‖v p‖^2) := by
  rw [memLp_two_iff_integrable_sq_norm (hv.mono_ac (measure_ac_volume c)),
    areaMonopoleLogitMeasure,
    integrable_withDensity_iff_integrable_smul' (density_measurable c) (by simp)]
  simp only [ENNReal.toReal_ofReal (areaMonopoleLogitWeight_pos c _).le, smul_eq_mul]

private theorem graph_iff (c : Constants) {v : ℝ → ℂ}
    (hv : AEStronglyMeasurable v volume) :
    MemLp v 2 (areaMonopoleLogitGraphMeasure c) ↔
      Integrable (fun p => areaMonopoleLogitGraphWeight c p * ‖v p‖^2) := by
  rw [memLp_two_iff_integrable_sq_norm (hv.mono_ac (graph_ac_volume c)),
    areaMonopoleLogitGraphMeasure,
    integrable_withDensity_iff_integrable_smul' (graphDensity_measurable c) (by simp)]
  simp only [ENNReal.toReal_ofReal (areaMonopoleLogitGraphWeight_pos c _).le, smul_eq_mul]

/-- The graph space is exactly the maximal weighted square-integrability domain
of the scalar Tomita operation. -/
theorem areaMonopoleLogitTomita_domain (c : Constants) {v : ℝ → ℂ}
    (hv : AEStronglyMeasurable v volume) :
    MemLp v 2 (areaMonopoleLogitGraphMeasure c) ↔
      MemLp v 2 (areaMonopoleLogitMeasure c) ∧
      MemLp (areaMonopoleLogitTomita v) 2 (areaMonopoleLogitMeasure c) := by
  rw [graph_iff c hv, logitMemLp_iff c hv, logitMemLp_iff c (tomita_aemeasurable hv)]
  simp only [areaMonopoleLogitGraphWeight, areaMonopoleLogitTomita]
  rw [areaMonopoleLogitWeight_graph, areaMonopoleLogitWeight_reflected_domain]

private theorem graph_mem (c : Constants) (v : Lp ℂ 2 (areaMonopoleLogitGraphMeasure c)) :
    MemLp v 2 (areaMonopoleLogitMeasure c) ∧
      MemLp (areaMonopoleLogitTomita v) 2 (areaMonopoleLogitMeasure c) :=
  (areaMonopoleLogitTomita_domain c ((Lp.aestronglyMeasurable v).mono_ac (volume_ac_graph c))).1
    (Lp.memLp v)

/-- A graph-space vector, embedded as its input and Tomita output in the
one-particle scalar Hilbert space. -/
def areaMonopoleLogitTomitaPair (c : Constants) (v : Lp ℂ 2 (areaMonopoleLogitGraphMeasure c)) :
    Lp ℂ 2 (areaMonopoleLogitMeasure c) × Lp ℂ 2 (areaMonopoleLogitMeasure c) :=
  ((graph_mem c v).1.toLp v, (graph_mem c v).2.toLp (areaMonopoleLogitTomita v))

private theorem logitLp_sq (c : Constants) {v : ℝ → ℂ}
    (hv : MemLp v 2 (areaMonopoleLogitMeasure c)) :
    ‖hv.toLp v‖^2 = ∫ p, areaMonopoleLogitWeight c p * ‖v p‖^2 := by
  rw [lp_sq, areaMonopoleLogitMeasure,
    integral_withDensity_eq_integral_toReal_smul (density_measurable c) (by simp)]
  simp only [ENNReal.toReal_ofReal (areaMonopoleLogitWeight_pos c _).le, smul_eq_mul]

/-- The squared graph norm is the sum of the two physical scalar covariance norms. -/
theorem areaMonopoleLogitTomitaPair_norm_sq (c : Constants)
    (v : Lp ℂ 2 (areaMonopoleLogitGraphMeasure c)) :
    ‖v‖^2 = ‖(areaMonopoleLogitTomitaPair c v).1‖^2 +
      ‖(areaMonopoleLogitTomitaPair c v).2‖^2 := by
  have hEq : (Lp.memLp v).toLp v = v := Lp.toLp_coeFn v _
  have hN := graphLp_sq c (Lp.memLp v)
  rw [hEq] at hN
  rw [hN]
  simp only [areaMonopoleLogitTomitaPair, logitLp_sq]
  let g := fun p => areaMonopoleLogitWeight c p * ‖areaMonopoleLogitTomita v p‖^2
  have hv := (Lp.aestronglyMeasurable v).mono_ac (volume_ac_graph c)
  have hg : Integrable g := (logitMemLp_iff c (tomita_aemeasurable hv)).1 (graph_mem c v).2
  have hi := (logitMemLp_iff c hv).1 (graph_mem c v).1
  have hg' := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
    (Homeomorph.neg ℝ).measurableEmbedding).2 hg
  have heq : g ∘ Neg.neg = (fun p => areaMonopoleLogitWeight c (-p) * ‖v p‖^2) := by
    funext p
    simp [g, areaMonopoleLogitTomita]
  have hI := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding g
  simp_rw [areaMonopoleLogitGraphWeight, add_mul]
  rw [integral_add hi (heq ▸ hg')]
  rw [← heq]
  exact congrArg (fun E : ℝ => (∫ p, areaMonopoleLogitWeight c p * ‖v p‖^2) + E) hI

private theorem pair_sub (c : Constants) (v u : Lp ℂ 2 (areaMonopoleLogitGraphMeasure c)) :
    areaMonopoleLogitTomitaPair c (v - u) =
      areaMonopoleLogitTomitaPair c v - areaMonopoleLogitTomitaPair c u := by
  have h : (⇑(v - u) : ℝ → ℂ) =ᵐ[areaMonopoleLogitGraphMeasure c]
      (fun p => v p - u p) := Lp.coeFn_sub v u
  ext1
  · simp only [areaMonopoleLogitTomitaPair, Prod.fst_sub]
    rw [← MemLp.toLp_sub]
    apply MemLp.toLp_congr
    exact (measure_ac_volume c).ae_eq ((volume_ac_graph c).ae_eq h)
  · simp only [areaMonopoleLogitTomitaPair, Prod.snd_sub]
    rw [← MemLp.toLp_sub]
    apply MemLp.toLp_congr
    refine ((measure_ac_volume c).ae_eq (tomita_congr ((volume_ac_graph c).ae_eq h))).trans ?_
    exact ae_of_all _ fun p => map_sub conj _ _

private theorem pair_dist_sq (c : Constants) (v u : Lp ℂ 2 (areaMonopoleLogitGraphMeasure c)) :
    dist v u ^ 2 = dist (areaMonopoleLogitTomitaPair c v).1 (areaMonopoleLogitTomitaPair c u).1 ^ 2 +
      dist (areaMonopoleLogitTomitaPair c v).2 (areaMonopoleLogitTomitaPair c u).2 ^ 2 := by
  simp only [dist_eq_norm]
  rw [areaMonopoleLogitTomitaPair_norm_sq c (v - u), pair_sub]
  rfl

private theorem pair_lipschitz (c : Constants) : LipschitzWith 1 (areaMonopoleLogitTomitaPair c) := by
  refine LipschitzWith.of_dist_le_mul fun v u => ?_
  rw [NNReal.coe_one, one_mul, Prod.dist_eq, max_le_iff]
  have h := pair_dist_sq c v u
  constructor <;> nlinarith [dist_nonneg (x := v) (y := u),
    dist_nonneg (x := (areaMonopoleLogitTomitaPair c v).1)
      (y := (areaMonopoleLogitTomitaPair c u).1),
    dist_nonneg (x := (areaMonopoleLogitTomitaPair c v).2)
      (y := (areaMonopoleLogitTomitaPair c u).2)]

private theorem pair_antilipschitz (c : Constants) : AntilipschitzWith 2 (areaMonopoleLogitTomitaPair c) := by
  refine antilipschitzWith_iff_le_mul_dist.2 fun v u => ?_
  rw [NNReal.coe_ofNat, Prod.dist_eq]
  let a := dist (areaMonopoleLogitTomitaPair c v).1 (areaMonopoleLogitTomitaPair c u).1
  let b := dist (areaMonopoleLogitTomitaPair c v).2 (areaMonopoleLogitTomitaPair c u).2
  change dist v u ≤ 2 * max a b
  have ha : 0 ≤ a := dist_nonneg
  have hb : 0 ≤ b := dist_nonneg
  have hm : 0 ≤ max a b := ha.trans (le_max_left _ _)
  have h₁ := pow_le_pow_left₀ ha (le_max_left a b) 2
  have h₂ := pow_le_pow_left₀ hb (le_max_right a b) 2
  have h : dist v u ^ 2 = a^2 + b^2 := pair_dist_sq c v u
  nlinarith [dist_nonneg (x := v) (y := u), sq_nonneg (max a b)]

/-- The maximal scalar frequency graph is closed in the product of covariance spaces. -/
theorem areaMonopoleLogitTomitaPair_isClosed (c : Constants) :
    IsClosed (range (areaMonopoleLogitTomitaPair c)) :=
  (pair_antilipschitz c).isClosed_range (pair_lipschitz c).uniformContinuous

/-- The scalar frequency graph is the closure of the graph on the complex span
of the original real smooth compact logit profiles. -/
theorem areaMonopoleLogitTomita_graph_closure (c : Constants) :
    closure (areaMonopoleLogitTomitaPair c '' {v |
      ∃ f g : ℝ → ℝ, HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧
        HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧
        v =ᵐ[areaMonopoleLogitGraphMeasure c] (fun p => transform1 f p + Complex.I * transform1 g p)}) =
        range (areaMonopoleLogitTomitaPair c) := by
  refine Subset.antisymm (closure_minimal (image_subset_range _ _) (areaMonopoleLogitTomitaPair_isClosed c)) ?_
  rw [← image_univ, ← (areaMonopoleLogitGraphCore_realPair_dense c).closure_eq]
  exact image_closure_subset_closure_image (pair_lipschitz c).continuous

private theorem first_ae (c : Constants) (u : Lp ℂ 2 (areaMonopoleLogitGraphMeasure c)) :
    (⇑(areaMonopoleLogitTomitaPair c u).1 : ℝ → ℂ) =ᵐ[volume] u :=
  (volume_ac c).ae_eq ((graph_mem c u).1.coeFn_toLp)

private theorem second_ae (c : Constants) (u : Lp ℂ 2 (areaMonopoleLogitGraphMeasure c)) :
    (⇑(areaMonopoleLogitTomitaPair c u).2 : ℝ → ℂ) =ᵐ[volume] areaMonopoleLogitTomita u :=
  (volume_ac c).ae_eq ((graph_mem c u).2.coeFn_toLp)

/-- The maximal closed graph is the actual graph of reflection and conjugation
on the ordinary scalar covariance Hilbert space. -/
theorem areaMonopoleLogitTomitaPair_mem_range_iff (c : Constants)
    (u v : Lp ℂ 2 (areaMonopoleLogitMeasure c)) :
    (u, v) ∈ range (areaMonopoleLogitTomitaPair c) ↔
      v =ᵐ[volume] areaMonopoleLogitTomita u := by
  constructor
  · rintro ⟨z, hz⟩
    have h₁ := congrArg Prod.fst hz
    have h₂ := congrArg Prod.snd hz
    dsimp only at h₁ h₂
    rw [← h₁, ← h₂]
    exact (second_ae c z).trans (tomita_congr (first_ae c z).symm)
  · intro h
    have hu := (Lp.aestronglyMeasurable u).mono_ac (volume_ac c)
    have hR : MemLp (areaMonopoleLogitTomita u) 2 (areaMonopoleLogitMeasure c) :=
      (Lp.memLp v).ae_eq ((measure_ac_volume c).ae_eq h)
    have hG := (areaMonopoleLogitTomita_domain c hu).2 ⟨Lp.memLp u, hR⟩
    let z := hG.toLp u
    have hz : (⇑z : ℝ → ℂ) =ᵐ[volume] u := (volume_ac_graph c).ae_eq hG.coeFn_toLp
    refine ⟨z, Prod.ext (Lp.ext ?_) (Lp.ext ?_)⟩
    · exact (measure_ac_volume c).ae_eq ((first_ae c z).trans hz)
    · exact (measure_ac_volume c).ae_eq ((second_ae c z).trans ((tomita_congr hz).trans h.symm))

instance (c : Constants) : IsFiniteMeasureOnCompacts (areaMonopoleLogitMeasure c) where
  lt_top_of_isCompact := by
    intro K hK
    rw [areaMonopoleLogitMeasure, withDensity_apply _ hK.measurableSet]
    exact setLIntegral_lt_top_of_isCompact hK.measure_lt_top.ne hK
      (continuous_real_toNNReal.comp (areaMonopoleLogitWeight_continuous c))

private theorem first_dense (c : Constants) : DenseRange fun z => (areaMonopoleLogitTomitaPair c z).1 := by
  have hd : Dense {v : Lp ℂ 2 (areaMonopoleLogitMeasure c) |
      ∃ g : ℝ → ℂ, v =ᵐ[areaMonopoleLogitMeasure c] g ∧ HasCompactSupport g ∧ ContDiff ℝ ∞ g} :=
    Lp.dense_hasCompactSupport_contDiff ENNReal.ofNat_ne_top
  refine hd.mono ?_
  intro v hv
  obtain ⟨g, hvg, hg, hgs⟩ := hv
  have hG : MemLp g 2 (areaMonopoleLogitGraphMeasure c) :=
    hgs.continuous.memLp_of_hasCompactSupport hg
  let z := hG.toLp g
  have hz : (⇑z : ℝ → ℂ) =ᵐ[volume] g := (volume_ac_graph c).ae_eq hG.coeFn_toLp
  refine ⟨z, Lp.ext ?_⟩
  exact ((measure_ac_volume c).ae_eq ((first_ae c z).trans hz)).trans hvg.symm

/-- The original complex span is dense in the ordinary scalar covariance space,
as well as in the stronger graph space. -/
theorem areaMonopoleLogitCore_realPair_dense (c : Constants) :
    Dense {v : Lp ℂ 2 (areaMonopoleLogitMeasure c) |
      ∃ f g : ℝ → ℝ, HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧
        HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧
        v =ᵐ[areaMonopoleLogitMeasure c] (fun p => transform1 f p + Complex.I * transform1 g p)} := by
  let s : Set (Lp ℂ 2 (areaMonopoleLogitGraphMeasure c)) := {v |
      ∃ f g : ℝ → ℝ, HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧
        HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧
        v =ᵐ[areaMonopoleLogitGraphMeasure c] (fun p => transform1 f p + Complex.I * transform1 g p)}
  have hd : Dense s := areaMonopoleLogitGraphCore_realPair_dense c
  let F := fun z => (areaMonopoleLogitTomitaPair c z).1
  have hc : Continuous F := continuous_fst.comp (pair_lipschitz c).continuous
  have hd' : Dense (F '' s) := by
    intro u
    refine closure_minimal (s := range F) (t := closure (F '' s)) ?_ isClosed_closure (first_dense c u)
    rw [← image_univ, ← hd.closure_eq]
    exact image_closure_subset_closure_image hc
  refine hd'.mono ?_
  rintro _ ⟨z, ⟨f, g, hf, hfs, hg, hgs, hz⟩, rfl⟩
  refine ⟨f, g, hf, hfs, hg, hgs, (measure_ac_volume c).ae_eq ?_⟩
  exact (first_ae c z).trans ((volume_ac_graph c).ae_eq hz)

private theorem transform1_reflect_conj {f : ℝ → ℝ} (hf : Integrable f) (p : ℝ) :
    conj (transform1 f (-p)) = transform1 f p := by
  have h := areaMonopoleLogitTransform_conj (fun x => (f x : ℂ)) p
  simpa only [Complex.conj_ofReal, areaMonopoleLogitTransform_ofReal hf] using h.symm

/-- On the original complex span, the scalar Tomita graph sends the real
test pair (f+ig) to (f-ig). -/
theorem areaMonopoleLogitTomita_realPair {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    areaMonopoleLogitTomita (fun p => transform1 f p + Complex.I * transform1 g p) =
      (fun p => transform1 f p - Complex.I * transform1 g p) := by
  funext p
  simp only [areaMonopoleLogitTomita, map_add, map_mul, transform1_reflect_conj hf,
    transform1_reflect_conj hg, Complex.conj_I, neg_mul, sub_eq_add_neg]

end QG.Scalar.Laboratory
