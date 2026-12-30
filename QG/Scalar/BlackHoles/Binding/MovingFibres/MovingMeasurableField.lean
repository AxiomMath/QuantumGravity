import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingGraphRead
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! Extend the joint read from dense coefficient inputs to Bochner sections. -/

noncomputable section

open Filter Set MeasureTheory TopologicalSpace QG.ScalarModel
open scoped Classical ENNReal Topology

namespace QG.Scalar.Binding.MovingMeasurableField

open HardFibreProduct
open private fibreGraphKernel measurable_fibreGraphKernel from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingGraphRead
open private memLp_two_iff from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceFubini
open private enorm_Lp_sq from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle

private abbrev Base := ℝ × Space3

variable {c : Constants} {n : ℕ} [NeZero n] (H : HardFibreDensity.Patch c n)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A graph-almost-everywhere statement restricts to almost every fibre. -/
theorem ae_fibre_of_ae_field {P : Base × OrderedOccupation n → Prop}
    (h : ∀ᵐ ze ∂fieldMeasure H, P ze) :
    ∀ᵐ z : Base ∂volume, ∀ᵐ e ∂fibreMeasure H z, P (z,e) := by
  filter_upwards [Measure.ae_ae_of_ae_bind (measurable_fibreGraphKernel H).aemeasurable h] with z hz
  have hm : Measurable (fun e : OrderedOccupation n => (z,e)) :=
    measurable_const.prodMk measurable_id
  exact ae_of_ae_map hm.aemeasurable hz

variable (K : ∀ z : Base, E →L[ℂ] Lp ℂ 2 (fibreMeasure H z))

/-- Equality here is between the actual joint representative on a slice and the
coefficient read in that slice's (L^2) class. -/
def Reads (u : Base → E) (g : Base × OrderedOccupation n → ℂ) : Prop :=
  ∀ᵐ z : Base ∂volume, (fun e => g (z,e)) =ᵐ[fibreMeasure H z] K z (u z)

private theorem reads_normSq {u : Base → E} {g : Base × OrderedOccupation n → ℂ}
    (hg : Measurable g) (h : Reads H K u g) :
    (∫⁻ ze, ‖g ze‖ₑ ^ (2 : ℕ) ∂fieldMeasure H) = ∫⁻ z : Base, ‖K z (u z)‖ₑ ^ (2 : ℕ) := by
  rw [fieldMeasure_lintegral H (hg.enorm.pow_const _)]
  apply lintegral_congr_ae
  filter_upwards [h] with z hz
  calc
    _ = ∫⁻ e, ‖K z (u z) e‖ₑ ^ (2 : ℕ) ∂fibreMeasure H z :=
      lintegral_congr_ae (hz.mono fun _ he => congrArg (fun w : ℂ => ‖w‖ₑ ^ (2 : ℕ)) he)
    _ = _ := (enorm_Lp_sq (K z (u z))).symm

private theorem normSq_le (hK : ∀ z, ‖K z‖ ≤ 1) (u : Base → E) :
    (∫⁻ z : Base, ‖K z (u z)‖ₑ ^ (2 : ℕ)) ≤ ∫⁻ z : Base, ‖u z‖ₑ ^ (2 : ℕ) := by
  apply lintegral_mono
  intro z
  change ‖K z (u z)‖ₑ ^ (2 : ℕ) ≤ ‖u z‖ₑ ^ (2 : ℕ)
  gcongr
  rw [← ofReal_norm, ← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  calc
    ‖K z (u z)‖ ≤ ‖K z‖ * ‖u z‖ := (K z).le_opNorm _
    _ ≤ 1 * ‖u z‖ := mul_le_mul_of_nonneg_right (hK z) (norm_nonneg _)
    _ = ‖u z‖ := one_mul _

private theorem reads_toLp {u : Base → E} {g : Base × OrderedOccupation n → ℂ}
    {hg : MemLp g 2 (fieldMeasure H)} (h : Reads H K u g) :
    Reads H K u (hg.toLp g) := by
  have hs := ae_fibre_of_ae_field H (P := fun ze => hg.toLp g ze = g ze) hg.coeFn_toLp
  filter_upwards [hs, h] with z hz hw
  exact Filter.EventuallyEq.trans hz hw

private theorem reads_memLp (hK : ∀ z, ‖K z‖ ≤ 1)
    {u : Lp E 2 (volume : Measure Base)} {g : Base × OrderedOccupation n → ℂ}
    (hg : Measurable g) (h : Reads H K u g) : MemLp g 2 (fieldMeasure H) := by
  apply (memLp_two_iff hg.aestronglyMeasurable).mpr
  rw [reads_normSq H K hg h]
  apply (normSq_le H K hK u).trans_lt
  rw [← enorm_Lp_sq]
  finiteness

/-- The graph norm is bounded by the Bochner norm when the local reads are contractions. -/
theorem norm_le_of_reads (hK : ∀ z, ‖K z‖ ≤ 1) {u : Lp E 2 (volume : Measure Base)}
    {g : Lp ℂ 2 (fieldMeasure H)} (h : Reads H K u g) : ‖g‖ ≤ ‖u‖ := by
  have hs : ‖g‖ₑ ^ (2 : ℕ) ≤ ‖u‖ₑ ^ (2 : ℕ) := by
    rw [enorm_Lp_sq g, reads_normSq H K (Lp.stronglyMeasurable g).measurable h, enorm_Lp_sq u]
    exact normSq_le H K hK u
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [ENNReal.toReal_pow, toReal_enorm] using ENNReal.toReal_mono (by finiteness) hs

/-- The graph norm is exact whenever the local reads preserve the input norm almost everywhere. -/
theorem norm_eq_of_reads {u : Lp E 2 (volume : Measure Base)}
    {g : Lp ℂ 2 (fieldMeasure H)} (h : Reads H K u g)
    (hKu : ∀ᵐ z : Base ∂volume, ‖K z (u z)‖ = ‖u z‖) : ‖g‖ = ‖u‖ := by
  have hs : ‖g‖ₑ ^ (2 : ℕ) = ‖u‖ₑ ^ (2 : ℕ) := by
    rw [enorm_Lp_sq g, reads_normSq H K (Lp.stronglyMeasurable g).measurable h, enorm_Lp_sq u]
    apply lintegral_congr_ae
    filter_upwards [hKu] with z hz
    rw [← ofReal_norm, ← ofReal_norm, hz]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by simpa only [ENNReal.toReal_pow, toReal_enorm] using congrArg ENNReal.toReal hs)

private theorem reads_sub {u v : Lp E 2 (volume : Measure Base)}
    {g f : Lp ℂ 2 (fieldMeasure H)} (hg : Reads H K u g) (hf : Reads H K v f) :
    Reads H K (u - v : Lp E 2 (volume : Measure Base)) (g - f : Lp ℂ 2 (fieldMeasure H)) := by
  filter_upwards [hg, hf, Lp.coeFn_sub u v, ae_fibre_of_ae_field H (Lp.coeFn_sub g f)] with z hz hw hv hd
  have he := Lp.coeFn_sub (K z (u z)) (K z (v z))
  filter_upwards [hz, hw, hd, he] with e hz' hw' hd' he'
  rw [hd', Pi.sub_apply, hv, Pi.sub_apply, map_sub, he', Pi.sub_apply, hz', hw']

private theorem dist_le_of_reads (hK : ∀ z, ‖K z‖ ≤ 1) {u v : Lp E 2 (volume : Measure Base)}
    {g f : Lp ℂ 2 (fieldMeasure H)} (hg : Reads H K u g) (hf : Reads H K v f) :
    dist g f ≤ dist u v := by
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_le_of_reads H K hK (reads_sub H K hg hf)

private theorem simple_read {S : Set E}
    (R : S → Base × OrderedOccupation n → ℂ) (hR : ∀ v, Measurable (R v))
    (hRK : ∀ v : S, Reads H K (fun _ => (v : E)) (R v))
    (a : SimpleFunc Base E) (ha : ∀ z, a z ∈ S) :
    ∃ g : Base × OrderedOccupation n → ℂ, Measurable g ∧ Reads H K a g := by
  let R' (v : E) (ze : Base × OrderedOccupation n) : ℂ :=
    if h : v ∈ S then R ⟨v,h⟩ ze else 0
  have hR' (v : E) : Measurable (R' v) := by
    by_cases hv : v ∈ S
    · simpa only [R', dite_eq_left hv] using hR ⟨v,hv⟩
    · simp only [R', dite_eq_right hv]
      exact measurable_const
  refine ⟨fun ze => R' (a ze.1) ze, a.comp Prod.fst measurable_fst |>.measurable_bind R' hR', ?_⟩
  have hAll : ∀ᵐ z : Base ∂volume, ∀ v ∈ (↑a.range : Set E), ∀ hv : v ∈ S,
      (fun e => R ⟨v,hv⟩ (z,e)) =ᵐ[fibreMeasure H z] K z v := by
    apply (ae_ball_iff a.range.finite_toSet.countable).mpr
    intro v _
    by_cases hv : v ∈ S
    · exact (hRK ⟨v,hv⟩).mono fun _ hh _ => hh
    · exact ae_of_all _ fun _ h => (hv h).elim
  filter_upwards [hAll] with z hz
  simpa only [R', dite_eq_left (ha z)] using hz (a z) (a.mem_range_self z) (ha z)

/-- Extend a locally contractive read from a separable set containing zero
whose closure contains the values of the input. -/
theorem exists_read_on (hK : ∀ z, ‖K z‖ ≤ 1) (S : Set E) [SeparableSpace S] (h0 : (0 : E) ∈ S)
    (R : S → Base × OrderedOccupation n → ℂ) (hR : ∀ v, Measurable (R v))
    (hRK : ∀ v : S, Reads H K (fun _ => (v : E)) (R v))
    (u : Lp E 2 (volume : Measure Base)) (hS : ∀ z : Base, u z ∈ closure S) :
    ∃ g : Lp ℂ 2 (fieldMeasure H), Measurable g ∧ Reads H K u g ∧ ‖g‖ ≤ ‖u‖ := by
  borelize E
  have hu := (Lp.stronglyMeasurable u).measurable
  let a j := SimpleFunc.approxOn u hu S 0 h0 j
  have ha (j : ℕ) (z : Base) : a j z ∈ S := SimpleFunc.approxOn_mem hu h0 j z
  have haLp (j : ℕ) : MemLp (a j) 2 (volume : Measure Base) :=
    SimpleFunc.memLp_approxOn hu (Lp.memLp u) h0 MemLp.zero j
  let U j := (haLp j).toLp (a j)
  have hUae (j : ℕ) : U j =ᵐ[(volume : Measure Base)] a j := (haLp j).coeFn_toLp
  have hU : Tendsto U atTop (𝓝 u) := by
    have ht := SimpleFunc.tendsto_approxOn_Lp_eLpNorm hu h0
      (show (2 : ℝ≥0∞) ≠ ∞ by simp) (μ := (volume : Measure Base))
      (ae_of_all _ hS) (by simpa using (Lp.eLpNorm_ne_top u).lt_top)
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun j => (a j : Base → E))
      haLp u (Lp.memLp u)).mpr ht
    simpa only [Lp.toLp_coeFn] using h
  choose G hG hGa using fun j => simple_read H K R hR hRK (a j) (ha j)
  have hGU (j : ℕ) : Reads H K (U j) (G j) := by
    filter_upwards [hUae j, hGa j] with z hz hw
    rw [hz]
    exact hw
  have hGLp (j : ℕ) : MemLp (G j) 2 (fieldMeasure H) :=
    reads_memLp H K hK (hG j) (hGU j)
  let V j := (hGLp j).toLp (G j)
  have hV (j : ℕ) : Reads H K (U j) (V j) := reads_toLp H K (hGU j)
  have hVa (j : ℕ) : Reads H K (a j) (V j) := by
    filter_upwards [hUae j, hV j] with z hz hw
    simpa only [hz] using hw
  have hdist (i j : ℕ) : dist (V i) (V j) ≤ dist (U i) (U j) :=
    dist_le_of_reads H K hK (hV i) (hV j)
  have hC : CauchySeq V := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (cauchySeq_iff_tendsto_dist_atTop_0.mp hU.cauchySeq) (fun _ => dist_nonneg)
      (fun ij => hdist ij.1 ij.2)
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hC
  obtain ⟨φ, hφ, hgφ⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  have hgRead : Reads H K u g := by
    filter_upwards [ae_fibre_of_ae_field H hgφ, ae_all_iff.mpr hVa] with z hz hza
    have hPoint : Tendsto (fun j => a j z) atTop (𝓝 (u z)) :=
      SimpleFunc.tendsto_approxOn hu h0 (hS z)
    have hLocal : Tendsto (fun j => K z (a (φ j) z)) atTop (𝓝 (K z (u z))) :=
      ((K z).continuous.tendsto (u z)).comp (hPoint.comp hφ.tendsto_atTop)
    obtain ⟨ψ, hψ, hψlim⟩ := (tendstoInMeasure_of_tendsto_Lp hLocal).exists_seq_tendsto_ae
    filter_upwards [hz, hψlim, ae_all_iff.mpr fun j => hza (φ (ψ j))] with e he hk heq
    have he' := he.comp hψ.tendsto_atTop
    have hk' : Tendsto (fun j => V (φ (ψ j)) (z,e)) atTop (𝓝 (K z (u z) e)) := by
      simpa only [Function.comp_apply, heq] using hk
    exact tendsto_nhds_unique he' hk'
  exact ⟨g, (Lp.stronglyMeasurable g).measurable, hgRead, norm_le_of_reads H K hK hgRead⟩

omit [NormedSpace ℂ E] in
private theorem countable_approximation_set {S : Set E} (hS : Dense S) (h0 : (0 : E) ∈ S)
    {u : Base → E} (hu : StronglyMeasurable u) :
    ∃ T : Set E, T ⊆ S ∧ T.Countable ∧ (0 : E) ∈ T ∧ ∀ z, u z ∈ closure T := by
  have hd (j : ℕ) (v : E) : ∃ w ∈ S, dist w v < (1 / 2 : ℝ) ^ j := by
    obtain ⟨w, hw, hdist⟩ := Metric.mem_closure_iff.mp (hS v) ((1 / 2 : ℝ) ^ j) (by positivity)
    exact ⟨w, hw, dist_comm v w ▸ hdist⟩
  choose w hw hdist using hd
  let a j := (hu.approx j).map (w j)
  let T := (⋃ j : ℕ, Set.range (a j)) ∪ ({0} : Set E)
  have hT : T ⊆ S := by
    apply union_subset
    · apply iUnion_subset
      intro j
      rintro _ ⟨z, rfl⟩
      exact hw j (hu.approx j z)
    · exact singleton_subset_iff.mpr h0
  have hc : T.Countable :=
    (countable_iUnion fun j => (a j).finite_range.countable).union (countable_singleton _)
  refine ⟨T, hT, hc, by simp [T], fun z => ?_⟩
  have ht : Tendsto (fun j => a j z) atTop (𝓝 (u z)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hp : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hsum := hp.add (tendsto_iff_dist_tendsto_zero.mp (hu.tendsto_approx z))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa only [zero_add] using hsum)
      (fun _ => dist_nonneg)
    intro j
    exact (dist_triangle (a j z) (hu.approx j z) (u z)).trans
      (add_le_add (hdist j (hu.approx j z)).le le_rfl)
  apply isClosed_closure.mem_of_tendsto ht
  exact Eventually.of_forall fun j =>
    subset_closure (Or.inl (mem_iUnion.mpr ⟨j, ⟨z, rfl⟩⟩) : a j z ∈ T)

/-- A dense set containing zero suffices for the Bochner extension. Separable
approximants are chosen for the given section. -/
theorem exists_read (hK : ∀ z, ‖K z‖ ≤ 1) (S : Set E) (hS : Dense S) (h0 : (0 : E) ∈ S)
    (R : S → Base × OrderedOccupation n → ℂ) (hR : ∀ v, Measurable (R v))
    (hRK : ∀ v : S, Reads H K (fun _ => (v : E)) (R v))
    (u : Lp E 2 (volume : Measure Base)) :
    ∃ g : Lp ℂ 2 (fieldMeasure H), Measurable g ∧ Reads H K u g ∧ ‖g‖ ≤ ‖u‖ := by
  obtain ⟨T, hT, hc, h0T, huT⟩ := countable_approximation_set hS h0 (Lp.stronglyMeasurable u)
  let : SeparableSpace T := hc.isSeparable.separableSpace
  exact exists_read_on H K hK T h0T (fun v => R ⟨v, hT v.2⟩)
    (fun v => hR ⟨v, hT v.2⟩) (fun v => hRK ⟨v, hT v.2⟩) u huT

private theorem span_read {S : Set E} (R : S → Base × OrderedOccupation n → ℂ)
    (hR : ∀ v, Measurable (R v)) (hRK : ∀ v : S, Reads H K (fun _ => (v : E)) (R v))
    (v : E) (hv : v ∈ Submodule.span ℂ S) :
    ∃ g : Base × OrderedOccupation n → ℂ, Measurable g ∧ Reads H K (fun _ => v) g := by
  induction hv using Submodule.span_induction with
  | mem v hv => exact ⟨R ⟨v,hv⟩, hR ⟨v,hv⟩, hRK ⟨v,hv⟩⟩
  | zero =>
    refine ⟨fun _ => 0, measurable_const, ae_of_all _ fun z => ?_⟩
    rw [map_zero]
    have hz : ((0 : Lp ℂ 2 (fibreMeasure H z)) : OrderedOccupation n → ℂ)
        =ᵐ[fibreMeasure H z] 0 := Lp.coeFn_zero ℂ 2 _
    exact hz.symm
  | add v w _ _ hv hw =>
    obtain ⟨g, hg, hvg⟩ := hv
    obtain ⟨f, hf, hwf⟩ := hw
    refine ⟨fun ze => g ze + f ze, hg.add hf, ?_⟩
    filter_upwards [hvg, hwf] with z hz hw
    change (fun e => g (z,e) + f (z,e)) =ᵐ[fibreMeasure H z] K z (v + w)
    rw [map_add]
    filter_upwards [hz, hw, Lp.coeFn_add (K z v) (K z w)] with e he he' hsum
    exact (congrArg₂ (· + ·) he he').trans hsum.symm
  | smul a v _ hv =>
    obtain ⟨g, hg, hvg⟩ := hv
    refine ⟨fun ze => a • g ze, hg.const_smul a, ?_⟩
    filter_upwards [hvg] with z hz
    change (fun e => a • g (z,e)) =ᵐ[fibreMeasure H z] K z (a • v)
    rw [map_smul]
    filter_upwards [hz, Lp.coeFn_smul a (K z v)] with e he hsmul
    exact (congrArg (a • ·) he).trans hsmul.symm

/-- Jointly measurable reads on any set of generators with dense complex span
extend to every Bochner section. -/
theorem exists_read_of_dense_span (hK : ∀ z, ‖K z‖ ≤ 1) (generators : Set E)
    (hspan : Dense (Submodule.span ℂ generators : Set E))
    (R : generators → Base × OrderedOccupation n → ℂ) (hR : ∀ v, Measurable (R v))
    (hRK : ∀ v : generators, Reads H K (fun _ => (v : E)) (R v))
    (u : Lp E 2 (volume : Measure Base)) :
    ∃ g : Lp ℂ 2 (fieldMeasure H), Measurable g ∧ Reads H K u g ∧ ‖g‖ ≤ ‖u‖ := by
  choose R' hR' hRK' using fun v : Submodule.span ℂ generators => span_read H K R hR hRK v v.property
  exact exists_read H K hK _ hspan (Submodule.zero_mem _) R' hR' hRK' u

/-- A measurable condition holding on almost every slice holds on the graph measure. -/
theorem ae_field_of_ae_fibre {P : Base × OrderedOccupation n → Prop}
    (hP : MeasurableSet {ze | P ze})
    (h : ∀ᵐ z : Base ∂volume, ∀ᵐ e ∂fibreMeasure H z, P (z,e)) :
    ∀ᵐ ze ∂fieldMeasure H, P ze := by
  have hc : MeasurableSet {ze | ¬ P ze} := hP.compl
  rw [ae_iff, fieldMeasure, Measure.bind_apply hc (measurable_fibreGraphKernel H).aemeasurable]
  apply lintegral_eq_zero_of_ae_eq_zero
  refine h.mono fun z hz => ?_
  have hm : Measurable (fun e : OrderedOccupation n => (z,e)) :=
    measurable_const.prodMk measurable_id
  change Measure.map (fun e => (z,e)) (fibreMeasure H z) _ = 0
  rw [Measure.map_apply hm hc]
  exact ae_iff.mp hz

/-- The local read identifies a unique graph (L^2) class. -/
theorem eq_of_reads {u : Base → E} {g f : Lp ℂ 2 (fieldMeasure H)}
    (hg : Reads H K u g) (hf : Reads H K u f) : g = f := by
  apply Lp.ext
  apply ae_field_of_ae_fibre H (measurableSet_eq_fun
    (Lp.stronglyMeasurable g).measurable (Lp.stronglyMeasurable f).measurable)
  filter_upwards [hg, hf] with z hz hw
  exact Filter.EventuallyEq.trans hz hw.symm

private theorem reads_add {u v : Lp E 2 (volume : Measure Base)}
    {g f : Lp ℂ 2 (fieldMeasure H)} (hg : Reads H K u g) (hf : Reads H K v f) :
    Reads H K (u + v : Lp E 2 (volume : Measure Base)) (g + f : Lp ℂ 2 (fieldMeasure H)) := by
  filter_upwards [hg, hf, Lp.coeFn_add u v, ae_fibre_of_ae_field H (Lp.coeFn_add g f)] with z hz hw hv hd
  have he := Lp.coeFn_add (K z (u z)) (K z (v z))
  filter_upwards [hz, hw, hd, he] with e hz' hw' hd' he'
  rw [hd', Pi.add_apply, hv, Pi.add_apply, map_add, he', Pi.add_apply, hz', hw']

private theorem reads_smul {u : Lp E 2 (volume : Measure Base)}
    {g : Lp ℂ 2 (fieldMeasure H)} (a : ℂ) (hg : Reads H K u g) :
    Reads H K (a • u : Lp E 2 (volume : Measure Base)) (a • g : Lp ℂ 2 (fieldMeasure H)) := by
  filter_upwards [hg, Lp.coeFn_smul a u, ae_fibre_of_ae_field H (Lp.coeFn_smul a g)] with z hz hu hd
  have he := Lp.coeFn_smul a (K z (u z))
  filter_upwards [hz, hd, he] with e hz' hd' he'
  rw [hd', Pi.smul_apply, hu, Pi.smul_apply, map_smul, he', Pi.smul_apply, hz']

/-- The joint read as a linear contraction of Bochner sections into the graph space. -/
def read (hK : ∀ z, ‖K z‖ ≤ 1) (generators : Set E)
    (hspan : Dense (Submodule.span ℂ generators : Set E))
    (R : generators → Base × OrderedOccupation n → ℂ) (hR : ∀ v, Measurable (R v))
    (hRK : ∀ v : generators, Reads H K (fun _ => (v : E)) (R v)) :
    Lp E 2 (volume : Measure Base) →L[ℂ] Lp ℂ 2 (fieldMeasure H) := by
  let V u := exists_read_of_dense_span H K hK generators hspan R hR hRK u
  have hV (u : Lp E 2 (volume : Measure Base)) : Reads H K u (V u).choose :=
    (V u).choose_spec.2.1
  let L : Lp E 2 (volume : Measure Base) →ₗ[ℂ] Lp ℂ 2 (fieldMeasure H) :=
    { toFun := fun u => (V u).choose
      map_add' := fun u v => eq_of_reads H K (hV (u + v)) (reads_add H K (hV u) (hV v))
      map_smul' := fun a u => eq_of_reads H K (hV (a • u)) (reads_smul H K a (hV u)) }
  exact L.mkContinuous 1 fun u => by
    change ‖(V u).choose‖ ≤ 1 * ‖u‖
    simpa only [one_mul] using (V u).choose_spec.2.2

/-- The global linear read agrees with the given local maps on almost every fibre. -/
theorem read_reads (hK : ∀ z, ‖K z‖ ≤ 1) (generators : Set E)
    (hspan : Dense (Submodule.span ℂ generators : Set E))
    (R : generators → Base × OrderedOccupation n → ℂ) (hR : ∀ v, Measurable (R v))
    (hRK : ∀ v : generators, Reads H K (fun _ => (v : E)) (R v))
    (u : Lp E 2 (volume : Measure Base)) :
    Reads H K u (read H K hK generators hspan R hR hRK u) :=
  (exists_read_of_dense_span H K hK generators hspan R hR hRK u).choose_spec.2.1

end QG.Scalar.Binding.MovingMeasurableField
