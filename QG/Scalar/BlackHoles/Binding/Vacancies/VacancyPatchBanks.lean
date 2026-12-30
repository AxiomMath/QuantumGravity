import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameFock

/-! Countable banks of the canonical framed patches, and closure of the exact
physical reads in the ordinary Fock norm. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical.BindingRanges
open QG.Boson (WaveIndex waveMeasure)
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Binding.VacancyPatchBanks

variable {c : Constants} {α β : Type*}

private def unionPatch {n : ℕ} (F : VacancyOrbitFamily n) {ι : Type*} [Countable ι]
    (label : ι → ℕ) : Patch n where
  side := ⋃ k, (F.patch (label k)).side
  measurable := MeasurableSet.iUnion (fun k => (F.patch (label k)).measurable)
  opposite := by
    refine Set.disjoint_left.mpr ?_
    rintro _ hy ⟨z, hz, rfl⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp hy
    obtain ⟨l, hl⟩ := mem_iUnion.mp hz
    exact Set.disjoint_left.mp (F.opposite (label k) (label l)) hk ⟨z, hl, rfl⟩
  geometry := by
    intro y hy
    obtain ⟨k, hk⟩ := mem_iUnion.mp hy
    exact (F.patch (label k)).geometry y hk

private theorem unionPatch_shapes {n : ℕ} (F : VacancyOrbitFamily n) {ι : Type*} [Countable ι]
    (label : ι → ℕ) : (unionPatch F label).shapes = ⋃ k, (F.patch (label k)).shapes := by
  simp only [Patch.shapes, unionPatch, image_iUnion, iUnion_union_distrib]

/-- One vacancy per level, using one injection for all levels and all copies.
The strip is the exact half-open assigned energy interval for that level. -/
def bank (x : Realized c) (strip : α → ℕ) (label : (α × β) ↪ ℕ) (level : α) :
    Vacancy x (stripWindow (strip level)) := by
  let tag (k : β) := label (level, k)
  have hinj : Function.Injective tag := fun _ _ h => congrArg Prod.snd (label.injective h)
  letI : Countable β := hinj.countable
  exact ⟨unionPatch vacancyFrameFive.toVacancyOrbitFamily tag,
    unionPatch vacancyFrameSix.toVacancyOrbitFamily tag⟩

variable (x : Realized c) (strip : α → ℕ) (label : (α × β) ↪ ℕ)

theorem five_shapes (level : α) : (bank x strip label level).five.shapes =
    ⋃ k : β, (vacancyFrameFive.patch (label (level, k))).shapes := by
  let : Countable β := Function.Injective.countable
    (f := fun k : β => label (level, k)) (fun _ _ h => congrArg Prod.snd (label.injective h))
  unfold bank
  apply unionPatch_shapes

theorem six_shapes (level : α) : (bank x strip label level).six.shapes =
    ⋃ k : β, (vacancyFrameSix.patch (label (level, k))).shapes := by
  let : Countable β := Function.Injective.countable
    (f := fun k : β => label (level, k)) (fun _ _ h => congrArg Prod.snd (label.injective h))
  unfold bank
  apply unionPatch_shapes

theorem five_side_subset (level : α) (k : β) :
    (vacancyFrameFive.patch (label (level, k))).side ⊆ (bank x strip label level).five.side :=
  subset_iUnion (fun j : β => (vacancyFrameFive.patch (label (level, j))).side) k

theorem six_side_subset (level : α) (k : β) :
    (vacancyFrameSix.patch (label (level, k))).side ⊆ (bank x strip label level).six.side :=
  subset_iUnion (fun j : β => (vacancyFrameSix.patch (label (level, j))).side) k

theorem five_framed (level : α) : (bank x strip label level).five.shapes ⊆ vacancyFrameCarrier 3 := by
  rw [five_shapes]
  exact iUnion_subset fun k => vacancyFrameFive.framed (label (level, k))

theorem six_framed (level : α) : (bank x strip label level).six.shapes ⊆ vacancyFrameCarrier 4 := by
  rw [six_shapes]
  exact iUnion_subset fun k => vacancyFrameSix.framed (label (level, k))

theorem five_nearEqual (level : α) : (bank x strip label level).five.shapes ⊆ vacancyNearEqual 5 := by
  rw [five_shapes]
  exact iUnion_subset fun k y => vacancyFrameFive.nearEqual (label (level, k)) y

theorem six_nearEqual (level : α) : (bank x strip label level).six.shapes ⊆ vacancyNearEqual 6 := by
  rw [six_shapes]
  exact iUnion_subset fun k y => vacancyFrameSix.nearEqual (label (level, k)) y

/-- Independently allocated levels are disjoint on both sides, including their mates. -/
theorem apart_of_labels {γ δ : Type*} (strip' : γ → ℕ) (label' : (γ × δ) ↪ ℕ)
    (level : α) (level' : γ) (h : ∀ k l, label (level, k) ≠ label' (level', l)) :
    (bank x strip label level).apart (bank x strip' label' level') := by
  constructor
  · rw [five_shapes, five_shapes]
    exact Set.disjoint_left.mpr fun _ hy hz => by
      obtain ⟨k, hk⟩ := mem_iUnion.mp hy
      obtain ⟨l, hl⟩ := mem_iUnion.mp hz
      exact Set.disjoint_left.mp (vacancyFrameFive.apart (h k l)) hk hl
  · rw [six_shapes, six_shapes]
    exact Set.disjoint_left.mpr fun _ hy hz => by
      obtain ⟨k, hk⟩ := mem_iUnion.mp hy
      obtain ⟨l, hl⟩ := mem_iUnion.mp hz
      exact Set.disjoint_left.mp (vacancyFrameSix.apart (h k l)) hk hl

theorem apart : Pairwise (fun a b => (bank x strip label a).apart (bank x strip label b)) := by
  intro a b hab
  exact apart_of_labels x strip label strip label a b fun k l h =>
    hab (congrArg Prod.fst (label.injective h))

/-- A copy at a level retains its exact reads when taken in the full bank. -/
theorem reads_copy (level : α) (k : β) {v : x.H.E}
    (hv : (vacancyFramePatch x (stripWindow (strip level)) (label (level, k))).reads v) :
    (bank x strip label level).reads v := by
  refine ⟨hv.1, ?_, ?_⟩
  · filter_upwards [hv.2.1] with z hz
    intro σ hσ
    obtain ⟨he, hp, hs, hleg⟩ := hz σ hσ
    rw [five_shapes]
    exact ⟨he, hp, mem_iUnion.mpr ⟨k, hs⟩, hleg⟩
  · filter_upwards [hv.2.2] with z hz
    intro σ hσ
    obtain ⟨he, hp, hs, hleg⟩ := hz σ hσ
    rw [six_shapes]
    exact ⟨he, hp, mem_iUnion.mpr ⟨k, hs⟩, hleg⟩

private def indicatorValue {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {S : Set Y} (hS : MeasurableSet S) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  ((Lp.memLp f).indicator hS.nullMeasurableSet).toLp (S.indicator f)

private theorem indicatorValue_ae {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {S : Set Y} (hS : MeasurableSet S) (f : Lp ℂ 2 μ) :
    indicatorValue hS f =ᵐ[μ] S.indicator f := MemLp.coeFn_toLp _

private def indicatorCLM {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {S : Set Y} (hS : MeasurableSet S) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := by
  let T : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := indicatorValue hS
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [indicatorValue_ae hS (f+g), indicatorValue_ae hS f,
          indicatorValue_ae hS g, Lp.coeFn_add f g,
          Lp.coeFn_add (indicatorValue hS f) (indicatorValue hS g)] with y hfg hf hg ha hb
        change indicatorValue hS (f + g) y = (indicatorValue hS f + indicatorValue hS g) y
        rw [hfg, hb, Pi.add_apply, hf, hg]
        by_cases hy : y ∈ S
        · simp only [Set.indicator_of_mem hy]
          exact ha
        · simp only [Set.indicator_of_notMem hy, add_zero]
      map_smul' := by
        intro a f
        apply Lp.ext
        filter_upwards [indicatorValue_ae hS (a • f), indicatorValue_ae hS f,
          Lp.coeFn_smul a f, Lp.coeFn_smul a (indicatorValue hS f)] with y haf hf ha hb
        change indicatorValue hS (a • f) y = (a • indicatorValue hS f) y
        rw [haf, hb, Pi.smul_apply, hf]
        by_cases hy : y ∈ S
        · simp only [Set.indicator_of_mem hy]
          exact ha
        · simp only [Set.indicator_of_notMem hy, smul_zero] }
  refine T.mkContinuous 1 fun f => ?_
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [indicatorValue_ae hS f] with y hy
  change ‖indicatorValue hS f y‖ ≤ ‖f y‖
  rw [hy]
  by_cases h : y ∈ S
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h, norm_zero]; exact norm_nonneg _

open private fockCoordinates from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertMap

private def coordinate (i : WaveIndex) : x.H.E →L[ℂ] Lp ℂ 2 (waveMeasure i) :=
  ((fockCoordinates x.F).coordinate i).mkContinuous 1 fun v => by
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have h := (fockCoordinates x.F).coordinate_sum v
    rw [← h.tsum_eq]
    exact h.summable.le_tsum i (fun j _ => sq_nonneg _)

private theorem coordinate_ae (i : WaveIndex) (v : x.H.E) :
    coordinate x i v =ᵐ[waveMeasure i] (fun k => x.F.wave i.1 v k i.2) :=
  (fockCoordinates x.F).coordinate_ae i v

private theorem cut_eq_zero_iff (i : WaveIndex) (v : x.H.E) {S : Set (Shell i.1)}
    (hS : MeasurableSet S) :
    indicatorCLM hS (coordinate x i v) = 0 ↔
      ∀ᵐ k ∂waveMeasure i, k ∈ S → x.F.wave i.1 v k i.2 = 0 := by
  have hf : indicatorCLM hS (coordinate x i v) =ᵐ[waveMeasure i] S.indicator (coordinate x i v) :=
    indicatorValue_ae hS (coordinate x i v)
  have hzero := Lp.coeFn_zero (E := ℂ) (p := 2) (μ := waveMeasure i)
  constructor
  · intro h
    filter_upwards [hf, hzero, coordinate_ae x i v] with z hz h0 hc hzS
    rw [h, Set.indicator_of_mem hzS, hc, h0] at hz
    exact hz.symm
  · intro h
    apply Lp.ext
    filter_upwards [hf, hzero, coordinate_ae x i v, h] with z hz h0 hc hs
    rw [hz, h0]
    by_cases hzS : z ∈ S
    · rw [Set.indicator_of_mem hzS, hc, hs hzS]; rfl
    · exact Set.indicator_of_notMem hzS _

private def physicalSupport {n : ℕ} (P : Patch n) (I : Set ℝ) (σ : Spins n) : Set (Shell n) :=
  {k | Body.energy c k ∈ I ∧ ‖Body.momentum c k‖ < Body.energy c k/10 ∧
    shape k ∈ P.shapes ∧ scalarLegs c k σ}

private theorem patchShapes_measurable {n : ℕ} (P : Patch n) : MeasurableSet P.shapes := by
  have he : (fun y : Shell n => -y) '' P.side = (fun y : Shell n => -y) ⁻¹' P.side := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa only [mem_preimage, neg_neg] using hz
    · intro hy
      exact ⟨-y, hy, neg_neg y⟩
  exact P.measurable.union (he ▸ (measurable_neg P.measurable))

private theorem physicalSupport_measurable {n : ℕ} (P : Patch n) {I : Set ℝ}
    (hI : MeasurableSet I) (σ : Spins n) : MeasurableSet (physicalSupport (c := c) P I σ) := by
  have htot := vacancyTotals_measurable c n
  have hlegs : MeasurableSet {k : Shell n | scalarLegs c k σ} := by
    rw [show {k : Shell n | scalarLegs c k σ} = ⋂ i : Fin n,
      {k | σ i = sc ∧ frequency c (k i) / Body.energy c k ∈ Ioo (1/10 : ℝ) (24/100)} by
        ext k
        simp only [mem_ofPred_eq, mem_iInter, scalarLegs]]
    apply MeasurableSet.iInter
    intro i
    have hf : Measurable (fun k : Shell n => frequency c (k i) / Body.energy c k) :=
      (measurable_const.mul (measurable_pi_apply i).norm).div htot.fst
    exact (MeasurableSet.const (σ i = sc)).inter (hf measurableSet_Ioo)
  have ht := htot (vacancyRegion_measurable hI)
  have hs := (vacancyShape_measurable n) (patchShapes_measurable P)
  rw [show physicalSupport (c := c) P I σ =
      ((vacancyTotals c) ⁻¹' vacancyRegion I) ∩ ((shape ⁻¹' P.shapes) ∩ {k | scalarLegs c k σ}) by
    ext k
    simp only [physicalSupport, vacancyRegion, vacancyTotals, mem_inter_iff, mem_preimage,
      mem_ofPred_eq, and_assoc]]
  exact ht.inter (hs.inter hlegs)

private def unsupported {n : ℕ} (P : Patch n) {I : Set ℝ} (hI : MeasurableSet I)
    (σ : Spins n) : x.H.E →L[ℂ] Lp ℂ 2 (waveMeasure ⟨n, σ⟩) :=
  (indicatorCLM (physicalSupport_measurable (c := c) P hI σ).compl).comp (coordinate x ⟨n, σ⟩)

private theorem wave_iff {n : ℕ} (P : Patch n) {I : Set ℝ} (hI : MeasurableSet I)
    (v : x.H.E) : P.wave x I v ↔ ∀ σ : Spins n, unsupported x P hI σ v = 0 := by
  constructor
  · intro h σ
    apply (cut_eq_zero_iff x ⟨n, σ⟩ v (physicalSupport_measurable (c := c) P hI σ).compl).mpr
    filter_upwards [h] with z hz hz'
    exact not_not.mp (fun hn => hz' (hz σ hn))
  · intro h
    have hs (σ : Spins n) : ∀ᵐ z ∂volume, z ∈ (physicalSupport (c := c) P I σ)ᶜ →
        x.F.wave n v z σ = 0 :=
      (cut_eq_zero_iff x ⟨n, σ⟩ v (physicalSupport_measurable (c := c) P hI σ).compl).mp (h σ)
    filter_upwards [ae_all_iff.mpr hs] with z hz σ hσ
    exact Classical.byContradiction (fun hc => hσ (hz σ hc))

private abbrev OtherSector := {i : WaveIndex // i.1 ≠ 5 ∧ i.1 ≠ 6}

/-- The closed linear space of the exact labelled shell-spin reads. -/
def readSubspace {I : Set ℝ} (V : Vacancy x I) (hI : MeasurableSet I) : Submodule ℂ x.H.E :=
  (⨅ i : OtherSector, (coordinate x i.val).ker) ⊓
    ((⨅ σ : Spins 5, (unsupported x V.five hI σ).ker) ⊓
      (⨅ σ : Spins 6, (unsupported x V.six hI σ).ker))

theorem mem_readSubspace {I : Set ℝ} (V : Vacancy x I) (hI : MeasurableSet I) (v : x.H.E) :
    v ∈ readSubspace x V hI ↔ V.reads v := by
  rw [readSubspace, Submodule.mem_inf, Submodule.mem_inf]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  rw [← wave_iff x V.five hI v, ← wave_iff x V.six hI v]
  unfold Vacancy.reads
  apply and_congr_left
  intro _
  constructor
  · intro h n h5 h6
    refine (ae_all_iff.mpr fun σ : Spins n => ?_).mono fun z hz => funext hz
    have he := coordinate_ae x ⟨n, σ⟩ v
    rw [h ⟨⟨n, σ⟩, h5, h6⟩] at he
    exact he.symm.trans (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := waveMeasure ⟨n, σ⟩))
  · rintro h ⟨⟨n, σ⟩, h5, h6⟩
    apply Lp.ext
    have hz : (fun z => x.F.wave n v z σ) =ᵐ[waveMeasure ⟨n, σ⟩] 0 :=
      (h n h5 h6).mono fun _ he => congrFun he σ
    exact (coordinate_ae x ⟨n, σ⟩ v).trans
      (hz.trans (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := waveMeasure ⟨n, σ⟩)).symm)

theorem readSubspace_closed {I : Set ℝ} (V : Vacancy x I) (hI : MeasurableSet I) :
    IsClosed (readSubspace x V hI : Set x.H.E) := by
  simp only [readSubspace, Submodule.coe_inf, Submodule.coe_iInf]
  apply IsClosed.inter
  · exact isClosed_iInter fun i : OtherSector => (coordinate x i.val).isClosed_ker
  · apply IsClosed.inter
    · exact isClosed_iInter fun σ : Spins 5 => (unsupported x V.five hI σ).isClosed_ker
    · exact isClosed_iInter fun σ : Spins 6 => (unsupported x V.six hI σ).isClosed_ker

theorem reads_closedSpan {I : Set ℝ} (V : Vacancy x I) (hI : MeasurableSet I)
    {S : Set x.H.E} (hS : ∀ v ∈ S, V.reads v) {v : x.H.E}
    (hv : v ∈ (Submodule.span ℂ S).topologicalClosure) : V.reads v := by
  apply (mem_readSubspace x V hI v).mp
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (readSubspace_closed x V hI) hv
  exact fun w hw => (mem_readSubspace x V hI w).mpr (hS w hw)

theorem reads_hasSum {I : Set ℝ} (V : Vacancy x I) (hI : MeasurableSet I)
    {ι : Type*} {f : ι → x.H.E} {v : x.H.E} (h : HasSum f v)
    (hreads : ∀ i, V.reads (f i)) : V.reads v := by
  apply (mem_readSubspace x V hI v).mp
  apply (readSubspace_closed x V hI).mem_of_tendsto h
  exact Eventually.of_forall fun s => (readSubspace x V hI).sum_mem
    fun i _ => (mem_readSubspace x V hI (f i)).mpr (hreads i)

theorem bank_reads_hasSum (level : α) {f : β → x.H.E} {v : x.H.E} (h : HasSum f v)
    (hreads : ∀ k, (vacancyFramePatch x (stripWindow (strip level)) (label (level, k))).reads (f k)) :
    (bank x strip label level).reads v :=
  reads_hasSum x (bank x strip label level) measurableSet_Ico h
    (fun k => reads_copy x strip label level k (hreads k))

private theorem sector_inner_zero {n : ℕ} {I J : Set ℝ} (P Q : Patch n)
    (h : Disjoint P.shapes Q.shapes) {u v : x.H.E} (hu : P.wave x I u) (hv : Q.wave x J v) :
    sectorInner (x.F.wave n u) (x.F.wave n v) = 0 := by
  unfold sectorInner
  trans ∫ _ : Shell n, (0 : ℂ)
  · apply integral_congr_ae
    filter_upwards [hu, hv] with z hz hw
    apply Finset.sum_eq_zero
    intro σ _
    by_cases hzero : x.F.wave n u z σ = 0
    · simp [hzero]
    · have hz' : x.F.wave n v z σ = 0 := by
        by_contra hn
        exact Set.disjoint_left.mp h (hz σ hzero).2.2.1 (hw σ hn).2.2.1
      rw [hz', mul_zero]
  · exact integral_zero _ _

/-- Physically disjoint vacancy reads give orthogonal Fock vectors on arbitrary strips. -/
theorem inner_eq_zero_of_apart {I J : Set ℝ} (P : Vacancy x I) (Q : Vacancy x J)
    (h : P.apart Q) {u v : x.H.E} (hu : P.reads u) (hv : Q.reads v) : ⟪u, v⟫_ℂ = 0 := by
  refine ((x.F.inner u v).congr_fun fun n => ?_).unique
    (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0)
  by_cases h5 : n = 5
  · subst n
    exact (sector_inner_zero x P.five Q.five h.1 hu.2.1 hv.2.1).symm
  by_cases h6 : n = 6
  · subst n
    exact (sector_inner_zero x P.six Q.six h.2 hu.2.2 hv.2.2).symm
  symm
  unfold sectorInner
  trans ∫ _ : Shell n, (0 : ℂ)
  · apply integral_congr_ae
    filter_upwards [hu.1 n h5 h6] with z hz
    simp [hz]
  · exact integral_zero _ _

end QG.Scalar.Binding.VacancyPatchBanks
