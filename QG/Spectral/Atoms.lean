import QG.Spectral.Continuous
import QG.Spectral.Forms
import QG.Spectral.Translations

/-! Point projections and attained lower endpoints. In a single spectrum
the heat limit detects an atom. Across a family the action of a moving
point projection is strongly measurable under strong resolvent continuity. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Spectral
open ScalarModel Recognition

variable {H : Hilbert} {Y : Type*} {S : Spectrum H}

/-- The law of a vector is carried by the singleton exactly on the
corresponding eigenvalue graph, including the zero vector. -/
theorem eigenLaw (S : Spectrum H) (a : ℝ) (v : H.E) :
    Graph S.operator v (a • v) ↔ ∀ᵐ e ∂S.law v, e = a := by
  rw [← shiftGraph S (-a), neg_smul, add_neg_cancel, graphZero S (by fun_prop)]
  apply eventually_congr
  exact Eventually.of_forall fun e => by simp [← sub_eq_add_neg, sub_eq_zero]

theorem eigenProjection (S : Spectrum H) (a : ℝ) (v : H.E) :
    Graph S.operator v (a • v) ↔ S.P {a} v = v := by
  rw [eigenLaw]
  constructor
  · exact projectionFixed S (measurableSet_singleton _)
  · intro h
    rw [← h, projLaw S (measurableSet_singleton _)]
    exact ae_restrict_mem (measurableSet_singleton _)

/-- For a lower endpoint a this is the heat of the subtracted operator
on its spectral support. The absolute value keeps the symbol bounded
for general a. -/
def atomKernel (n : ℕ) (a e : ℝ) : ℂ := ↑(Real.exp (-(n : ℝ) * |e - a|))

theorem atomKernelCont (n : ℕ) : Continuous (Function.uncurry (atomKernel n)) := by
  unfold Function.uncurry atomKernel
  fun_prop

theorem atomKernelNorm (n : ℕ) (a e : ℝ) : ‖atomKernel n a e‖ ≤ 1 := by
  rw [atomKernel, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
    Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by simp) (abs_nonneg _)

theorem atomKernelLimit (S : Spectrum H) (a : ℝ) (v : H.E) :
    Tendsto (fun n => S.bounded (atomKernel n a) v) atTop (𝓝 (S.P {a} v)) := by
  have hs := measurableSet_singleton a
  rw [← boundedInd S hs]
  refine boundedTendsto S (fun n => ⟨((atomKernelCont n).uncurry_left a).measurable,
    1, atomKernelNorm n a⟩) (indBB hs) v (C := 1)
      (Eventually.of_forall fun n => ae_of_all _ (atomKernelNorm n a)) (ae_of_all _ ?_)
  intro e
  by_cases he : e = a
  · simp [he, atomKernel, ind]
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hm := ht.atTop_mul_const (abs_pos.mpr (sub_ne_zero.mpr he))
  have h0 := (Complex.continuous_ofReal.tendsto _).comp
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hm)
  simpa only [atomKernel, ind, Set.indicator_of_notMem
    (show e ∉ ({a} : Set ℝ) from he), neg_mul, Function.comp_def, Complex.ofReal_zero] using h0

/-- At one fixed nonnegative spectrum the whole zero projection is
the strong limit as the real part of time tends to infinity. -/
theorem heatProjectionLimit (hs : S.nonnegative) {ι : Type} {l : Filter ι}
    [l.IsCountablyGenerated] {z : ι → ℂ} (hz : ∀ i, 0 ≤ (z i).re)
    (ht : Tendsto (fun i => (z i).re) l atTop) (v : H.E) :
    Tendsto (fun i => S.bounded (fun e => Complex.exp (-(z i) * (max 0 e : ℝ))) v)
      l (𝓝 (S.P {0} v)) := by
  let f (i : ι) (e : ℝ) := Complex.exp (-(z i) * (max 0 e : ℝ))
  have he (i e) : ‖f i e‖ = Real.exp (-(z i).re * max 0 e) := by
    simp only [f, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have hn (i e) : ‖f i e‖ ≤ 1 := by
    rw [he, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hz i)) (le_max_left _ _)
  have hm := measurableSet_singleton (0 : ℝ)
  rw [← boundedInd S hm]
  refine boundedTendsto S (u := f) (fun i => ⟨by unfold f; fun_prop, 1, hn i⟩)
    (indBB hm) v (C := 1) (Eventually.of_forall fun i => ae_of_all _ (hn i)) ?_
  filter_upwards [positiveAE hs v] with e h
  rcases h.eq_or_lt with rfl | h
  · simp [f, ind, tendsto_const_nhds]
  rw [ind, Set.indicator_of_notMem (show e ∉ ({0} : Set ℝ) from h.ne'),
    tendsto_zero_iff_norm_tendsto_zero]
  simp only [he, neg_mul, max_eq_right h.le]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (ht.atTop_mul_const h)

variable [TopologicalSpace Y] {A : Y → Spectrum H}
    (hr : ∀ v, Continuous fun y => (A y).bounded (inverseShift id) v)

include hr in
/-- Joint strong continuity for bounded continuous real-parameter tests
along a strongly resolvent-continuous family. -/
theorem continuousMovingSymbol {f : ℝ → ℝ → ℂ} (hf : Continuous (Function.uncurry f))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ a e, ‖f a e‖ ≤ C) (v : H.E) :
    Continuous fun p : Y × ℝ => (A p.1).bounded (f p.2) v := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let a := p.2 - 1
  let b := p.2 + 1
  have ha : a < p.2 := sub_lt_self _ zero_lt_one
  have hb' : p.2 < b := lt_add_one _
  let cap := Set.projIcc a b (ha.le.trans hb'.le)
  have hcap : Continuous cap := continuous_projIcc
  have ht := boundedContinuousMoving (l := 𝓝 p) (A := fun q : Y × ℝ => A q.1)
    (B := A p.1) (fun x => ((hr x).comp continuous_fst).tendsto p)
    (isCompact_Icc (a := a) (b := b)) hf hC (fun t _ => hb t)
    ((hcap.comp continuous_snd).tendsto p) (tendsto_const_nhds (x := v))
  have he (x : ℝ) (hx : x ∈ Set.Icc a b) : (cap x : ℝ) = x :=
    congrArg Subtype.val (Set.projIcc_of_mem _ hx)
  simp only [Function.comp_apply, he p.2 ⟨ha.le, hb'.le⟩] at ht
  apply ht.congr'
  filter_upwards [continuous_snd.continuousAt (Icc_mem_nhds ha hb')] with q hq
  rw [he _ hq]

variable [MeasurableSpace Y] [OpensMeasurableSpace Y] {b : Y → ℝ}

include hr in
theorem stronglyMeasurableAtom (hb : Measurable b) (v : H.E) :
    StronglyMeasurable (fun t => (A t).P {b t} v) := by
  refine stronglyMeasurable_of_tendsto atTop
    (f := fun n t => (A t).bounded (atomKernel n (b t)) v) (fun n => ?_)
    (tendsto_pi_nhds.mpr fun t => atomKernelLimit _ _ _)
  exact (continuousMovingSymbol hr (atomKernelCont n) zero_le_one (atomKernelNorm n) v
    ).stronglyMeasurable.comp_measurable (measurable_id.prodMk hb)

/-- A lower graph bound is a lower bound in every spectral law. -/
theorem lowerBoundAE {a : ℝ}
    (hl : ∀ v w, Graph S.operator v w → a * ‖v‖ ^ 2 ≤ (⟪v,w⟫_ℂ).re) (v : H.E) :
    ∀ᵐ e ∂S.law v, a ≤ e := by
  have hp := positiveAE ((subtractNonnegative S a).mpr hl) v
  change ∀ᵐ e ∂(S.law v).map (fun x => x + -a), 0 ≤ e at hp
  filter_upwards [ae_of_ae_map (by fun_prop) hp] with e he
  exact sub_nonneg.mp he

include hr in
/-- An attained lower endpoint is Borel, without a simplicity assumption
or a choice of eigenvector depending measurably on the parameter. -/
theorem measurableMinimum
    (hl : ∀ t v w, Graph (A t).operator v w → b t * ‖v‖ ^ 2 ≤ (⟪v,w⟫_ℂ).re)
    (hm : ∀ t, ∃ v, v ≠ 0 ∧ Graph (A t).operator v (b t • v)) :
    Measurable b := by
  apply measurable_of_Iio
  intro a
  let f : ℝ → ℂ := fun e => ↑(min 1 (max 0 (a - e)))
  have hf : Continuous f := by unfold f; fun_prop
  have hz (e) : f e = 0 ↔ a ≤ e := by
    dsimp only [f]
    rw [Complex.ofReal_eq_zero]
    have h := le_min (zero_le_one : (0 : ℝ) ≤ 1) (le_max_left 0 (a - e))
    rw [le_antisymm_iff, and_iff_left h]
    simp
  have hbb : IsBoundedBorel f := by
    refine ⟨hf.measurable, 1, fun e => ?_⟩
    dsimp only [f]
    rw [Complex.norm_real, Real.norm_of_nonneg (le_min zero_le_one (le_max_left _ _))]
    exact min_le_left _ _
  have he (t) (v : H.E) : (A t).bounded f v = 0 ↔ ∀ᵐ e ∂(A t).law v, a ≤ e := by
    rw [← everywhereGraph, ← (A t).agrees _ hbb, graphZero _ hf.measurable]
    exact eventually_congr (Eventually.of_forall hz)
  have heq : b ⁻¹' Set.Iio a = ⋃ v : H.E, {t | (A t).bounded f v ≠ 0} := by
    ext t
    rw [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion]
    constructor
    · intro ht
      obtain ⟨v, hv, hg⟩ := hm t
      refine ⟨v, fun h0 => hv ?_⟩
      have hh := (he t v).mp h0
      have hE := (eigenLaw _ _ _).mp hg
      have hfalse : ∀ᵐ _ ∂(A t).law v, False := by
        filter_upwards [hh, hE] with x hx he' using ht.not_ge (he' ▸ hx)
      have hfix := projectionFixed (A t) MeasurableSet.empty hfalse
      rw [show (A t).P ∅ v = 0 from (lawZero _ MeasurableSet.empty v).mp measure_empty] at hfix
      exact hfix.symm
    · rintro ⟨v, hv⟩
      exact lt_of_not_ge fun h => hv ((he t v).mpr
        ((lowerBoundAE (hl t) v).mono fun _ hx => h.trans hx))
  rw [heq]
  apply IsOpen.measurableSet
  apply isOpen_iUnion
  intro v
  have hcont : Continuous (fun t => (A t).bounded f v) :=
    continuous_iff_continuousAt.mpr fun t => boundedContinuousLimits
      (fun x => (hr x).tendsto t) hf hbb v
  exact isOpen_ne_fun hcont continuous_const

include hr in
/-- The first nonzero projection in any fixed encoding order gives a
measurable normalized vector, also when the multiplicity changes. -/
theorem stronglyMeasurableFirstAtom (hb : Measurable b) {ι : Type} [Countable ι]
    (u : ι → H.E) {code : ι → ℕ} (hi : Function.Injective code) (i : Y → ι)
    (hne : ∀ t, (A t).P {b t} (u (i t)) ≠ 0)
    (hmin : ∀ t j, (A t).P {b t} (u j) ≠ 0 → code (i t) ≤ code j) :
    StronglyMeasurable (fun t => NormedSpace.normalize ((A t).P {b t} (u (i t)))) := by
  let P (j : ι) (t : Y) := (A t).P {b t} (u j)
  have hP (j) : StronglyMeasurable (P j) := stronglyMeasurableAtom hr hb _
  have hd (j : ι) : MeasurableSet {t | P j t ≠ 0} := by
    borelize H.E
    exact (measurableSet_eq_fun (hP j).measurable measurable_const).compl
  have hf (j : ι) : MeasurableSet {t | i t = j} := by
    have he : {t | i t = j} =
        {t | P j t ≠ 0} ∩ ⋂ k : {k // code k < code j}, {t | P k.val t ≠ 0}ᶜ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
      constructor
      · rintro h
        refine ⟨h ▸ hne t, fun k hk => ?_⟩
        exact k.property.not_ge (by simpa only [h] using hmin t k.val hk)
      · rintro ⟨hj, hk⟩
        exact hi ((hmin t j hj).eq_or_lt.resolve_right fun h =>
          hk ⟨i t, h⟩ (hne t))
    rw [he]
    exact (hd j).inter (MeasurableSet.iInter fun k => (hd k.val).compl)
  have hsel : StronglyMeasurable (fun t => P (i t) t) := by
    borelize H.E
    apply Measurable.stronglyMeasurable
    intro s hs
    have he : (fun t => P (i t) t) ⁻¹' s = ⋃ j, {t | i t = j} ∩ (P j ⁻¹' s) := by
      ext t
      simp
    rw [he]
    exact MeasurableSet.iUnion fun j => (hf j).inter ((hP j).measurable hs)
  exact hsel.norm.measurable.inv.stronglyMeasurable.smul hsel

include hr in
/-- Abstract form of the Volume I wall selection. The lower bound and its attainment are
inputs. The total sequence is fixed across the family. -/
theorem measurableGroundChoice (u : ℕ → H.E) (hu : Total u)
    (hl : ∀ t v w, Graph (A t).operator v w → b t * ‖v‖ ^ 2 ≤ (⟪v,w⟫_ℂ).re)
    (hm : ∀ t, ∃ v, v ≠ 0 ∧ Graph (A t).operator v (b t • v)) :
    Measurable b ∧ ∃ g : Y → H.E, StronglyMeasurable g ∧ ∀ t,
      ‖g t‖ = 1 ∧ Graph (A t).operator (g t) (b t • g t) := by
  classical
  have hb := measurableMinimum hr hl hm
  have hex (t : Y) : ∃ j, (A t).P {b t} (u j) ≠ 0 := by
    by_contra! h
    have hz : (A t).P {b t} = 0 := onTotal hu h
    obtain ⟨v, hv, he⟩ := hm t
    have heq := (eigenProjection _ _ _).mp he
    exact hv (heq.symm.trans (by rw [hz, zero_apply]))
  let i (t : Y) := Nat.find (hex t)
  have hn (t) : (A t).P {b t} (u (i t)) ≠ 0 := Nat.find_spec (hex t)
  refine ⟨hb, _, stronglyMeasurableFirstAtom hr hb u (code := id) Function.injective_id
    i hn (fun t j hj => Nat.find_min' (hex t) hj), fun t => ⟨NormedSpace.norm_normalize (hn t), ?_⟩⟩
  apply (eigenProjection _ _ _).mpr
  have h := measurableSet_singleton (b t)
  have he : (A t).P {b t} * (A t).P {b t} = (A t).P {b t} := by
    rw [← (A t).inter _ _ h h, Set.inter_self]
  unfold NormedSpace.normalize
  rw [← Complex.coe_smul, map_smul]
  exact congrArg (fun v : H.E => _ • v)
    (congrArg (fun P : Op H => P (u (i t))) he)

end QG.Spectral
