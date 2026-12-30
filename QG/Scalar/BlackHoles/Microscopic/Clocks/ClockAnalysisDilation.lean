import QG.Scalar.BlackHoles.Microscopic.Clocks.ClockLabelLaw
import QG.Spectral.Sectors
import QG.Scalar.BlackHoles.Binding.Vacancies.Shift
import QG.Oscillator.Dynamics

/-! The actual two-resolution analysis on the original positive clock
summand, and its orthogonal realization on the larger clock space. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap QG.ScalarModel QG.ScalarModel.Null
open QG.ScalarModel.BH hiding LineFibre analyse analysed bandProject blockVector
open QG.Canonical.BH (LineFibre analyse analysed bandProject blockVector)
open QG.Recognition
open scoped Topology ENNReal NNReal Classical InnerProductSpace

namespace QG.Scalar.Microscopic.ClockAnalysisDilation

open private clockKeys clockKeys_countable labelAge keyEvent keyEvent_measurable analysed_lineFibre_congr
  from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockLabelLaw

abbrev ClockLabel := ScalarModel.BH.IdleLaw.Setting × ℝ

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} (B : QG.Canonical.BH.System w f J F)

abbrev Keys (j : ℕ) := clockKeys B j

instance keys_countable (j : ℕ) : Countable (Keys B j) := (clockKeys_countable B j).to_subtype

def label (j : ℕ) (p : Keys B j) (u : ℝ) : ClockLabel := ((j, p.val.1, p.val.2), u)

def positiveAges (j : ℕ) : Set ℝ := {u | 3*Δ B.clock.s j < clockSpeed B.clock.s j*u}

theorem positiveAges_measurable (j : ℕ) : MeasurableSet (positiveAges B j) :=
  measurableSet_lt measurable_const (measurable_const.mul measurable_id)

theorem label_measurable (j : ℕ) (p : Keys B j) : Measurable (label B j p) :=
  measurable_const.prodMk measurable_id

/-- The measure supplied by the actual analysis equals its squared
coefficient norm on every joint event, rather than just rectangles. -/
theorem actualLaw_joint_event {j : ℕ} (hj : B.clock.s.floor ≤ j) (t : ℝ) (v : x.H.E)
    {y : ℝ → x.H.E} (hy : LineFibre B.clock j (blockVector B.clock j v) y)
    {U : Set ClockLabel} (hU : MeasurableSet U) :
    B.Y.μ t v {l | l.1 = j ∧ (ScalarModel.BH.IdleLaw.key l, t-shift l) ∈ U} =
      ∑' p : Keys B j, ENNReal.ofReal
        (∫ u in (label B j p ⁻¹' U) ∩ positiveAges B j,
          ‖analysed B.clock B.Y.Z j p.val.1 p.val.2 y u‖^2) := by
  have ht := B.Y.actualLaw t v
  let _ : IsFiniteMeasure (B.Y.μ t v) := ht.1
  obtain ⟨y', hy', hLaw⟩ := ht.2.2.2 j hj
  change B.Y.μ t v {l | l.1 = j ∧ labelAge t l ∈ U} = _
  have hcover : {l | l.1 = j ∧ labelAge t l ∈ U} =ᵐ[B.Y.μ t v]
      ⋃ p : Keys B j, keyEvent j p t U := by
    filter_upwards [ht.2.2.1] with l hl
    apply propext
    constructor
    · rintro ⟨hj', hU'⟩
      let p : Keys B j := ⟨(BH.total l, l.2.2.1), by
        simpa only [clockKeys, mem_ofPred_eq, hj'] using hl.2⟩
      exact mem_iUnion.mpr ⟨p, hj', rfl, rfl, hU'⟩
    · intro hmem
      rcases mem_iUnion.mp hmem with ⟨p, hj', _, _, hU'⟩
      exact ⟨hj', hU'⟩
  have hdis : Pairwise (fun p q : Keys B j => Disjoint (keyEvent j p t U) (keyEvent j q t U)) := by
    intro p q hpq
    refine Set.disjoint_left.mpr fun l hp hq => hpq (Subtype.ext ?_)
    exact Prod.ext (hp.2.1.symm.trans hq.2.1) (hp.2.2.1.symm.trans hq.2.2.1)
  rw [measure_congr hcover, measure_iUnion hdis (fun p => keyEvent_measurable _ _ _ hU)]
  apply tsum_congr
  intro p
  let V := label B j p ⁻¹' U
  let shiftEvent := (fun u : ℝ => t - u) ⁻¹' V
  have hs : MeasurableSet shiftEvent :=
    (measurable_const.sub measurable_id) (label_measurable B j p hU)
  have hEvent : keyEvent j p t U =
      {l | l.1 = j ∧ BH.total l = p.val.1 ∧ l.2.2.1 = p.val.2 ∧ shift l ∈ shiftEvent} := by
    ext l
    constructor <;> rintro ⟨hj', hb, hc, hh⟩ <;> refine ⟨hj', hb, hc, ?_⟩
    · simpa only [labelAge, ScalarModel.BH.IdleLaw.key, hj', hb, hc, shiftEvent, V, label, mem_preimage,
        mem_ofPred_eq] using hh
    · simpa only [labelAge, ScalarModel.BH.IdleLaw.key, hj', hb, hc, shiftEvent, V, label, mem_preimage,
        mem_ofPred_eq] using hh
  have hAge : {u | t-u ∈ shiftEvent ∧ 3*Δ B.clock.s j < clockSpeed B.clock.s j*u} =
      V ∩ positiveAges B j := by
    ext u
    simp only [shiftEvent, mem_preimage, mem_ofPred_eq, Set.mem_inter_iff, positiveAges]
    rw [show t - (t - u) = u by ring]
  have hReal := hLaw p.val.1 p.property.1 p.property.2.1 p.val.2 p.property.2.2 _ hs
  rw [← hEvent, hAge] at hReal
  rw [← ENNReal.ofReal_toReal (measure_ne_top (B.Y.μ t v) (keyEvent j p t U))]
  change ENNReal.ofReal ((B.Y.μ t v).real (keyEvent j p t U)) = _
  rw [hReal]
  congr 1
  apply integral_congr_ae
  have hEq := analysed_lineFibre_congr B (j := j) (QG.Scalar.Binding.lineFibre_unique B.clock j hy' hy)
    p.val.1 p.val.2
  filter_upwards [hEq.filter_mono ae_restrict_le] with u hu
  rw [hu]

/-- Any resolution obeying the canonical diagonal has an isometric
total analysed norm on the exact original projection. -/
theorem diagonal_requires_total (σ : Spectral x.H ClockLabel) {j : ℕ} (t : ℝ) (v : x.H.E)
    (hDiagonal : (σ.law (initialLateProjection B j (ScalarModel.BH.IdleLaw.lateInput f v))).real univ =
      (B.Y.μ t v).real {l | l.1 = j ∧ (ScalarModel.BH.IdleLaw.key l, t-shift l) ∈ (univ : Set ClockLabel)}) :
    (B.Y.μ t v).real {l | l.1 = j} =
      ‖initialLateProjection B j (ScalarModel.BH.IdleLaw.lateInput f v)‖^2 := by
  rw [σ.mass _ _ MeasurableSet.univ, σ.unit, one_apply_eq_self] at hDiagonal
  simpa only [mem_univ, and_true] using hDiagonal.symm

section Coefficients

variable {H K : Hilbert} {α X : Type} [MeasurableSpace α] [MeasurableSpace X]
  {μ : Measure α}

private theorem ofReal_norm_sq_L2 (v : Lp H.E 2 μ) :
    ENNReal.ofReal (‖v‖ ^ 2) = ∫⁻ a, ‖v a‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top v),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) (Lp.aestronglyMeasurable v),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private def maskValue (v : Lp H.E 2 μ) {s : Set α} (hs : MeasurableSet s) :=
  ((Lp.memLp v).indicator hs.nullMeasurableSet).toLp (s.indicator v)

private theorem maskValue_ae (v : Lp H.E 2 μ) {s : Set α} (hs : MeasurableSet s) :
    maskValue v hs =ᵐ[μ] s.indicator v :=
  ((Lp.memLp v).indicator hs.nullMeasurableSet).coeFn_toLp

private def mask {s : Set α} (hs : MeasurableSet s) : Lp H.E 2 μ →L[ℂ] Lp H.E 2 μ :=
  let L : Lp H.E 2 μ →ₗ[ℂ] Lp H.E 2 μ :=
    { toFun := fun v => maskValue v hs
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [maskValue_ae (u+v) hs, maskValue_ae u hs, maskValue_ae v hs,
          Lp.coeFn_add u v, Lp.coeFn_add (maskValue u hs) (maskValue v hs)] with a ha hu hv hab hsum
        change maskValue (u+v) hs a = (maskValue u hs + maskValue v hs) a
        rw [ha, hsum, Pi.add_apply, hu, hv]
        by_cases h : a ∈ s
        · simpa only [Set.indicator_of_mem h, Pi.add_apply] using hab
        · simp only [Set.indicator_of_notMem h, add_zero]
      map_smul' := by
        intro z v
        apply Lp.ext
        filter_upwards [maskValue_ae (z • v) hs, maskValue_ae v hs, Lp.coeFn_smul z v,
          Lp.coeFn_smul z (maskValue v hs)] with a ha hv hz hsmul
        change maskValue (z • v) hs a = (z • maskValue v hs) a
        rw [ha, hsmul, Pi.smul_apply, hv]
        by_cases h : a ∈ s
        · simpa only [Set.indicator_of_mem h, Pi.smul_apply] using hz
        · simp only [Set.indicator_of_notMem h, smul_zero] }
  L.mkContinuous 1 fun v => by
    change ‖maskValue v hs‖ ≤ 1 * ‖v‖
    rw [maskValue, Lp.norm_toLp, Lp.norm_def, one_mul]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top v) (eLpNorm_indicator_le v hs.nullMeasurableSet)

open private spectralOfEvents finiteUnion finiteUnion_measurable from QG.Spectral.Sectors

/-- Multiplication by the joint indicator gives a projection-valued measure
on the full vector-valued coefficient space. The displayed density is
with respect to the supplied analysis measure. -/
theorem coefficientSpectral (U : K.E ≃ₗᵢ[ℂ] Lp H.E 2 μ)
    (q : α → X) (hq : Measurable q) :
    ∃ σ : Spectral K X,
      (∀ s, MeasurableSet s → ∀ v : K.E, U (σ.P s v) =ᵐ[μ] (q ⁻¹' s).indicator (U v)) ∧
      ∀ s, MeasurableSet s → ∀ v : K.E,
        σ.law v s = ∫⁻ a in q ⁻¹' s, ‖U v a‖ₑ ^ (2 : ℝ) ∂μ := by
  let P (s : Set X) : Op K := if h : MeasurableSet s then
    U.symm.toLinearIsometry.toContinuousLinearMap.comp
      ((mask (hq h)).comp U.toLinearIsometry.toContinuousLinearMap) else 0
  have hp (s : Set X) (hs : MeasurableSet s) (v : K.E) :
      U (P s v) =ᵐ[μ] (q ⁻¹' s).indicator (U v) := by
    rw [show P s = _ from dite_eq_left hs]
    change U (U.symm (mask (hq hs) (U v))) =ᵐ[μ] _
    rw [U.apply_symm_apply]
    exact maskValue_ae (U v) (hq hs)
  have hsym (s : Set X) (hs : MeasurableSet s) : IsSelfAdjoint (P s) := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro v w
    rw [← U.inner_map_map, ← U.inner_map_map, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hp s hs v, hp s hs w] with a hv hw
    change ⟪U (P s v) a, U w a⟫_ℂ = ⟪U v a, U (P s w) a⟫_ℂ
    rw [hv, hw]
    by_cases h : q a ∈ s <;> simp [Set.indicator, h]
  have hunit : P univ = 1 := by
    ext v
    apply U.injective
    apply Lp.ext
    simpa only [Set.preimage_univ, Set.indicator_univ, one_apply_eq_self] using hp univ MeasurableSet.univ v
  have hinter (s t : Set X) (hs : MeasurableSet s) (ht : MeasurableSet t) :
      P (s ∩ t) = P s * P t := by
    ext v
    apply U.injective
    apply Lp.ext
    change ∀ᵐ a ∂μ, U (P (s ∩ t) v) a = U (P s (P t v)) a
    filter_upwards [hp (s ∩ t) (hs.inter ht) v, hp s hs (P t v), hp t ht v] with a hst hsa hta
    by_cases h : q a ∈ s <;> by_cases h' : q a ∈ t <;> simp [hst, hsa, hta, Set.indicator, h, h']
  let E : Events K X := ⟨P, hunit, hsym, hinter⟩
  have he : E.P ∅ = 0 := by
    ext v
    apply U.injective
    apply Lp.ext
    change ∀ᵐ a ∂μ, U (P ∅ v) a = U ((0 : Op K) v) a
    rw [zero_apply, map_zero]
    filter_upwards [hp ∅ MeasurableSet.empty v, Lp.coeFn_zero H.E 2 μ] with a ha hz
    simpa only [Set.preimage_empty, Set.indicator_empty, Pi.zero_apply, hz] using ha
  have hu (s t : Set X) (hs : MeasurableSet s) (ht : MeasurableSet t) (hd : Disjoint s t) :
      E.P (s ∪ t) = E.P s + E.P t := by
    ext v
    apply U.injective
    apply Lp.ext
    change ∀ᵐ a ∂μ, U (P (s ∪ t) v) a = U (P s v + P t v) a
    rw [map_add]
    filter_upwards [hp (s ∪ t) (hs.union ht) v, hp s hs v, hp t ht v,
      Lp.coeFn_add (U (P s v)) (U (P t v))] with a hst hsa hta hab
    rw [hst, hab, Pi.add_apply, hsa, hta]
    by_cases h : q a ∈ s
    · have h' := Set.disjoint_left.mp hd h
      simp [Set.indicator, h, h']
    · by_cases h' : q a ∈ t <;> simp [Set.indicator, h, h']
  have hmass (s : Set X) (hs : MeasurableSet s) (v : K.E) :
      ENNReal.ofReal (‖P s v‖^2) = ∫⁻ a in q ⁻¹' s, ‖U v a‖ₑ ^ (2 : ℝ) ∂μ := by
    rw [← U.norm_map, ofReal_norm_sq_L2, ← lintegral_indicator (hq hs)]
    apply lintegral_congr_ae
    filter_upwards [hp s hs v] with a ha
    rw [ha]
    by_cases h : q a ∈ s <;> simp [Set.indicator, h]
  have hl (D : ℕ → Set X) (hd : ∀ n, MeasurableSet (D n))
      (hj : Pairwise (fun i j => Disjoint (D i) (D j))) (v : K.E) :
      Tendsto (fun s : Finset ℕ => E.P (finiteUnion D s) v) atTop (𝓝 (E.P (⋃ n, D n) v)) := by
    let ν : Measure X := (μ.withDensity fun a => ‖U v a‖ₑ ^ (2 : ℝ)).map q
    have hμ (s : Set X) (hs : MeasurableSet s) : ν s = ENNReal.ofReal (‖E.P s v‖ ^ 2) := by
      dsimp only [ν]
      rw [Measure.map_apply hq hs, withDensity_apply _ (hq hs), ← hmass s hs]
    have : IsFiniteMeasure ν := ⟨by rw [hμ _ MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩
    have hmReal (s : Set X) (hs : MeasurableSet s) : ν.real s = ‖E.P s v‖ ^ 2 := by
      rw [measureReal_def, hμ s hs, ENNReal.toReal_ofReal (sq_nonneg _)]
    have hm := MeasurableSet.iUnion hd
    have hsum : HasSum (fun n => ν (D n)) (ν (⋃ n, D n)) := by
      rw [measure_iUnion hj hd]
      exact ENNReal.summable.hasSum
    have hlim : Tendsto (fun s => ν.real (finiteUnion D s)) atTop (𝓝 (ν.real (⋃ n, D n))) := by
      apply ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hsum).congr
      intro s
      rw [measureReal_def, show ν (finiteUnion D s) = ∑ n ∈ s, ν (D n) from
        measure_biUnion_finset (fun _ _ _ _ hij => hj hij) (fun n _ => hd n)]
      rfl
    rw [tendsto_iff_dist_tendsto_zero]
    have hsubset (s : Finset ℕ) : finiteUnion D s ⊆ ⋃ n, D n :=
      Set.iUnion₂_subset fun n _ => Set.subset_iUnion D n
    simp only [E.nested (finiteUnion_measurable hd _) hm (hsubset _), ← hmReal _ hm,
      ← hmReal _ (finiteUnion_measurable hd _)]
    simpa using ((tendsto_const_nhds (x := ν.real (⋃ n, D n))).sub hlim).sqrt
  let σ := spectralOfEvents E he hu hl
  refine ⟨σ, hp, fun s hs v => ?_⟩
  have hm := σ.mass v s hs
  change (σ.law v).real s = ‖P s v‖^2 at hm
  rw [← hmass s hs v, ← hm, measureReal_def, ENNReal.ofReal_toReal (by
    let := σ.finite v
    exact measure_ne_top _ _)]

end Coefficients

section Extension

variable {H K : Hilbert} {X : Type} [MeasurableSpace X] (V : Iso K H)
  (σ : Spectral K X) (dormant : X)

private abbrev incl := V.toContinuousLinearMap
private abbrev unused : Op H := 1 - (incl V).comp (incl V).adjoint
private abbrev live (s : Set X) : Op H := (incl V).comp ((σ.P s).comp (incl V).adjoint)

private theorem adjoint_comp_incl : (incl V).adjoint.comp (incl V) = 1 := by
  ext v
  exact adjointIso V v

private theorem live_apply (s : Set X) (v : K.E) : live V σ s (V v) = V (σ.P s v) := by
  change V (σ.P s ((incl V).adjoint (V v))) = _
  rw [adjointIso V]

private theorem unused_on_live (v : K.E) : unused V (V v) = 0 := by
  change V v - V ((incl V).adjoint (V v)) = 0
  rw [adjointIso V, sub_self]

private theorem adjoint_on_unused (v : H.E) : (incl V).adjoint (unused V v) = 0 := by
  change (incl V).adjoint (v - V ((incl V).adjoint v)) = 0
  rw [map_sub, adjointIso V, sub_self]

private theorem unused_idempotent (v : H.E) : unused V (unused V v) = unused V v := by
  change unused V v - V ((incl V).adjoint (unused V v)) = unused V v
  rw [adjoint_on_unused V, map_zero, sub_zero]

private def event (s : Set X) : Op H :=
  live V σ s + if dormant ∈ s then unused V else 0

private theorem event_apply (s : Set X) (v : H.E) :
    event V σ dormant s v =
      V (σ.P s ((incl V).adjoint v)) + if dormant ∈ s then unused V v else 0 := by
  by_cases h : dormant ∈ s <;> simp [event, h, comp_apply]

private theorem event_on_live (s : Set X) (v : K.E) :
    event V σ dormant s (V v) = V (σ.P s v) := by
  rw [event_apply, adjointIso V, unused_on_live V]
  split <;> rw [add_zero]

private theorem event_on_unused (s : Set X) (v : H.E) :
    event V σ dormant s (unused V v) = if dormant ∈ s then unused V v else 0 := by
  rw [event_apply, adjoint_on_unused V, map_zero, map_zero, zero_add, unused_idempotent V]

private def extendedEvents : Events H X where
  P := event V σ dormant
  unit := by
    ext v
    rw [event_apply, σ.unit, one_apply_eq_self, ite_eq_left (Set.mem_univ dormant)]
    change V ((incl V).adjoint v) + (v - V ((incl V).adjoint v)) = v
    abel
  symm s hs := by
    have hLive : IsSelfAdjoint (live V σ s) := by
      change (live V σ s).adjoint = live V σ s
      simp only [adjoint_comp, adjoint_adjoint, (σ.symm s hs).adjoint_eq, comp_assoc]
    have hUnused : IsSelfAdjoint (unused V) := by
      change star (1 - (incl V).comp (incl V).adjoint) = _
      rw [star_sub, star_one, star_eq_adjoint, adjoint_comp, adjoint_adjoint]
    by_cases h : dormant ∈ s
    · rw [event, ite_eq_left h]
      exact hLive.add hUnused
    · rw [event, ite_eq_right h, add_zero]
      exact hLive
  inter s t hs ht := by
    ext v
    change event V σ dormant (s ∩ t) v = event V σ dormant s (event V σ dormant t v)
    conv_rhs => rw [event_apply V σ dormant t, map_add, event_on_live]
    rw [event_apply V σ dormant (s ∩ t), σ.inter s t hs ht, mul_apply_eq_comp]
    have hsplit : event V σ dormant s (if dormant ∈ t then unused V v else 0) =
        if dormant ∈ t then (if dormant ∈ s then unused V v else 0) else 0 := by
      split
      · exact event_on_unused V σ dormant s v
      · exact map_zero _
    rw [hsplit]
    by_cases h : dormant ∈ s <;> by_cases h' : dormant ∈ t <;>
      simp only [Set.mem_inter_iff, h, h', true_and, false_and, ite_true, ite_false]

private theorem extendedEvents_empty : (extendedEvents V σ dormant).P ∅ = 0 := by
  have hEmpty : σ.P ∅ = 0 := by
    ext u
    exact (lawZero σ MeasurableSet.empty u).mp (measure_empty : σ.law u ∅ = 0)
  ext v
  change event V σ dormant ∅ v = 0
  rw [event_apply, hEmpty]
  simp

private theorem extendedEvents_add (D : ℕ → Set X) (hd : ∀ n, MeasurableSet (D n))
    (hj : Pairwise (fun i j => Disjoint (D i) (D j))) (v : H.E) :
    HasSum (fun n => (extendedEvents V σ dormant).P (D n) v)
      ((extendedEvents V σ dormant).P (⋃ n, D n) v) := by
  have h := (σ.add D hd hj ((incl V).adjoint v)).mapL (incl V)
  have hk : HasSum (fun n => if dormant ∈ D n then unused V v else 0)
      (if dormant ∈ ⋃ n, D n then unused V v else 0) := by
    by_cases hm : dormant ∈ ⋃ n, D n
    · obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hm
      rw [ite_eq_left hm]
      have hSingle : HasSum (fun n => if dormant ∈ D n then unused V v else 0)
          (if dormant ∈ D a then unused V v else 0) := by
        apply hasSum_single a
        intro i hi
        rw [ite_eq_right (fun h => (Set.disjoint_left.mp (hj hi)) h ha)]
      simpa only [ite_eq_left ha] using hSingle
    · have hz (n : ℕ) : dormant ∉ D n := fun hn => hm (Set.mem_iUnion.mpr ⟨n, hn⟩)
      simp only [ite_eq_right hm, ite_eq_right (hz _)]
      exact hasSum_zero
  have h' : HasSum (fun n => V (σ.P (D n) ((incl V).adjoint v)))
      (V (σ.P (⋃ n, D n) ((incl V).adjoint v))) := h
  simp only [extendedEvents, event_apply]
  exact h'.add hk

/-- Carry the coefficient PVM to the reserved physical late range and put
the orthogonal complement at the dormant label. No compression is
required to be projection-valued on the original input range. -/
def extendedSpectral : Spectral H X := by
  let E := extendedEvents V σ dormant
  have hEmpty := extendedEvents_empty V σ dormant
  have hAdd := extendedEvents_add V σ dormant
  let laws := fun v => (scalarLaw E hEmpty hAdd v).choose
  exact PVM.spectral ⟨E, hAdd, laws,
    fun v => (scalarLaw E hEmpty hAdd v).choose_spec.1,
    fun v => (scalarLaw E hEmpty hAdd v).choose_spec.2⟩

theorem extendedSpectral_on_live (s : Set X) (v : K.E) :
    (extendedSpectral V σ dormant).P s (V v) = V (σ.P s v) :=
  event_on_live V σ dormant s v

theorem extendedSpectral_law (s : Set X) (hs : MeasurableSet s) (v : K.E) :
    ((extendedSpectral V σ dormant).law (V v)).real s = (σ.law v).real s := by
  rw [(extendedSpectral V σ dormant).mass _ _ hs, σ.mass _ _ hs, extendedSpectral_on_live,
    V.norm_map]

/-- Any coefficient event reduces the full ambient resolution after the
physical inclusion. This is the axiom needed for the positive half. -/
theorem extendedSpectral_reduces (s t : Set X) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    Commute (live V σ s) ((extendedSpectral V σ dormant).P t) := by
  change live V σ s * event V σ dormant t = event V σ dormant t * live V σ s
  ext v
  change live V σ s (event V σ dormant t v) =
    event V σ dormant t (V (σ.P s ((incl V).adjoint v)))
  rw [event_on_live V σ dormant, event_apply, map_add, live_apply]
  have hz : live V σ s (if dormant ∈ t then unused V v else 0) = 0 := by
    split
    · change V (σ.P s ((incl V).adjoint (unused V v))) = 0
      rw [adjoint_on_unused V, map_zero, map_zero]
    · exact map_zero _
  rw [hz, add_zero]
  exact congrArg (fun y => V y) (DFunLike.congr_fun
    ((σ.inter s t hs ht).symm.trans ((congrArg σ.P (Set.inter_comm s t)).trans
      (σ.inter t s ht hs))) ((incl V).adjoint v))

end Extension

/-- The support of the smooth mass hat is contained in the radius-5/4
window. This spacing estimate excludes the omitted nonpositive mass
centres throughout the ordinary energy band once the dyad is at least 3. -/
theorem positive_mass_spacing (s : Schedule) {j : ℕ} (hj : 3 ≤ j) :
    (5/4 : ℝ) * BH.weight s j ≤ r j / 2 := by
  have hr : 8 ≤ r j := by
    unfold r
    simpa only [show (2 : ℝ)^3 = 8 by norm_num] using
      (pow_le_pow_right₀ (show 1 ≤ (2 : ℝ) by norm_num) hj)
  have hnr : 0 ≤ r j := by linarith
  have hm : (0 : ℝ) ≤ s.m j := Nat.cast_nonneg _
  have hexp : (1 / ((s.m j : ℝ) + 16)) * 2 ≤ 1/2 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hw : BH.weight s j ≤ Real.sqrt (r j) := by
    unfold BH.weight gain
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnr, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by simpa using hexp)
  have hroot : 5/2 ≤ Real.sqrt (r j) := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hnr]
    linarith
  have hh := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg (r j))
  have hs := Real.sq_sqrt hnr
  nlinarith only [hw, hh, hs]

/-- No nonpositive mass centre contributes under the checked live-dyad
spacing. This is a design-side inequality at the chosen floor. -/
theorem tent_zero_of_abs_ge {a : ℝ} (ha : 5/4 ≤ |a|) : tent a = 0 := by
  have he : (fun u : ℝ => max (1 - |a - u|) 0 * baseBump (4*u)) = 0 := by
    funext u
    by_cases h : |4*u| < 1
    · rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (4:ℝ))] at h
      have htri : |a| ≤ |a-u| + |u| := by
        simpa only [sub_add_cancel] using abs_add_le (a-u) u
      rw [max_eq_right (by linarith), zero_mul]
      rfl
    · simp only [baseBump, ite_eq_right h, mul_zero, Pi.zero_apply]
  rw [tent, he]
  change Real.sqrt ((∫ u : ℝ, (0 : ℝ)) / _) = 0
  simp

theorem nonpositive_centre_zero (s : Schedule) {j : ℕ} (hj : 3 ≤ j)
    {b e : ℝ} (hb : b ≤ 0) (he : r j / 2 ≤ e) :
    tent ((e-b)/BH.weight s j) = 0 := by
  have hW : 0 < BH.weight s j := by unfold BH.weight gain r; positivity
  have h := positive_mass_spacing s hj
  apply tent_zero_of_abs_ge
  have hpos : 0 ≤ (e-b)/BH.weight s j := by
    apply div_nonneg _ hW.le
    have hr : 0 ≤ r j := by unfold r; positivity
    linarith
  rw [abs_of_nonneg hpos, le_div_iff₀ hW]
  linarith

section ClockCoefficients

variable (j : ℕ)

abbrev Coordinates := Bool × Keys B j × ℝ

private def ageBranch (k : Bool × Keys B j) (u : ℝ) : Coordinates B j := (k.1,k.2,u)

private theorem ageBranch_measurable (k : Bool × Keys B j) : Measurable (ageBranch B j k) :=
  measurable_const.prodMk (measurable_const.prodMk measurable_id)

def coefficientMeasure : Measure (Coordinates B j) :=
  Measure.sum fun k : Bool × Keys B j => (volume.restrict (positiveAges B j)).map (ageBranch B j k)

private def recorded (a : Coordinates B j) : Bool × ClockLabel := (a.1,label B j a.2.1 a.2.2)

private theorem recorded_measurable : Measurable (recorded B j) := by
  change Measurable (fun a : Coordinates B j => (a.1, ((j, a.2.1.val.1, a.2.1.val.2), a.2.2)))
  have hp : Measurable (fun a : Coordinates B j => a.2.1.val) :=
    measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)
  exact measurable_fst.prodMk ((measurable_const.prodMk
    ((measurable_fst.comp hp).prodMk (measurable_snd.comp hp))).prodMk
      (measurable_snd.comp measurable_snd))

def positiveRead (y : ℝ → x.H.E) (a : Coordinates B j) : x.H.E :=
  if a.1 then analysed B.clock B.Y.Z j a.2.1.val.1 a.2.1.val.2 y a.2.2 else 0

private theorem actual_coefficient_mass (hFloor : B.clock.s.floor ≤ j)
    (t : ℝ) (v : x.H.E) {y : ℝ → x.H.E} (hy : LineFibre B.clock j (blockVector B.clock j v) y)
    (z : Lp x.H.E 2 (coefficientMeasure B j))
    (hRead : z =ᵐ[coefficientMeasure B j] positiveRead B j y)
    {U : Set ClockLabel} (hU : MeasurableSet U) :
    (∫⁻ a in (recorded B j) ⁻¹' (Prod.snd ⁻¹' U), ‖z a‖ₑ ^ (2 : ℝ) ∂coefficientMeasure B j) =
      B.Y.μ t v {l | l.1 = j ∧ (ScalarModel.BH.IdleLaw.key l, t-shift l) ∈ U} := by
  let S := recorded B j ⁻¹' (Prod.snd ⁻¹' U)
  have hS : MeasurableSet S := recorded_measurable B j (measurable_snd hU)
  rw [actualLaw_joint_event B hFloor t v hy hU, ← lintegral_indicator hS]
  let D := volume.restrict (positiveAges B j)
  change (∫⁻ a, S.indicator (fun a => ‖z a‖ₑ ^ (2 : ℝ)) a
    ∂Measure.sum (fun k : Bool × Keys B j => D.map (ageBranch B j k))) = _
  rw [lintegral_sum_measure, ENNReal.tsum_prod']
  have hCore (k : Bool × Keys B j) :
      ∫⁻ a, S.indicator (fun a => ‖z a‖ₑ ^ (2 : ℝ)) a ∂D.map (ageBranch B j k) =
      ∫⁻ u in label B j k.2 ⁻¹' U, ‖positiveRead B j y (ageBranch B j k u)‖ₑ ^ (2 : ℝ) ∂D := by
    have hle : D.map (ageBranch B j k) ≤ coefficientMeasure B j :=
      Measure.le_sum (fun e : Bool × Keys B j => D.map (ageBranch B j e)) k
    have hZm := (Lp.aestronglyMeasurable z).mono_measure hle
    have hν := (hZm.enorm.pow_const (2 : ℝ)).indicator hS
    rw [lintegral_map' hν (ageBranch_measurable B j k).aemeasurable,
      ← lintegral_indicator (label_measurable B j k.2 hU)]
    apply lintegral_congr_ae
    have hYe := ae_eq_comp (ageBranch_measurable B j k).aemeasurable (hRead.filter_mono (ae_mono hle))
    filter_upwards [hYe] with u hu
    change z (ageBranch B j k u) = positiveRead B j y (ageBranch B j k u) at hu
    have hmem : ageBranch B j k u ∈ S ↔ label B j k.2 u ∈ U := Iff.rfl
    by_cases h : label B j k.2 u ∈ U <;>
      simp [Set.indicator, h, hmem, hu]
  have hTrue (p : Keys B j) :
      ∫⁻ u in label B j p ⁻¹' U, ‖positiveRead B j y (ageBranch B j (true,p) u)‖ₑ ^ (2 : ℝ) ∂D =
      ENNReal.ofReal (∫ u in label B j p ⁻¹' U ∩ positiveAges B j,
        ‖analysed B.clock B.Y.Z j p.val.1 p.val.2 y u‖^2) := by
    let g := analysed B.clock B.Y.Z j p.val.1 p.val.2 y
    let k := (true,p)
    have hle : D.map (ageBranch B j k) ≤ coefficientMeasure B j :=
      Measure.le_sum (fun e : Bool × Keys B j => D.map (ageBranch B j e)) k
    have hZm := (Lp.memLp z).mono_measure hle
    have hZ : MemLp (z ∘ ageBranch B j k) 2 D :=
      hZm.comp_of_map (ageBranch_measurable B j k).aemeasurable
    have hYe := ae_eq_comp (ageBranch_measurable B j k).aemeasurable (hRead.filter_mono (ae_mono hle))
    have hg : MemLp g 2 D := MemLp.ae_eq (by
      filter_upwards [hYe] with u hu
      change z (ageBranch B j k u) = positiveRead B j y (ageBranch B j k u) at hu
      simpa [g, k, positiveRead, ageBranch] using hu) hZ
    let E := label B j p ⁻¹' U ∩ positiveAges B j
    have hr : D.restrict (label B j p ⁻¹' U) = volume.restrict E :=
      Measure.restrict_restrict (label_measurable B j p hU)
    have hgE : MemLp g 2 (volume.restrict E) := by
      rw [← hr]
      exact hg.mono_measure Measure.restrict_le_self
    rw [hr, ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm hgE.aestronglyMeasurable).mp hgE)
      (Eventually.of_forall fun a => sq_nonneg ‖g a‖)]
    apply lintegral_congr
    intro a
    change ‖g a‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖g a‖^2)
    rw [show (‖g a‖ₑ : ℝ≥0∞) ^ (2 : ℝ) = (‖g a‖ₑ : ℝ≥0∞) ^ (2 : ℕ) from
      ENNReal.rpow_natCast _ 2, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [hCore]
  rw [tsum_fintype, Fintype.sum_bool]
  have hFalse (p : Keys B j) :
      ∫⁻ u in label B j p ⁻¹' U, ‖positiveRead B j y (ageBranch B j (false,p) u)‖ₑ ^ (2 : ℝ) ∂D = 0 := by
    simp [positiveRead, ageBranch]
  simp only [hFalse, tsum_zero, add_zero]
  exact tsum_congr hTrue

end ClockCoefficients

section Physical

variable (j : ℕ)

private def positiveEvent : Set (Bool × ClockLabel) := Prod.fst ⁻¹' {true}

private theorem positiveEvent_measurable : MeasurableSet positiveEvent :=
  measurable_fst (measurableSet_singleton true)

/-- The physical fill of the two-sided late clock. The positive label
coordinates on its original subprojection are exactly the analysed
coefficients. The reserve in the late half is used to complete this
isometry, preserving the actual initial projection. -/
structure PhysicalCoordinates where
  K : Hilbert
  coordinates : K.E ≃ₗᵢ[ℂ] Lp x.H.E 2 (coefficientMeasure B j)
  place : Iso K x.H
  full : (incl place).comp (incl place).adjoint = lateProjection B.clock j
  positive : ∀ v, signedLateProjection B true j v =
    place (coordinates.symm (mask (recorded_measurable B j positiveEvent_measurable)
      (coordinates ((incl place).adjoint v))))
  original : ∀ v : x.H.E, ∃ y : ℝ → x.H.E,
    LineFibre B.clock j (blockVector B.clock j v) y ∧
    coordinates ((incl place).adjoint
      (initialLateProjection B j (ScalarModel.BH.IdleLaw.lateInput f v))) =ᵐ[coefficientMeasure B j]
      positiveRead B j y

variable (C : PhysicalCoordinates B j)

private def coefficientResolution : Spectral C.K (Bool × ClockLabel) :=
  (coefficientSpectral C.coordinates (recorded B j) (recorded_measurable B j)).choose

private theorem coefficientResolution_ae {s : Set (Bool × ClockLabel)} (hs : MeasurableSet s)
    (v : C.K.E) :
    C.coordinates ((coefficientResolution B j C).P s v) =ᵐ[coefficientMeasure B j]
      (recorded B j ⁻¹' s).indicator (C.coordinates v) :=
  (coefficientSpectral C.coordinates (recorded B j) (recorded_measurable B j)).choose_spec.1 s hs v

private theorem coefficientResolution_mask {s : Set (Bool × ClockLabel)} (hs : MeasurableSet s)
    (v : C.K.E) :
    (coefficientResolution B j C).P s v =
      C.coordinates.symm (mask (recorded_measurable B j hs) (C.coordinates v)) := by
  apply C.coordinates.injective
  rw [C.coordinates.apply_symm_apply]
  apply Lp.ext
  exact (coefficientResolution_ae B j C hs v).trans
    (maskValue_ae (C.coordinates v) (recorded_measurable B j hs)).symm

private def dormantMark : Bool × ClockLabel := (false,((j,0,0),0))

/-- The physical full-space projection measure has one joint setting/age
label per coefficient, with the unused complement at a dormant label. -/
def resolution : Spectral x.H ClockLabel :=
  (marginal (extendedSpectral C.place (coefficientResolution B j C) (dormantMark j))
    measurable_snd).spectral

theorem resolution_positive {s : Set ClockLabel} (hs : MeasurableSet s) :
    Commute (signedLateProjection B true j) ((resolution B j C).P s) := by
  have hPositive : signedLateProjection B true j =
      live C.place (coefficientResolution B j C) positiveEvent := by
    ext v
    rw [C.positive]
    change _ = C.place ((coefficientResolution B j C).P positiveEvent ((incl C.place).adjoint v))
    rw [coefficientResolution_mask B j C positiveEvent_measurable]
  rw [hPositive]
  exact extendedSpectral_reduces C.place (coefficientResolution B j C) _ _ _
    positiveEvent_measurable (measurable_snd hs)

theorem resolution_full {s : Set ClockLabel} (hs : MeasurableSet s) :
    Commute (lateProjection B.clock j) ((resolution B j C).P s) := by
  rw [← C.full]
  have he : live C.place (coefficientResolution B j C) univ =
      (incl C.place).comp (incl C.place).adjoint := by
    ext v
    change C.place ((coefficientResolution B j C).P univ ((incl C.place).adjoint v)) = _
    rw [(coefficientResolution B j C).unit, one_apply_eq_self]
    rfl
  rw [← he]
  exact extendedSpectral_reduces C.place (coefficientResolution B j C) _ _ _
    MeasurableSet.univ (measurable_snd hs)

/-- The actual diagonal at a reference date on the unchanged physical
initial projection. The coefficient law and the measured law compare
as scalar measures before taking their real values. -/
theorem resolution_diagonal (hFloor : B.clock.s.floor ≤ j) (t : ℝ) (v : x.H.E)
    {s : Set ClockLabel} (hs : MeasurableSet s) :
    ((resolution B j C).law (initialLateProjection B j (ScalarModel.BH.IdleLaw.lateInput f v))).real s =
      (B.Y.μ t v).real {l | l.1 = j ∧ (ScalarModel.BH.IdleLaw.key l, t-shift l) ∈ s} := by
  let z := initialLateProjection B j (ScalarModel.BH.IdleLaw.lateInput f v)
  let a := (incl C.place).adjoint z
  have hz : signedLateProjection B true j z = z :=
    DFunLike.congr_fun (initialLateProjection_positive B j) (ScalarModel.BH.IdleLaw.lateInput f v)
  have hRealized : C.place a = z := by
    calc
      _ = C.place ((incl C.place).adjoint (signedLateProjection B true j z)) := by rw [hz]
      _ = signedLateProjection B true j z := by rw [C.positive, adjointIso C.place]
      _ = z := hz
  obtain ⟨y, hy, hRead⟩ := C.original v
  let σ := coefficientResolution B j C
  let τ := extendedSpectral C.place σ (dormantMark j)
  change ((τ.law z).map Prod.snd).real s = _
  rw [measureReal_def, Measure.map_apply measurable_snd hs]
  change (τ.law z).real (Prod.snd ⁻¹' s) = _
  rw [← hRealized, extendedSpectral_law C.place σ _ _ (measurable_snd hs), measureReal_def]
  have hσ := (coefficientSpectral C.coordinates (recorded B j) (recorded_measurable B j)).choose_spec.2
    (Prod.snd ⁻¹' s) (measurable_snd hs) a
  change σ.law a (Prod.snd ⁻¹' s) = _ at hσ
  rw [hσ, actual_coefficient_mass B j hFloor t v hy _ hRead hs]
  rfl

end Physical

section Symmetry

open private mateAddHom from QG.Scalar.BlackHoles.Binding.Vacancies.Shift

variable (j : ℕ) (C : PhysicalCoordinates B j)

private abbrev physicalMate : x.H.E →+ x.H.E := mateAddHom x.θ.boundary.symmetry

/-- Reflection passes through the physical placement and its orthogonal
coordinates. In the coefficient space it exchanges the two sides and
commutes with cuts on the common label and age. -/
structure MateTransport where
  coefficientMate : C.K.E →+ C.K.E
  place : ∀ v, physicalMate (C.place v) = C.place (coefficientMate v)
  read : ∀ v, (incl C.place).adjoint (physicalMate v) =
    coefficientMate ((incl C.place).adjoint v)
  label : ∀ s : Set ClockLabel, ∀ hs : MeasurableSet s, ∀ v,
    let cut := fun a => C.coordinates.symm (mask
      (recorded_measurable B j (measurable_snd hs)) (C.coordinates a))
    cut (coefficientMate v) = coefficientMate (cut v)

theorem resolution_mate (M : MateTransport B j C) {s : Set ClockLabel} (hs : MeasurableSet s)
    (v : x.H.E) :
    (resolution B j C).P s (IdleLaw.mate x v) =
      IdleLaw.mate x ((resolution B j C).P s v) := by
  let σ := coefficientResolution B j C
  let E : Set (Bool × ClockLabel) := Prod.snd ⁻¹' s
  change event C.place σ (dormantMark j) E (physicalMate v) =
    physicalMate (event C.place σ (dormantMark j) E v)
  rw [event_apply, event_apply, map_add, M.read]
  have hp (a : C.K.E) : σ.P E (M.coefficientMate a) = M.coefficientMate (σ.P E a) := by
    change (coefficientResolution B j C).P E _ = M.coefficientMate ((coefficientResolution B j C).P E a)
    rw [coefficientResolution_mask B j C (measurable_snd hs),
      coefficientResolution_mask B j C (measurable_snd hs)]
    exact M.label s hs a
  rw [hp, M.place]
  congr 1
  split
  · change physicalMate v - C.place ((incl C.place).adjoint (physicalMate v)) =
      physicalMate (v - C.place ((incl C.place).adjoint v))
    rw [map_sub, M.read, M.place]
  · exact (map_zero physicalMate).symm

private theorem resolution_dyad_zero (v : x.H.E) :
    (resolution B j C).P {y : ClockLabel | y.1.1 ≠ j} v = 0 := by
  let E : Set (Bool × ClockLabel) := Prod.snd ⁻¹' {y : ClockLabel | y.1.1 ≠ j}
  have hE : MeasurableSet E :=
    measurable_snd ((measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_const).compl)
  have hz (v : C.K.E) : (coefficientResolution B j C).P E v = 0 := by
    apply C.coordinates.injective
    apply Lp.ext
    rw [map_zero]
    filter_upwards [coefficientResolution_ae B j C hE v,
      Lp.coeFn_zero x.H.E 2 (coefficientMeasure B j)] with a ha hb
    have hn : a ∉ recorded B j ⁻¹' E := by simp [E, recorded, label]
    rw [ha, hb, Set.indicator_of_notMem hn, Pi.zero_apply]
  change event C.place (coefficientResolution B j C) (dormantMark j) E v = 0
  rw [event_apply, hz, map_zero]
  simp [E, dormantMark]

theorem resolution_labels (v : x.H.E) :
    ∀ᵐ y ∂(resolution B j C).law v, y.1.1 = j := by
  have hm : MeasurableSet {y : ClockLabel | y.1.1 ≠ j} :=
    (measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_const).compl
  exact ae_iff.mpr ((lawZero (resolution B j C) hm v).mpr (resolution_dyad_zero B j C v))

/-- The finite floor choice is visible at the canonical consumer. No
diagonal statement is moved to a smaller initial projection. -/
theorem diagonal_at_constructed_floor (floor : 3 ≤ B.clock.s.floor)
    (liveScale : B.clock.s.floor ≤ j) (t : ℝ) (v : x.H.E)
    {s : Set ClockLabel} (hs : MeasurableSet s) :
    (5/4 : ℝ) * BH.weight B.clock.s j ≤ r j / 2 ∧
    ((resolution B j C).law (initialLateProjection B j (ScalarModel.BH.IdleLaw.lateInput f v))).real s =
      (B.Y.μ t v).real {l | l.1 = j ∧ (ScalarModel.BH.IdleLaw.key l, t-shift l) ∈ s} :=
  ⟨positive_mass_spacing B.clock.s (floor.trans liveScale),
    resolution_diagonal B j C liveScale t v hs⟩

end Symmetry

section Normalization

open private boundedNormSq from QG.Spectral.Continuous

/-- A bounded Borel square partition, on the spectral law of the supplied
vector, gives an exact isometric analysis in the summed norms. -/
theorem spectral_square_partition {H : Hilbert} {ι : Type} [Countable ι]
    (S : Spectrum H) (w : ι → ℝ → ℂ) (hw : ∀ i, IsBoundedBorel (w i)) (v : H.E)
    (hp : ∀ᵐ e ∂S.law v, ∑' i, ENNReal.ofReal (‖w i e‖^2) = 1) :
    HasSum (fun i => ‖S.bounded (w i) v‖^2) (‖v‖^2) := by
  let _ := S.finite v
  let a (i : ι) : ℝ := ‖S.bounded (w i) v‖^2
  have hMeas (i : ι) : Measurable (fun e => ENNReal.ofReal (‖w i e‖^2)) :=
    ENNReal.measurable_ofReal.comp ((hw i).1.norm.pow_const 2)
  have ha (i : ι) : ENNReal.ofReal (a i) = ∫⁻ e, ENNReal.ofReal (‖w i e‖^2) ∂S.law v := by
    have hi : MemLp (w i) 2 (S.law v) := bbLp _ (hw i)
    dsimp only [a]
    rw [boundedNormSq S (hw i),
      ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi)
        (Eventually.of_forall fun e => sq_nonneg ‖w i e‖)]
  have he : (∑' i, ENNReal.ofReal (a i)) = ENNReal.ofReal (‖v‖^2) := by
    simp_rw [ha]
    rw [← lintegral_tsum (fun i => (hMeas i).aemeasurable), lintegral_congr_ae hp,
      lintegral_const, one_mul, ← lawMass S v, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hFinite : (∑' i, ENNReal.ofReal (a i)) ≠ ∞ :=
    he.trans_ne ENNReal.ofReal_ne_top
  have hSum : Summable a := by
    have hFinite' : (∑' i, ((Real.toNNReal (a i) : ℝ≥0) : ℝ≥0∞)) ≠ ∞ := hFinite
    have h := ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hFinite'
    have ha' (i : ι) : (0 : ℝ) ≤ a i := sq_nonneg _
    simpa only [Real.coe_toNNReal _ (ha' _)] using h
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) hSum] at he
  have hEq := (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun i => sq_nonneg (‖S.bounded (w i) v‖))
    (sq_nonneg ‖v‖)).mp he
  exact hEq ▸ hSum.hasSum

open private forward_star from QG.Oscillator.Dynamics

/-- The two actual analysis multipliers preserve the summed norm at one
positive mass centre, if the folded-fraction hats sum in squares on
the calibrated fraction resolution. The six-length wait and its
return are the same unitary in this identity. -/
theorem analyse_fraction_partition (j : ℕ) (b : ℝ) {ι : Type} [Countable ι]
    (fraction : ι → ℝ) (v : x.H.E)
    (hFold : ∀ i, IsBoundedBorel
      (fun e => (folded (B.clock.s.ζ j) e (fraction i) : ℂ)))
    (hPartition : let A := B.clock.data.C.bounded (fun e => (tent ((e-b)/BH.weight B.clock.s j) : ℂ))
      let U := B.clock.data.C.bounded (forward 1 (uStar B.clock.s b))
      ∀ᵐ e ∂(B.Y.Z b).law (U (A (bandProject B.clock.data j v))),
        ∑' i, ENNReal.ofReal (‖(folded (B.clock.s.ζ j) e (fraction i) : ℂ)‖^2) = 1) :
    HasSum (fun i => ‖analyse B.clock B.Y.Z j b (fraction i) v‖^2)
      (‖B.clock.data.C.bounded (fun e => (tent ((e-b)/BH.weight B.clock.s j) : ℂ))
        (bandProject B.clock.data j v)‖^2) := by
  let D := B.clock.data.C
  let T := uStar B.clock.s b
  let A := D.bounded (fun e => (tent ((e-b)/BH.weight B.clock.s j) : ℂ))
  let v' := A (bandProject B.clock.data j v)
  let U := QG.Oscillator.waitUnitary 1 D T
  have hU : D.bounded (forward 1 T) = unitaryOp U := rfl
  have hAdj (z : x.H.E) : ‖(D.bounded (forward 1 T)).adjoint z‖ = ‖z‖ := by
    rw [boundedAdj D (forwardBB _ _), forward_star]
    exact (QG.Oscillator.waitUnitary 1 D (-T)).norm_map z
  have hSum := spectral_square_partition (B.Y.Z b) _ hFold (U v') hPartition
  rw [U.norm_map] at hSum
  apply hSum.congr_fun
  intro i
  symm
  change ‖(B.Y.Z b).bounded (fun e => (folded (B.clock.s.ζ j) e (fraction i) : ℂ)) (U v')‖^2 =
    ‖(D.bounded (forward 1 T)).adjoint
      ((B.Y.Z b).bounded (fun e => (folded (B.clock.s.ζ j) e (fraction i) : ℂ))
        ((D.bounded (forward 1 T)) v'))‖^2
  rw [hAdj, hU]
  rfl

abbrev PositiveMass (j : ℕ) :=
  {b : ℝ // 0 < b ∧ ∃ k : ℤ, b = k * BH.weight B.clock.s j}

abbrev FractionCentre (j : ℕ) :=
  {z : ℝ // ∃ n : ℕ, z = n * B.clock.s.ζ j ∧ z ≤ 1/8}

private def positiveMassEquiv (j : ℕ) : {k : ℤ // 0 < k} ≃ PositiveMass B j := by
  have hW : 0 < BH.weight B.clock.s j := by unfold BH.weight gain r; positivity
  refine Equiv.ofBijective (fun k => ⟨(k.val : ℝ) * BH.weight B.clock.s j,
    mul_pos (by exact_mod_cast k.property) hW, k.val, rfl⟩) ⟨?_, ?_⟩
  · intro k l h
    have h' := congrArg Subtype.val h
    apply Subtype.ext
    exact_mod_cast (mul_right_cancel₀ hW.ne' h')
  · rintro ⟨b, hb, k, rfl⟩
    have hk : 0 < k := by exact_mod_cast (pos_of_mul_pos_left hb hW.le)
    exact ⟨⟨k, hk⟩, rfl⟩

private def separatedKeys (j : ℕ) : PositiveMass B j × FractionCentre B j ≃ Keys B j where
  toFun p := ⟨(p.1.val, p.2.val), p.1.property.1, p.1.property.2, p.2.property⟩
  invFun p := (⟨p.val.1, p.property.1, p.property.2.1⟩, ⟨p.val.2, p.property.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem band_law_support (j : ℕ) (v : x.H.E) :
    ∀ᵐ e ∂B.clock.data.C.law (bandProject B.clock.data j v), e ∈ Icc (r j/2) (2*r j) := by
  let D := B.clock.data.C
  let E := Icc (r j/2) (2*r j)
  have hE : MeasurableSet E := measurableSet_Icc
  apply ae_iff.mpr
  apply (lawZero D hE.compl _).mpr
  change D.P Eᶜ (D.P E (B.clock.data.P v)) = 0
  rw [← boundedInd D hE.compl, ← boundedInd D hE, boundedMul D (indBB hE.compl) (indBB hE),
    mulInd, compl_inter_self, boundedInd D MeasurableSet.empty]
  exact (lawZero D MeasurableSet.empty _).mp measure_empty

private theorem ennreal_square_sum {ι : Type} {q : ι → ℝ} {a : ℝ}
    (h : HasSum (fun i => (q i)^2) (a^2)) :
    (∑' i, ENNReal.ofReal ((q i)^2)) = ENNReal.ofReal (a^2) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg (q i)) h.summable, h.tsum_eq]

/-- Exact coefficient normalization at an input vector before line
integration. Only the positive mass centres and valid fraction centres
occur. The mass partition is used on the actual spectral band. -/
theorem analyse_keys_partition (j : ℕ) (hj : 3 ≤ j) (v : x.H.E)
    (hTent : ∀ e : ℝ, (∑' k : ℤ, ENNReal.ofReal ((tent (e-k))^2)) = 1)
    (hMassBorel : ∀ b : PositiveMass B j, IsBoundedBorel
      (fun e => (tent ((e-b.val)/BH.weight B.clock.s j) : ℂ)))
    (hFoldBorel : ∀ z : FractionCentre B j, IsBoundedBorel
      (fun e => (folded (B.clock.s.ζ j) e z.val : ℂ)))
    (hFoldSum : ∀ e : ℝ, (∑' z : FractionCentre B j,
      ENNReal.ofReal (‖(folded (B.clock.s.ζ j) e z.val : ℂ)‖^2)) = 1) :
    (∑' p : Keys B j, ENNReal.ofReal (‖analyse B.clock B.Y.Z j p.val.1 p.val.2 v‖^2)) =
      ENNReal.ofReal (‖bandProject B.clock.data j v‖^2) := by
  let W := BH.weight B.clock.s j
  let A (b : PositiveMass B j) (e : ℝ) : ℂ := tent ((e-b.val)/W)
  let _ : Countable (PositiveMass B j) := Countable.of_equiv _ (positiveMassEquiv B j)
  have hFractionCountable : ({z : ℝ | ∃ n : ℕ, z = n * B.clock.s.ζ j ∧ z ≤ 1/8}).Countable := by
    apply (Set.countable_range (fun n : ℕ => (n : ℝ) * B.clock.s.ζ j)).mono
    intro z hz
    obtain ⟨n, hn, _⟩ := hz
    exact ⟨n, hn.symm⟩
  let _ : Countable (FractionCentre B j) := hFractionCountable.to_subtype
  have hW : 0 < W := by dsimp [W]; unfold BH.weight gain r; positivity
  have hMassSum : ∀ᵐ e ∂B.clock.data.C.law (bandProject B.clock.data j v),
      (∑' b, ENNReal.ofReal (‖A b e‖^2)) = 1 := by
    filter_upwards [band_law_support B j v] with e he
    rw [← (positiveMassEquiv B j).tsum_eq (fun b => ENNReal.ofReal (‖A b e‖^2))]
    change (∑' k : {k : ℤ // 0 < k},
      ENNReal.ofReal (‖(tent ((e-(k.val : ℝ)*W)/W) : ℂ)‖^2)) = 1
    refine (tsum_subtype {k : ℤ | 0 < k}
      (fun k => ENNReal.ofReal (‖(tent ((e-(k : ℝ)*W)/W) : ℂ)‖^2))).trans ?_
    rw [← hTent (e/W)]
    apply tsum_congr
    intro k
    have heq : (e-(k : ℝ)*W)/W = e/W-k := by field_simp
    by_cases hk : 0 < k
    · rw [Set.indicator_of_mem (show k ∈ {k : ℤ | 0 < k} from hk)]
      rw [heq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · rw [Set.indicator_of_notMem (show k ∉ {k : ℤ | 0 < k} from hk)]
      have h0 : (k : ℝ) * W ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_not_gt hk) hW.le
      rw [← heq, nonpositive_centre_zero B.clock.s hj h0 he.1]
      simp
  have hMass := spectral_square_partition B.clock.data.C A hMassBorel
    (bandProject B.clock.data j v) hMassSum
  rw [← (separatedKeys B j).tsum_eq
    (fun p => ENNReal.ofReal (‖analyse B.clock B.Y.Z j p.val.1 p.val.2 v‖^2)),
    ENNReal.tsum_prod']
  calc
    _ = ∑' b : PositiveMass B j,
        ENNReal.ofReal (‖B.clock.data.C.bounded (A b) (bandProject B.clock.data j v)‖^2) := by
      apply tsum_congr
      intro b
      exact ennreal_square_sum (analyse_fraction_partition B j b.val Subtype.val v hFoldBorel
        (ae_of_all _ hFoldSum))
    _ = _ := ennreal_square_sum hMass

/-- Positive-age normalization reduces to Plancherel for exactly the
original band and positive line projection, with the actual age speed.
Each coefficient is measured on the same restricted Lebesgue measure. -/
theorem actualLaw_total_of_partition (j : ℕ) (hFloor : 3 ≤ B.clock.s.floor)
    (live : B.clock.s.floor ≤ j) (t : ℝ) (v : x.H.E)
    {y : ℝ → x.H.E} (hy : LineFibre B.clock j (blockVector B.clock j v) y)
    (hTent : ∀ e : ℝ, (∑' k : ℤ, ENNReal.ofReal ((tent (e-k))^2)) = 1)
    (hMassBorel : ∀ b : PositiveMass B j, IsBoundedBorel
      (fun e => (tent ((e-b.val)/BH.weight B.clock.s j) : ℂ)))
    (hFoldBorel : ∀ z : FractionCentre B j, IsBoundedBorel
      (fun e => (folded (B.clock.s.ζ j) e z.val : ℂ)))
    (hFoldSum : ∀ e : ℝ, (∑' z : FractionCentre B j,
      ENNReal.ofReal (‖(folded (B.clock.s.ζ j) e z.val : ℂ)‖^2)) = 1)
    (hCoefficients : ∀ p : Keys B j, MemLp
      (analysed B.clock B.Y.Z j p.val.1 p.val.2 y) 2 (volume.restrict (positiveAges B j)))
    (hLine : (∫⁻ u in positiveAges B j, ENNReal.ofReal (clockSpeed B.clock.s j) *
      ENNReal.ofReal (‖bandProject B.clock.data j (B.clock.data.C.bounded (forward 1 (-u))
          (y (clockSpeed B.clock.s j*u)))‖^2)) =
      ENNReal.ofReal (‖initialLateProjection B j (ScalarModel.BH.IdleLaw.lateInput f v)‖^2)) :
    B.Y.μ t v {l | l.1 = j} =
      ENNReal.ofReal (‖initialLateProjection B j (ScalarModel.BH.IdleLaw.lateInput f v)‖^2) := by
  let D := volume.restrict (positiveAges B j)
  let g (p : Keys B j) := analysed B.clock B.Y.Z j p.val.1 p.val.2 y
  have ha (p : Keys B j) :
      ENNReal.ofReal (∫ u, ‖g p u‖^2 ∂D) = ∫⁻ u, ENNReal.ofReal (‖g p u‖^2) ∂D :=
    ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm (hCoefficients p).aestronglyMeasurable).mp
        (hCoefficients p)) (Eventually.of_forall fun u => sq_nonneg ‖g p u‖)
  have hz (p : Keys B j) : AEMeasurable (fun u => ENNReal.ofReal (‖g p u‖^2)) D :=
    ENNReal.measurable_ofReal.comp_aemeasurable ((hCoefficients p).aestronglyMeasurable.norm.aemeasurable.pow_const _)
  have hLaw := actualLaw_joint_event B live t v hy (U := univ) MeasurableSet.univ
  simp only [mem_univ, and_true, preimage_univ, univ_inter] at hLaw
  rw [hLaw]
  change (∑' p, ENNReal.ofReal (∫ u, ‖g p u‖^2 ∂D)) = _
  simp_rw [ha]
  rw [← lintegral_tsum hz, ← hLine]
  apply lintegral_congr
  intro u
  let V := B.clock.data.C.bounded (forward 1 (-u)) (y (clockSpeed B.clock.s j*u))
  have hSpeed : 0 ≤ clockSpeed B.clock.s j := by unfold clockSpeed gain r; positivity
  have hg (p : Keys B j) :
      ENNReal.ofReal (‖g p u‖^2) = ENNReal.ofReal (clockSpeed B.clock.s j) *
        ENNReal.ofReal (‖analyse B.clock B.Y.Z j p.val.1 p.val.2 V‖^2) := by
    change ENNReal.ofReal (‖Real.sqrt (clockSpeed B.clock.s j) •
      analyse B.clock B.Y.Z j p.val.1 p.val.2 V‖^2) = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hSpeed, ENNReal.ofReal_mul hSpeed]
  simp_rw [hg]
  rw [ENNReal.tsum_mul_left, analyse_keys_partition B j (hFloor.trans live)
    V hTent hMassBorel hFoldBorel hFoldSum]

end Normalization

end QG.Scalar.Microscopic.ClockAnalysisDilation
