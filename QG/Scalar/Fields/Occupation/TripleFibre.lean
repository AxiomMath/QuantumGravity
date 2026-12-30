import QG.Canonical.BlackHoles.TripleGuard
import QG.Scalar.Fields.Occupation.Rounding
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-! Conditional Lebesgue cells for the ordered three-leg selector. -/

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Classical ENNReal

namespace QG.Scalar.Fields
set_option maxHeartbeats 350000
open ScalarModel BH
open Canonical.BH (guardThird_sum guardInsertThree_apply guardInsertThree_spectator)

abbrev TripleFree := Space3 × Space3

/-- Recover the ordered triple from its total and the two free momenta. -/
def tripleAt (t : Space3) (p : TripleFree) : Shell 3 :=
  ![p.1, p.2, t - p.1 - p.2]

theorem tripleAt_sum (t : Space3) (p : TripleFree) :
    (∑ i, tripleAt t p i) = t := by
  simp [Fin.sum_univ_three, tripleAt]

theorem guardThird_eq_tripleAt (k : Shell 3) (p : TripleFree) :
    Guard.third k p = tripleAt (∑ i, k i) p := rfl

private theorem continuous_tripleAt :
    Continuous (fun z : Space3 × TripleFree => tripleAt z.1 z.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> unfold tripleAt <;> simp <;> fun_prop

/-- The first two coordinates are unchanged, and the third becomes total momentum. -/
def tripleChart : Shell 3 ≃ᵐ TripleFree × Space3 where
  toFun k := ((k 0, k 1), ∑ i, k i)
  invFun z := tripleAt z.2 z.1
  left_inv k := by
    funext i
    fin_cases i <;> simp [tripleAt, Fin.sum_univ_three]
    abel
  right_inv z := Prod.ext rfl (tripleAt_sum z.2 z.1)
  measurable_toFun := by
    change Measurable (fun k : Shell 3 => ((k 0, k 1), ∑ i, k i))
    exact ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).prodMk
      (Finset.univ.measurable_sum fun i _ => measurable_pi_apply i)
  measurable_invFun := continuous_tripleAt.measurable.comp measurable_swap

private def tripleSplit : Shell 3 ≃ᵐ TripleFree × Space3 :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Space3) 2).trans
    (((MeasurableEquiv.refl Space3).prodCongr MeasurableEquiv.finTwoArrow).trans
      MeasurableEquiv.prodComm)

theorem tripleChart_preserving :
    MeasurePreserving tripleChart volume volume := by
  have hs : MeasurePreserving tripleSplit volume volume := by
    exact Measure.measurePreserving_swap.comp
      (((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow Space3)).comp
        (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => Space3) 2))
  have ht : MeasurePreserving
      (fun z : TripleFree × Space3 => (z.1, z.1.1 + z.1.2 + z.2)) volume volume :=
    (MeasurePreserving.id (volume : Measure TripleFree)).skew_product
      (g := fun p t => p.1 + p.2 + t) (by fun_prop)
      (Eventually.of_forall fun p => (measurePreserving_add_left volume (p.1 + p.2)).map_eq)
  convert ht.comp hs using 1
  funext k
  change ((k 0, k 1), ∑ i, k i) = ((k 0, k 1), k 0 + k 1 + k 2)
  rw [Fin.sum_univ_three]

abbrev TripleSpectators {n : ℕ} (a : Fin 3 ↪ Fin n) :=
  {i : Fin n // i ∉ Set.range a} → Space3

private def tripleIndexEquiv {n : ℕ} (a : Fin 3 ↪ Fin n) :
    Fin 3 ⊕ {i : Fin n // i ∉ Set.range a} ≃ Fin n :=
  (Equiv.sumCongr (Equiv.ofInjective a a.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range a))

private def tripleSelectedChart {n : ℕ} (a : Fin 3 ↪ Fin n) :
    Shell n ≃ᵐ Shell 3 × TripleSpectators a :=
  ((MeasurableEquiv.sumPiEquivProdPi (fun _ => Space3)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n => Space3) (tripleIndexEquiv a))).symm

private theorem tripleSelectedChart_preserving {n : ℕ} (a : Fin 3 ↪ Fin n) :
    MeasurePreserving (tripleSelectedChart a) volume volume := by
  let e := (tripleSelectedChart a).symm
  have he : MeasurePreserving e volume volume :=
    (measurePreserving_piCongrLeft (fun _ : Fin n => (volume : Measure Space3))
      (tripleIndexEquiv a)).comp
      (measurePreserving_sumPiEquivProdPi_symm (fun _ => (volume : Measure Space3)))
  exact he.symm e

/-- The spectators and the triple total are held fixed while integrating the free pair. -/
def tripleInjectionChart {n : ℕ} (a : Fin 3 ↪ Fin n) :
    Shell n ≃ᵐ (TripleSpectators a × Space3) × TripleFree :=
  (tripleSelectedChart a).trans
    ((tripleChart.prodCongr (MeasurableEquiv.refl _)).trans
      (MeasurableEquiv.prodComm.trans
        (((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm).trans
          MeasurableEquiv.prodAssoc.symm)))

theorem tripleInjectionChart_preserving {n : ℕ} (a : Fin 3 ↪ Fin n) :
    MeasurePreserving (tripleInjectionChart a) volume volume := by
  exact (volume_preserving_prodAssoc.symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id volume).prod Measure.measurePreserving_swap).comp
      (Measure.measurePreserving_swap.comp
        ((tripleChart_preserving.prod (MeasurePreserving.id volume)).comp
          (tripleSelectedChart_preserving a))))

theorem tripleInjectionChart_apply {n : ℕ} (a : Fin 3 ↪ Fin n) (k : Shell n) :
    tripleInjectionChart a k = ((fun i : {i : Fin n // i ∉ Set.range a} => k i, ∑ i, k (a i)), (k (a 0), k (a 1))) := by
  have hsel : (tripleSelectedChart a k).1 = k ∘ a := by
    funext i
    change k (tripleIndexEquiv a (Sum.inl i)) = k (a i)
    rfl
  have hsp : (tripleSelectedChart a k).2 =
      (fun i : {i : Fin n // i ∉ Set.range a} => k i) := by
    funext i
    change k (tripleIndexEquiv a (Sum.inr i)) = k i
    rfl
  change (((tripleSelectedChart a k).2, ∑ i, (tripleSelectedChart a k).1 i),
    ((tripleSelectedChart a k).1 0, (tripleSelectedChart a k).1 1)) = _
  rw [hsel, hsp]
  rfl

theorem tripleInjectionChart_replace {n : ℕ} (a : Fin 3 ↪ Fin n) (k : Shell n) (p : TripleFree) :
    tripleInjectionChart a (Guard.insertThree k a (Guard.third (k ∘ a) p)) =
      ((tripleInjectionChart a k).1, p) := by
  simp only [tripleInjectionChart_apply, guardInsertThree_apply, guardThird_sum]
  congr 1
  congr 1
  funext i
  exact guardInsertThree_spectator k a _ i.property

private theorem measurable_guardLeg (c : Constants) : Measurable (Guard.leg c) :=
  measurable_rounded.comp (continuous_const.mul continuous_norm).measurable

theorem measurable_guardCell (c : Constants) (j : ℕ) :
    Measurable (fun z : Mat3 × Space3 => Guard.cell c j z.1 z.2) := by
  refine ((measurable_guardLeg c).comp measurable_snd).prodMk (Measurable.of_eval fun i => ?_)
  apply Measurable.floor
  change Measurable (fun z : Mat3 × Space3 =>
    (r j)^(1/4:ℝ)*r j*c.length*∑ l, z.1 i l * z.2 l)
  have hQ (l : Axis) : Continuous (fun Q : Mat3 => Q i l) :=
    (continuous_apply l).comp (continuous_apply i)
  have hp (l : Axis) : Continuous (fun v : Space3 => v l) := PiLp.continuous_apply _ _ l
  exact (continuous_const.mul (continuous_finsetSum _ fun l _ =>
    ((hQ l).comp continuous_fst).mul ((hp l).comp continuous_snd))).measurable

theorem measurable_guardRetained (c : Constants) (j : ℕ) :
    MeasurableSet {k : Shell 3 | Guard.retained c j k} := by
  have hband : MeasurableSet {k : Space3 | Guard.band c j k} :=
    measurableSet_Ioo.preimage (measurable_const.mul (measurable_guardLeg c))
  have hdir (i : Fin 3) : Measurable (fun k : Shell 3 => ‖k i‖⁻¹ • k i) := by
    exact ((measurable_pi_apply i).norm.inv).smul (measurable_pi_apply i)
  apply measurableSet_setOfPred.mpr
  refine (Measurable.forall fun i => measurableSet_setOfPred.mp
    (hband.preimage (measurable_pi_apply i))).and (Measurable.forall fun i =>
      Measurable.forall fun k => ?_)
  by_cases h : i = k
  · simp [h, measurable_const]
  · have hm : Measurable (fun z : Shell 3 => 1/2 < ‖‖z i‖⁻¹ • z i - ‖z k‖⁻¹ • z k‖) :=
      measurableSet_setOfPred.mp
        (measurableSet_lt (measurable_const : Measurable (fun _ : Shell 3 => (1 / 2 : ℝ)))
          ((hdir i).sub (hdir k)).norm)
    convert hm using 1
    funext z
    exact propext ⟨fun hz => hz h, fun hz _ => hz⟩

private theorem measurable_guardThird :
    Measurable (fun z : Shell 3 × TripleFree => Guard.third z.1 z.2) := by
  rw [show (fun z : Shell 3 × TripleFree => Guard.third z.1 z.2) =
    fun z => tripleAt (∑ i, z.1 i) z.2 from rfl]
  exact continuous_tripleAt.measurable.comp
    ((Finset.univ.measurable_sum fun i _ => (measurable_pi_apply i).comp measurable_fst).prodMk
      measurable_snd)

theorem measurable_guardFibre_graph (c : Constants) (j : ℕ) :
    MeasurableSet {z : (Mat3 × Shell 3) × TripleFree | z.2 ∈ Guard.fibre c j z.1.1 z.1.2} := by
  let Z := (Mat3 × Shell 3) × TripleFree
  let t (z : Z) := Guard.third z.1.2 z.2
  have ht : Measurable t :=
    measurable_guardThird.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hr : MeasurableSet {z : Z | Guard.retained c j (t z)} :=
    (measurable_guardRetained c j).preimage ht
  have hQ : Measurable (fun z : Z => z.1.1) := measurable_fst.comp measurable_fst
  have hk : Measurable (fun z : Z => z.1.2) := measurable_snd.comp measurable_fst
  have he (i : Fin 3) : MeasurableSet
      {z : Z | Guard.cell c j z.1.1 (t z i) = Guard.cell c j z.1.1 (z.1.2 i)} := by
    have hpi : Measurable (fun k : Shell 3 => k i) := measurable_pi_apply i
    have hl : Measurable (fun z : Z => (z.1.1, t z i)) := hQ.prodMk (hpi.comp ht)
    have hh : Measurable (fun z : Z => (z.1.1, z.1.2 i)) := hQ.prodMk (hpi.comp hk)
    have hleft := (measurable_guardCell c j).comp hl
    have hright := (measurable_guardCell c j).comp hh
    exact measurableSet_eq_fun hleft hright
  have hs : {z : Z | z.2 ∈ Guard.fibre c j z.1.1 z.1.2} =
      {z : Z | Guard.retained c j (t z)} ∩
        ⋂ i : Fin 3, {z : Z | Guard.cell c j z.1.1 (t z i) = Guard.cell c j z.1.1 (z.1.2 i)} := by
    apply Set.ext
    intro z
    simp only [Guard.fibre, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, t]
  exact hs.symm ▸ hr.inter (.iInter he)

theorem measurable_guardFibre (c : Constants) (j : ℕ) (Q : Mat3) (k : Shell 3) :
    MeasurableSet (Guard.fibre c j Q k) := by
  have hm : Measurable (fun p : TripleFree => ((Q, k), p)) :=
    measurable_const.prodMk measurable_id
  have hs := (measurable_guardFibre_graph c j).preimage hm
  exact hs

theorem measurable_guardFibre_volume (c : Constants) (j : ℕ) :
    Measurable (fun z : Mat3 × Shell 3 => volume (Guard.fibre c j z.1 z.2)) :=
  measurable_measure_prodMk_left (measurable_guardFibre_graph c j)

private theorem band_momentum_bound (c : Constants) (j : ℕ) (v : Space3)
    (hv : Guard.band c j v) :
    ‖v‖ ≤ 2 * Real.log (r j) / (r j * c.length) := by
  have hr : 0 < r j := by unfold r; positivity
  have hc : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hf : 0 ≤ frequency c v := mul_nonneg hc.le (norm_nonneg _)
  have hlo : (1 / 2 : ℝ) * frequency c v ≤ Guard.leg c v :=
    (mul_le_mul_of_nonneg_right (by norm_num) hf).trans (rounded_bounds hf).1
  apply (le_div_iff₀ (mul_pos hr hc)).mpr
  calc
    _ = 2 * (r j * ((1 / 2) * frequency c v)) := by unfold frequency; ring
    _ ≤ 2 * (r j * Guard.leg c v) := by gcongr
    _ ≤ 2 * Real.log (r j) := by gcongr; exact hv.2.le

theorem guardFibre_volume_lt_top (c : Constants) (j : ℕ) (Q : Mat3) (k : Shell 3) :
    volume (Guard.fibre c j Q k) < ∞ := by
  let R := 2 * Real.log (r j) / (r j * c.length)
  have hs : Guard.fibre c j Q k ⊆ Metric.closedBall (0 : TripleFree) R := by
    intro p hp
    have h1 := band_momentum_bound c j _ (hp.1.1 1)
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le (band_momentum_bound c j _ (hp.1.1 0)) h1
  exact (measure_mono hs).trans_lt
    (isCompact_closedBall (0 : TripleFree) R).measure_lt_top

theorem guardAverage_eq_zero_of_null {n : ℕ} (c : Constants) (j : ℕ) (Q : Mat3)
    (v : Sector n) (a : Fin 3 ↪ Fin n) (k : Shell n) (l : Spins n)
    (h : volume (Guard.fibre c j Q (k ∘ a)) = 0) :
    Guard.average c j Q v a k l = 0 := by
  unfold Guard.average
  simp [measureReal_def, h]

/-- The retained portion of a cell, with an empty cell attached to an unretained row. -/
private def sliceCell (c : Constants) (j : ℕ) (Q : Mat3) (t : Space3) (p : TripleFree) :
    Set TripleFree :=
  {q | Guard.retained c j (tripleAt t p) ∧ q ∈ Guard.fibre c j Q (tripleAt t p)}

private theorem mem_sliceCell (c : Constants) (j : ℕ) (Q : Mat3) (t : Space3)
    (p q : TripleFree) :
    q ∈ sliceCell c j Q t p ↔ Guard.retained c j (tripleAt t p) ∧
      Guard.retained c j (tripleAt t q) ∧
      ∀ i, Guard.cell c j Q (tripleAt t q i) = Guard.cell c j Q (tripleAt t p i) := by
  simp only [sliceCell, Guard.fibre, Set.mem_ofPred_eq, guardThird_eq_tripleAt, tripleAt_sum]

private theorem sliceCell_symm {c : Constants} {j : ℕ} {Q : Mat3} {t : Space3}
    {p q : TripleFree} (h : q ∈ sliceCell c j Q t p) : p ∈ sliceCell c j Q t q := by
  obtain ⟨hp, hq, hcell⟩ := (mem_sliceCell c j Q t p q).mp h
  exact (mem_sliceCell c j Q t q p).mpr ⟨hq, hp, fun i => (hcell i).symm⟩

private theorem sliceCell_eq {c : Constants} {j : ℕ} {Q : Mat3} {t : Space3}
    {p q : TripleFree} (h : q ∈ sliceCell c j Q t p) : sliceCell c j Q t p = sliceCell c j Q t q := by
  obtain ⟨hp, hq, hcell⟩ := (mem_sliceCell c j Q t p q).mp h
  apply Set.ext
  intro u
  rw [mem_sliceCell, mem_sliceCell]
  constructor
  · rintro ⟨_, hu, hpu⟩
    exact ⟨hq, hu, fun i => (hpu i).trans (hcell i).symm⟩
  · rintro ⟨_, hu, hqu⟩
    exact ⟨hp, hu, fun i => (hqu i).trans (hcell i)⟩

private theorem measurable_sliceCell_fixed (c : Constants) (j : ℕ) (Q : Mat3) (t : Space3) :
    MeasurableSet {z : TripleFree × TripleFree | z.2 ∈ sliceCell c j Q t z.1} := by
  have ht₀ := continuous_tripleAt.measurable.comp (measurable_prodMk_left (x := t))
  have ht := ht₀.comp (measurable_fst : Measurable (Prod.fst : TripleFree × TripleFree → TripleFree))
  have hQ : Measurable (fun _ : TripleFree × TripleFree => Q) := measurable_const
  have hp := hQ.prodMk ht
  have hmap := hp.prodMk (measurable_snd : Measurable (Prod.snd : TripleFree × TripleFree → TripleFree))
  have hr := (measurable_guardRetained c j).preimage ht
  have hf := (measurable_guardFibre_graph c j).preimage hmap
  exact hr.inter hf

private theorem measurable_sliceCell (c : Constants) (j : ℕ) (Q : Mat3) (t : Space3) (p : TripleFree) :
    MeasurableSet (sliceCell c j Q t p) := by
  have h := (measurable_sliceCell_fixed c j Q t).preimage (measurable_prodMk_left (x := p))
  exact h

private theorem sliceCell_volume_lt_top (c : Constants) (j : ℕ) (Q : Mat3) (t : Space3)
    (p : TripleFree) : volume (sliceCell c j Q t p) < ∞ :=
  (measure_mono (fun _ h => h.2)).trans_lt (guardFibre_volume_lt_top c j Q (tripleAt t p))

private def cellKernel (c : Constants) (j : ℕ) (Q : Mat3) (t : Space3) (p q : TripleFree) :
    ℝ≥0∞ :=
  (sliceCell c j Q t p).indicator (fun _ => (volume (sliceCell c j Q t p))⁻¹) q

private theorem measurable_cellKernel (c : Constants) (j : ℕ) (Q : Mat3) (t : Space3) :
    Measurable (fun z : TripleFree × TripleFree => cellKernel c j Q t z.1 z.2) := by
  have hs := measurable_sliceCell_fixed c j Q t
  exact ((measurable_measure_prodMk_left hs).comp measurable_fst).inv.indicator hs

private theorem cellKernel_symm (c : Constants) (j : ℕ) (Q : Mat3) (t : Space3) (p q : TripleFree) :
    cellKernel c j Q t p q = cellKernel c j Q t q p := by
  by_cases h : q ∈ sliceCell c j Q t p
  · have h' := sliceCell_symm h
    rw [cellKernel, cellKernel, Set.indicator_of_mem h, Set.indicator_of_mem h', sliceCell_eq h]
  · have h' : p ∉ sliceCell c j Q t q := fun h' => h (sliceCell_symm h')
    rw [cellKernel, cellKernel, Set.indicator_of_notMem h, Set.indicator_of_notMem h']

private theorem cellKernel_mass_le_one (c : Constants) (j : ℕ) (Q : Mat3) (t : Space3)
    (p : TripleFree) : (∫⁻ q, cellKernel c j Q t p q) ≤ 1 := by
  unfold cellKernel
  rw [lintegral_indicator (measurable_sliceCell c j Q t p), setLIntegral_const]
  by_cases h : volume (sliceCell c j Q t p) = 0
  · simp [h]
  · rw [ENNReal.inv_mul_cancel h (sliceCell_volume_lt_top c j Q t p).ne]

private def sliceAverage (c : Constants) (j : ℕ) (Q : Mat3) (t : Space3)
    (f : TripleFree → ℂ) (p : TripleFree) : ℂ :=
  ⨍ q in sliceCell c j Q t p, f q

private theorem sliceAverage_pointwise_sq_le (c : Constants) (j : ℕ) (Q : Mat3) (t : Space3)
    {f : TripleFree → ℂ} (hf : Measurable f) (hf2 : MemLp f 2 volume) (p : TripleFree) :
    ENNReal.ofReal (‖sliceAverage c j Q t f p‖ ^ 2) ≤
      ∫⁻ q, cellKernel c j Q t p q * ENNReal.ofReal (‖f q‖ ^ 2) := by
  let D := sliceCell c j Q t p
  have hm : MeasurableSet D := measurable_sliceCell c j Q t p
  have htop : volume D ≠ ∞ := (sliceCell_volume_lt_top c j Q t p).ne
  by_cases hnull : volume D = 0
  · simp [sliceAverage, setAverage_eq, measureReal_def, show volume (sliceCell c j Q t p) = 0 from hnull]
  let : IsFiniteMeasure ((volume : Measure TripleFree).restrict D) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using htop.lt_top⟩
  have hfD : MemLp f 2 ((volume : Measure TripleFree).restrict D) :=
    hf2.mono_measure Measure.restrict_le_self
  have hsq := (memLp_two_iff_integrable_sq_norm hfD.aestronglyMeasurable).mp hfD
  have hc : ConvexOn ℝ Set.univ (fun z : ℂ => ‖z‖ ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2
  have hj := hc.map_set_average_le (continuous_norm.pow 2).continuousOn isClosed_univ
    hnull htop (ae_of_all _ fun _ => Set.mem_univ _) (hfD.integrable (by norm_num)) hsq
  calc
    _ ≤ ENNReal.ofReal (⨍ q in D, ‖f q‖ ^ 2) := ENNReal.ofReal_le_ofReal hj
    _ = (volume D)⁻¹ * (∫⁻ q in D, ENNReal.ofReal (‖f q‖ ^ 2)) := by
      rw [ofReal_setAverage hsq (ae_of_all _ fun _ => sq_nonneg _), ENNReal.div_eq_inv_mul]
    _ = _ := by
      rw [← lintegral_const_mul _ ((hf.norm.pow_const 2).ennreal_ofReal),
        ← lintegral_indicator hm]
      apply lintegral_congr
      intro q
      change _ = D.indicator (fun _ => (volume D)⁻¹) q * _
      by_cases hq : q ∈ D <;> simp [hq]

private theorem sliceAverage_lintegral_sq_le (c : Constants) (j : ℕ) (Q : Mat3) (t : Space3)
    {f : TripleFree → ℂ} (hf : Measurable f) (hf2 : MemLp f 2 volume) :
    (∫⁻ p, ENNReal.ofReal (‖sliceAverage c j Q t f p‖ ^ 2)) ≤
      ∫⁻ p, ENNReal.ofReal (‖f p‖ ^ 2) := by
  let F (p : TripleFree) := ENNReal.ofReal (‖f p‖ ^ 2)
  have hF : Measurable F := (hf.norm.pow_const 2).ennreal_ofReal
  calc
    _ ≤ ∫⁻ p, ∫⁻ q, cellKernel c j Q t p q * F q :=
      lintegral_mono (sliceAverage_pointwise_sq_le c j Q t hf hf2)
    _ = ∫⁻ q, ∫⁻ p, cellKernel c j Q t p q * F q :=
      lintegral_lintegral_swap (((measurable_cellKernel c j Q t).mul
        (hF.comp measurable_snd)).aemeasurable)
    _ ≤ ∫⁻ q, F q := by
      apply lintegral_mono
      intro q
      simp_rw [cellKernel_symm c j Q t _ q]
      have hK₀ := (measurable_cellKernel c j Q t).comp (measurable_prodMk_left (x := q))
      change Measurable (cellKernel c j Q t q) at hK₀
      rw [lintegral_mul_const _ hK₀]
      exact (mul_le_mul_left (cellKernel_mass_le_one c j Q t q) (F q)).trans_eq (one_mul _)

private abbrev TripleBase {n : ℕ} (a : Fin 3 ↪ Fin n) := TripleSpectators a × Space3

private theorem tripleInjectionChart_selected {n : ℕ} (a : Fin 3 ↪ Fin n) (k : Shell n) :
    tripleAt (tripleInjectionChart a k).1.2 (tripleInjectionChart a k).2 = k ∘ a := by
  rw [tripleInjectionChart_apply]
  exact tripleChart.left_inv (k ∘ a)

private theorem tripleInjectionChart_symm_replace {n : ℕ} (a : Fin 3 ↪ Fin n) (k : Shell n)
    (q : TripleFree) :
    (tripleInjectionChart a).symm ((tripleInjectionChart a k).1, q) =
      Guard.insertThree k a (Guard.third (k ∘ a) q) := by
  rw [← tripleInjectionChart_replace a k q, MeasurableEquiv.symm_apply_apply]

private theorem measurable_guardInsertThird {n : ℕ} (a : Fin 3 ↪ Fin n) :
    Measurable (fun z : Shell n × TripleFree =>
      Guard.insertThree z.1 a (Guard.third (z.1 ∘ a) z.2)) := by
  let e := tripleInjectionChart a
  have hb := measurable_fst.comp (e.measurable.comp
    (measurable_fst : Measurable (Prod.fst : Shell n × TripleFree → Shell n)))
  have h := e.symm.measurable.comp
    (hb.prodMk (measurable_snd : Measurable (Prod.snd : Shell n × TripleFree → TripleFree)))
  simpa only [Function.comp_def, e, tripleInjectionChart_symm_replace] using h

private theorem measurable_guardFibreData {n : ℕ} (a : Fin 3 ↪ Fin n) :
    Measurable (fun z : Mat3 × Shell n => (z.1, z.2 ∘ a)) := by
  exact measurable_fst.prodMk
    (Measurable.of_eval fun i => (measurable_pi_apply (a i)).comp measurable_snd)

private theorem measurable_varying_setIntegral {X : Type*} [MeasurableSpace X]
    (D : X → Set TripleFree) (hD : MeasurableSet {z : X × TripleFree | z.2 ∈ D z.1})
    (hD' : ∀ x, MeasurableSet (D x)) {f : X × TripleFree → ℂ} (hf : Measurable f) :
    Measurable (fun x => ∫ q in D x, f (x, q)) := by
  let S : Set (X × TripleFree) := {z | z.2 ∈ D z.1}
  have hf' : Measurable (S.indicator f) := hf.indicator hD
  have h := (hf'.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure TripleFree))).measurable
  have hEq (x : X) : (∫ q, S.indicator f (x, q)) = ∫ q in D x, f (x, q) := by
    exact integral_indicator (hD' x)
  simp_rw [hEq] at h
  exact h

private theorem measurable_guardFibreIntegral {X : Type*} [MeasurableSpace X]
    (c : Constants) (j : ℕ) {d : X → Mat3 × Shell 3} (hd : Measurable d)
    {f : X × TripleFree → ℂ} (hf : Measurable f) :
    Measurable (fun z => ∫ q in Guard.fibre c j (d z).1 (d z).2, f (z, q)) := by
  let D (z : X) := Guard.fibre c j (d z).1 (d z).2
  have hm := (hd.comp measurable_fst).prodMk
    (measurable_snd : Measurable (Prod.snd : X × TripleFree → TripleFree))
  have hD₀ := (measurable_guardFibre_graph c j).preimage hm
  have hD : MeasurableSet {z : X × TripleFree | z.2 ∈ D z.1} := hD₀
  exact measurable_varying_setIntegral D hD
    (fun z => measurable_guardFibre c j (d z).1 (d z).2) hf

private theorem measurable_guardIntegral {n : ℕ} (c : Constants) (j : ℕ) (v : Sector n)
    (a : Fin 3 ↪ Fin n) (l : Spins n) (hv : Measurable (fun k => v k l)) :
    Measurable (fun z : Mat3 × Shell n => ∫ q in Guard.fibre c j z.1 (z.2 ∘ a),
      v (Guard.insertThree z.2 a (Guard.third (z.2 ∘ a) q)) l) := by
  let P := Mat3 × Shell n
  have hShell : Measurable (fun z : P × TripleFree => z.1.2) :=
    measurable_snd.comp measurable_fst
  have hZ := hShell.prodMk (measurable_snd : Measurable (Prod.snd : P × TripleFree → TripleFree))
  have hf := hv.comp ((measurable_guardInsertThird a).comp hZ)
  have hi := measurable_guardFibreIntegral c j (measurable_guardFibreData a) hf
  exact hi

/-- The prescribed averaging row is jointly measurable in the frame and the shell. -/
theorem measurable_guardAverage {n : ℕ} (c : Constants) (j : ℕ) (v : Sector n)
    (a : Fin 3 ↪ Fin n) (l : Spins n) (hv : Measurable (fun k => v k l)) :
    Measurable (fun z : Mat3 × Shell n => Guard.average c j z.1 v a z.2 l) := by
  let P := Mat3 × Shell n
  have hVol := ((measurable_guardFibre_volume c j).comp
    (measurable_guardFibreData a)).ennreal_toReal.complex_ofReal
  have hAvg := (measurable_guardIntegral c j v a l hv).div hVol
  have hR : MeasurableSet {z : P | Guard.retained c j (z.2 ∘ a)} :=
    (measurable_guardRetained c j).preimage (measurable_snd.comp (measurable_guardFibreData a))
  have hS : MeasurableSet {z : P | ∀ i, l (a i) = sc} := MeasurableSet.const _
  simp only [Guard.average]
  exact Measurable.ite (hS.inter hR) hAvg measurable_const

/-- Changing representatives on a shell null set changes the average on a shell null set,
with the exceptional set independent of the frame. -/
theorem guardAverage_congr_ae {n : ℕ} (c : Constants) (j : ℕ) (a : Fin 3 ↪ Fin n)
    (l : Spins n) {v w : Sector n} (h : (fun k => v k l) =ᵐ[volume] fun k => w k l) :
    ∀ᵐ k ∂(volume : Measure (Shell n)), ∀ Q,
      Guard.average c j Q v a k l = Guard.average c j Q w a k l := by
  let e := tripleInjectionChart a
  have he := tripleInjectionChart_preserving a
  have he' : MeasurePreserving e.symm volume volume := he.symm e
  have hP : ∀ᵐ z ∂((volume : Measure (TripleBase a)).prod (volume : Measure TripleFree)),
      v (e.symm z) l = w (e.symm z) l :=
    he'.quasiMeasurePreserving.ae_eq_comp h
  have hbase : ∀ᵐ b ∂(volume : Measure (TripleBase a)), ∀ᵐ q ∂(volume : Measure TripleFree),
      v (e.symm (b, q)) l = w (e.symm (b, q)) l :=
    Measure.ae_ae_of_ae_prod hP
  have hshell : ∀ᵐ k ∂(volume : Measure (Shell n)), ∀ᵐ q ∂(volume : Measure TripleFree),
      v (Guard.insertThree k a (Guard.third (k ∘ a) q)) l =
      w (Guard.insertThree k a (Guard.third (k ∘ a) q)) l := by
    have hprod : ∀ᵐ z ∂(volume : Measure (TripleBase a × TripleFree)),
        ∀ᵐ q ∂(volume : Measure TripleFree), v (e.symm (z.1, q)) l = w (e.symm (z.1, q)) l :=
      Measure.quasiMeasurePreserving_fst.ae hbase
    simpa only [e, tripleInjectionChart_symm_replace] using he.quasiMeasurePreserving.ae hprod
  filter_upwards [hshell] with k hk Q
  simp only [Guard.average]
  by_cases hactive : (∀ i, l (a i) = sc) ∧ Guard.retained c j (k ∘ a)
  · rw [ite_eq_left hactive, ite_eq_left hactive]
    congr 1
    exact integral_congr_ae (ae_restrict_of_ae hk)
  · rw [ite_eq_right hactive, ite_eq_right hactive]

private theorem guardAverage_eq_sliceAverage {n : ℕ} (c : Constants) (j : ℕ) (Q : Mat3)
    (v : Sector n) (a : Fin 3 ↪ Fin n) (k : Shell n) (l : Spins n)
    (hs : ∀ i, l (a i) = sc) :
    Guard.average c j Q v a k l =
      sliceAverage c j Q (tripleInjectionChart a k).1.2
        (fun q => v ((tripleInjectionChart a).symm ((tripleInjectionChart a k).1, q)) l)
        (tripleInjectionChart a k).2 := by
  simp only [sliceAverage, setAverage_eq, Complex.real_smul, Complex.ofReal_inv,
    tripleInjectionChart_symm_replace]
  have hD : sliceCell c j Q (tripleInjectionChart a k).1.2 (tripleInjectionChart a k).2 =
      {q | Guard.retained c j (k ∘ a) ∧ q ∈ Guard.fibre c j Q (k ∘ a)} := by
    unfold sliceCell
    rw [tripleInjectionChart_selected]
  rw [hD]
  by_cases hr : Guard.retained c j (k ∘ a)
  · simp only [Guard.average, ite_eq_left (And.intro hs hr)]
    rw [show {q | Guard.retained c j (k ∘ a) ∧ q ∈ Guard.fibre c j Q (k ∘ a)} =
      Guard.fibre c j Q (k ∘ a) by ext q; simp [hr], div_eq_mul_inv, mul_comm]
  · simp [Guard.average, hr]

private theorem sliceAverage_product_sq_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (c : Constants) (j : ℕ) (Q : Mat3) (t : X → Space3)
    {f A : X × TripleFree → ℂ} (hf : Measurable f) (hA : Measurable A)
    (hf2 : MemLp f 2 (μ.prod volume))
    (hAs : ∀ b p, A (b, p) = sliceAverage c j Q (t b) (fun q => f (b, q)) p) :
    (∫⁻ z, ENNReal.ofReal (‖A z‖ ^ 2) ∂μ.prod volume) ≤
      ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂μ.prod volume := by
  let F (z : X × TripleFree) := ENNReal.ofReal (‖f z‖ ^ 2)
  let G (z : X × TripleFree) := ENNReal.ofReal (‖A z‖ ^ 2)
  have hF : Measurable F := (hf.norm.pow_const 2).ennreal_ofReal
  have hG : Measurable G := (hA.norm.pow_const 2).ennreal_ofReal
  have hsq := (memLp_two_iff_integrable_sq_norm hf2.aestronglyMeasurable).mp hf2
  calc
    _ = ∫⁻ b, ∫⁻ p, G (b, p) ∂volume ∂μ := lintegral_prod G hG.aemeasurable
    _ ≤ ∫⁻ b, ∫⁻ p, F (b, p) ∂volume ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hsq.prod_right_ae] with b hb
      have hm₀ := hf.comp (measurable_prodMk_left (x := b))
      have hm : Measurable (fun p : TripleFree => f (b, p)) := hm₀
      have hp := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hb
      simpa only [G, F, hAs] using sliceAverage_lintegral_sq_le c j Q (t b) hm hp
    _ = ∫⁻ z, F z ∂μ.prod volume := (lintegral_prod F hF.aemeasurable).symm

private theorem guardAverage_lintegral_sq_le_of_measurable {n : ℕ} (c : Constants) (j : ℕ)
    (Q : Mat3) (v : Sector n) (a : Fin 3 ↪ Fin n) (l : Spins n)
    (hv : Measurable (fun k => v k l)) (hv2 : MemLp (fun k => v k l) 2 volume) :
    (∫⁻ k, ENNReal.ofReal (‖Guard.average c j Q v a k l‖ ^ 2)) ≤
      ∫⁻ k, ENNReal.ofReal (‖v k l‖ ^ 2) := by
  by_cases hs : ∀ i, l (a i) = sc
  swap
  · simp [Guard.average, hs]
  let e := tripleInjectionChart a
  have he : MeasurePreserving e.symm volume volume := (tripleInjectionChart_preserving a).symm e
  let f (z : TripleBase a × TripleFree) := v (e.symm z) l
  let A (z : TripleBase a × TripleFree) := Guard.average c j Q v a (e.symm z) l
  have hf : Measurable f := hv.comp e.symm.measurable
  have hA₀ := (measurable_guardAverage c j v a l hv).comp (measurable_prodMk_left (x := Q))
  have hA : Measurable A := hA₀.comp e.symm.measurable
  have hf2 : MemLp f 2 volume := hv2.comp_measurePreserving he
  have hAs (b : TripleBase a) (p : TripleFree) :
      A (b, p) = sliceAverage c j Q b.2 (fun q => f (b, q)) p := by
    have hchart : tripleInjectionChart a (e.symm (b, p)) = (b, p) := e.apply_symm_apply _
    simp only [A, f]
    rw [guardAverage_eq_sliceAverage c j Q v a (e.symm (b, p)) l hs, hchart]
  have hbound := sliceAverage_product_sq_le (volume : Measure (TripleBase a)) c j Q
    Prod.snd hf hA hf2 hAs
  calc
    _ = ∫⁻ z, ENNReal.ofReal (‖A z‖ ^ 2) := by
      exact (he.lintegral_comp_emb e.symm.measurableEmbedding
        (fun k => ENNReal.ofReal (‖Guard.average c j Q v a k l‖ ^ 2))).symm
    _ ≤ ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) := hbound
    _ = _ := he.lintegral_comp_emb e.symm.measurableEmbedding (fun k => ENNReal.ofReal (‖v k l‖ ^ 2))

private theorem eLpNorm_two_eq_sq_lintegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, ← ofReal_norm,
    ENNReal.ofReal_pow (norm_nonneg _)]

/-- The shell operator defined by the prescribed triple-cell average is an L² contraction
for each frame, occupied sector, selected ordered injection and spin component. -/
theorem guardAverage_memLp_and_eLpNorm_le {n : ℕ} (c : Constants) (j : ℕ) (Q : Mat3)
    (v : Sector n) (a : Fin 3 ↪ Fin n) (l : Spins n)
    (hv : MemLp (fun k => v k l) 2 volume) :
    MemLp (fun k => Guard.average c j Q v a k l) 2 volume ∧
      eLpNorm (fun k => Guard.average c j Q v a k l) 2 volume ≤
        eLpNorm (fun k => v k l) 2 volume := by
  let w : Sector n := fun k _ => hv.aestronglyMeasurable.mk (fun k => v k l) k
  have hmeas : Measurable (fun k => w k l) := hv.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hrep : (fun k => v k l) =ᵐ[volume] fun k => w k l := hv.aestronglyMeasurable.ae_eq_mk
  have hw := MemLp.ae_eq hrep hv
  have hA : (fun k => Guard.average c j Q v a k l) =ᵐ[volume]
      fun k => Guard.average c j Q w a k l :=
    (guardAverage_congr_ae c j a l hrep).mono fun _ h => h Q
  have hm₀ := (measurable_guardAverage c j w a l hmeas).comp (measurable_prodMk_left (x := Q))
  have hm : AEStronglyMeasurable (fun k => Guard.average c j Q w a k l) volume :=
    hm₀.aestronglyMeasurable
  have hle : eLpNorm (fun k => Guard.average c j Q v a k l) 2 volume ≤
      eLpNorm (fun k => v k l) 2 volume := by
    rw [eLpNorm_congr_ae hA, eLpNorm_congr_ae hrep,
      eLpNorm_two_eq_sq_lintegral hm, eLpNorm_two_eq_sq_lintegral hw.aestronglyMeasurable]
    exact ENNReal.rpow_le_rpow
      (guardAverage_lintegral_sq_le_of_measurable c j Q w a l hmeas hw) (by norm_num)
  exact ⟨memLp_iff.mpr (hle.trans_lt hv.eLpNorm_lt_top), hle⟩

end QG.Scalar.Fields
