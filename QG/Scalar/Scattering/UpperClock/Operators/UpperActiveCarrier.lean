import QG.Scalar.Scattering.Delay.DelayPieceProjection
import QG.Canonical.CellRegion

/-! Measurability of the free carrier and the exact upper trial region. -/

noncomputable section
open Set MeasureTheory
open scoped Classical

namespace QG.Canonical.CellRegion
open ScalarModel RadialDelay

theorem energy_measurable (c : Constants) (n : ℕ) :
    Measurable (energy c : Shell n → ℝ) :=
  ((Boson.ShellObservable.charge c.hbar).measurable n).fst.div_const _

theorem legEnergy_measurable (c : Constants) :
    Measurable (legEnergy c) := by
  unfold legEnergy
  fun_prop

theorem energy_nonneg (c : Constants) {n : ℕ} (k : Shell n) : 0 ≤ energy c k := by
  unfold energy
  rw [Boson.freeTotal_time]
  exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg c.quantum.le
    (norm_nonneg (k i))) (Real.sqrt_nonneg _)

theorem legEnergy_nonneg (c : Constants) (p : Space3) : 0 ≤ legEnergy c p := by
  unfold legEnergy
  exact div_nonneg (mul_nonneg c.quantum.le (norm_nonneg _)) (Real.sqrt_nonneg _)

/-- Every shell is in one integer logarithmic piece whenever it passes the
window tests. The canonical measurability of the pieces gives that of the
whole window. -/
theorem windowSet_measurable {c : Constants} {M : UpperMesh} (d : Design c M) (n : ℕ) :
    MeasurableSet (windowSet c d.windows n) := by
  have h : windowSet c d.windows n = ⋃ a : ℤ, pieceSet c d.windows n a := by
    ext k
    rw [mem_iUnion]
    constructor
    · intro hk
      let z := Real.log ((energy c k)^2 / n) / (2 * Real.log (1 + d.windows.δ)) -
        n * Real.sqrt 2
      exact ⟨⌊z⌋, hk, Int.floor_le z, by exact_mod_cast Int.lt_floor_add_one z⟩
    · rintro ⟨a, ha⟩
      exact ha.1
  rw [h]
  exact MeasurableSet.iUnion (d.pieceBorel n)

private def endpoint (c : Constants) {n : ℕ} (i : Option (Fin n)) (k : Shell n) : ℝ :=
  i.elim 0 (fun j => legEnergy c (k j))

private theorem endpoint_measurable (c : Constants) {n : ℕ} (i : Option (Fin n)) :
    Measurable (endpoint c i) := by
  cases i
  · exact measurable_const
  · exact (legEnergy_measurable c).comp (measurable_pi_apply _)

private theorem interval_energy_measurable (c : Constants) {n : ℕ}
    {lo hi : Shell n → ℝ} (hl : Measurable lo) (hh : Measurable hi) :
    Measurable (fun k : Shell n =>
      ∑ i ∈ Finset.univ.filter (fun i => legEnergy c (k i) ∈ Icc (lo k) (hi k)),
        legEnergy c (k i)) := by
  simp_rw [Finset.sum_filter]
  apply Finset.measurable_sum
  intro i _
  have h := (legEnergy_measurable c).comp (measurable_pi_apply (X := fun _ : Fin n => Space3) i)
  exact h.ite ((measurableSet_le hl h).inter (measurableSet_le h hh)) measurable_const

private theorem carrier_endpoints (c : Constants) {n : ℕ} (k : Shell n) :
    (∃ lo hi : ℝ, 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ (Real.log (energy c k))^3 / energy c k ∧
      hi - lo ≤ (energy c k) ^ (-(3/2 : ℝ)) ∧
      energy c k/4 ≤ ∑ i ∈ Finset.univ.filter (fun i => legEnergy c (k i) ∈ Icc lo hi),
        legEnergy c (k i)) ↔
    ∃ a b : Option (Fin n), 0 ≤ endpoint c a k ∧ endpoint c a k ≤ endpoint c b k ∧
      endpoint c b k ≤ (Real.log (energy c k))^3 / energy c k ∧
      endpoint c b k - endpoint c a k ≤ (energy c k) ^ (-(3/2 : ℝ)) ∧
      energy c k/4 ≤ ∑ i ∈ Finset.univ.filter
        (fun i => legEnergy c (k i) ∈ Icc (endpoint c a k) (endpoint c b k)),
        legEnergy c (k i) := by
  refine ⟨?_, fun ⟨a,b,h⟩ => ⟨_,_,h⟩⟩
  rintro ⟨lo, hi, hlo, hle, hhi, hwidth, hsum⟩
  let e (i : Fin n) := legEnergy c (k i)
  let S := Finset.univ.filter fun i => e i ∈ Icc lo hi
  change energy c k / 4 ≤ ∑ i ∈ S, e i at hsum
  by_cases hS : S.Nonempty
  · let T := S.image e
    have hT := hS.image e
    obtain ⟨a, ha, heq₁⟩ := Finset.mem_image.mp (T.min'_mem hT)
    obtain ⟨b, hb, heq₂⟩ := Finset.mem_image.mp (T.max'_mem hT)
    have hma : lo ≤ e a := ((Finset.mem_filter.mp ha).2).1
    have hmb : e b ≤ hi := ((Finset.mem_filter.mp hb).2).2
    have hab : e a ≤ e b := by
      rw [heq₁]
      exact T.min'_le _ (Finset.mem_image_of_mem e hb)
    refine ⟨some a, some b, hlo.trans hma, hab, hmb.trans hhi, ?_, ?_⟩
    · change e b - e a ≤ _
      linarith
    · apply hsum.trans
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi'
        have hiT := Finset.mem_image_of_mem e hi'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change e a ≤ e i ∧ e i ≤ e b
          rw [heq₁, heq₂]
          exact ⟨T.min'_le _ hiT, T.le_max' _ hiT⟩⟩
      · intro i _ _
        exact legEnergy_nonneg c (k i)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty] at hsum
    refine ⟨none, none, le_rfl, le_rfl, hlo.trans (hle.trans hhi), ?_, ?_⟩
    · exact (sub_self (0 : ℝ)).trans_le ((sub_nonneg.mpr hle).trans hwidth)
    · exact hsum.trans (Finset.sum_nonneg fun i _ => legEnergy_nonneg c (k i))

theorem carrier_measurable (c : Constants) (W : Windows) (start : ℝ) (n : ℕ) :
    MeasurableSet {k : Shell n | carrier c W start k} := by
  let E : Shell n → ℝ := energy c
  have hE := energy_measurable c n
  let A := {k : Shell n | start ≤ E k ∧ 5 ≤ n ∧ (n : ℝ) ≤ E k ^ 3 ∧
    (1 + (W.stage ((n : ℝ) ^ (1/4 : ℝ)) : ℝ))⁻¹ ≤ E k ^ 2 / n}
  let B (a b : Option (Fin n)) := {k : Shell n |
    0 ≤ endpoint c a k ∧ endpoint c a k ≤ endpoint c b k ∧
    endpoint c b k ≤ (Real.log (E k)) ^ 3 / E k ∧
    endpoint c b k - endpoint c a k ≤ (E k) ^ (-(3/2 : ℝ)) ∧
    E k/4 ≤ ∑ i ∈ Finset.univ.filter
      (fun i => legEnergy c (k i) ∈ Icc (endpoint c a k) (endpoint c b k)),
      legEnergy c (k i)}
  have he : {k : Shell n | carrier c W start k} = A ∩ ⋃ a, ⋃ b, B a b := by
    ext k
    simp only [A, B, mem_ofPred_eq, mem_inter_iff, mem_iUnion, and_assoc, carrier, E,
      carrier_endpoints]
  rw [he]
  apply MeasurableSet.inter
  · exact (measurableSet_le measurable_const hE).inter
      ((MeasurableSet.const _).inter ((measurableSet_le measurable_const (hE.pow_const 3)).inter
        (measurableSet_le measurable_const ((hE.pow_const 2).div_const _))))
  · refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => ?_
    have ha := endpoint_measurable c a
    have hb := endpoint_measurable c b
    have hp : Measurable (fun k : Shell n => E k ^ (-(3/2 : ℝ))) := by
      have ht : (fun k : Shell n => E k ^ (-(3/2 : ℝ))) =
          fun k => if E k = 0 then 0 else Real.exp (Real.log (E k) * (-(3/2 : ℝ))) := by
        funext k
        rcases (energy_nonneg c k).eq_or_lt with h | h
        · have hz : E k = 0 := h.symm
          simp [hz, Real.zero_rpow (show (-(3/2 : ℝ)) ≠ 0 by norm_num)]
        · rw [ite_eq_right h.ne', Real.rpow_def_of_pos h]
      rw [ht]
      exact Measurable.ite (measurableSet_eq_fun hE measurable_const) measurable_const
        (Real.measurable_exp.comp ((Real.measurable_log.comp hE).mul_const _))
    exact (measurableSet_le measurable_const ha).inter ((measurableSet_le ha hb).inter
      ((measurableSet_le hb (((Real.measurable_log.comp hE).pow_const 3).div hE)).inter
        ((measurableSet_le (hb.sub ha) hp).inter
          (measurableSet_le (hE.div_const 4) (interval_energy_measurable c ha hb)))))

private theorem theta_measurable (F : Profiles) (j : ℕ) : Measurable (theta F j) := by
  unfold theta
  apply Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
  exact ((F.stepSmooth 0).continuous.measurable.comp (measurable_id.mul_const _)).mul
    (Real.measurable_cos.comp ((F.turnSmooth 0).continuous.measurable.comp
      ((Real.measurable_log.sub_const _).div_const _)))

private theorem omega_measurable (c : Constants) (r : ℝ) : Measurable (omega c r) := by
  unfold omega
  fun_prop

private theorem weightedEnergy_measurable (c : Constants) (r : ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) (n : ℕ) : Measurable (weightedEnergy c r f : Shell n → ℝ) := by
  unfold weightedEnergy
  refine (Finset.measurable_sum _ fun i _ => ?_).div_const _
  exact ((legEnergy_measurable c).comp (measurable_pi_apply i)).mul
    (hf.comp ((omega_measurable c r).comp (measurable_pi_apply i)))

private theorem vectorV_measurable (c : Constants) (F : Profiles) (j n : ℕ) (r : ℝ) :
    Measurable (vectorV c F j r : Shell n → Space3) := by
  unfold vectorV
  have hm : Measurable (fun k : Shell n => ∑ i, (legEnergy c (k i) *
      theta F j (omega c r (k i)) ^ 2) • unitDirection (k i)) := by
    refine Finset.measurable_sum _ fun i _ => ?_
    have h : Measurable (fun k : Shell n => k i) := measurable_pi_apply i
    apply (((legEnergy_measurable c).comp h).mul
      (((theta_measurable F j).comp ((omega_measurable c r).comp h)).pow_const 2)).smul
    unfold unitDirection
    exact h.norm.inv.smul h
  exact hm.const_smul r⁻¹

theorem activeSet_measurable {c : Constants} {M : UpperMesh} (d : Design c M)
    (F : Profiles) (a carrierStart : ℝ) (trialPower n : ℕ) :
    MeasurableSet (activeSet c d.windows F a carrierStart trialPower n) := by
  rw [show activeSet c d.windows F a carrierStart trialPower n =
      ⋃ i : ℕ, {k | trialPower ≤ i ∧ dyadRegion c d.windows F a carrierStart i k} by
    ext k
    simp [activeSet]]
  refine MeasurableSet.iUnion fun i => ?_
  let r := scale i
  let j := d.windows.stage r
  have hU : Measurable (U c F j r : Shell n → ℝ) :=
    weightedEnergy_measurable c r (((F.lambdaSmooth j 0).continuous.measurable).pow_const 2) n
  have hV : Measurable (V c F j r : Shell n → ℝ) :=
    weightedEnergy_measurable c r ((theta_measurable F j).pow_const 2) n
  have hD : Measurable (D c F j r : Shell n → ℝ) :=
    (hV.pow_const 2).sub ((vectorV_measurable c F j n r).norm.pow_const 2)
  exact (MeasurableSet.const _).inter ((windowSet_measurable d n).compl.inter
    ((carrier_measurable c d.windows carrierStart n).compl.inter ((MeasurableSet.const _).inter
      ((measurableSet_Icc.preimage ((energy_measurable c n).div_const r)).inter
        ((measurableSet_le measurable_const hU).inter (measurableSet_le measurable_const hD))))))

end QG.Canonical.CellRegion
