import QG.Scalar.Fields.Returns.Closing.RareReturnOuterCountGuards

/-! The chosen visible-energy block and all four common carrier tests
of Volume I, `sp:I:qu:visible`. -/

noncomputable section

open Set MeasureTheory Filter
open scoped Classical Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering

private def outerDyadic (j : ℕ) : ℝ := (2 : ℝ)^j

private def outerVisibleCut (j : ℕ) : ℝ := (outerDyadic j ^ (4 : ℕ))⁻¹

private def outerVisibleBand (c : Constants) (j : ℕ) : Set Space3 :=
  {k | outerVisibleCut j ≤ frequency c k}

private theorem outerVisibleBand_measurable (c : Constants) (j : ℕ) :
    MeasurableSet (outerVisibleBand c j) :=
  measurableSet_le measurable_const (measurable_const.mul continuous_norm.measurable)

private def outerVisibleSquare (c : Constants) (j : ℕ) : ShellObservable ℝ where
  value n k := ∑ i : Fin n, if k i ∈ outerVisibleBand c j then frequency c (k i)^2 else 0
  measurable n := by
    refine Finset.measurable_sum _ fun i _ => ?_
    have hm : Measurable (fun k : Shell n => frequency c (k i)) :=
      measurable_const.mul (measurable_pi_apply i).norm
    exact (hm.pow_const 2).ite ((measurable_pi_apply i) (outerVisibleBand_measurable c j))
      measurable_const
  perm _ π k := by
    simp only [Function.comp_apply]
    exact Equiv.sum_comp π fun i =>
      if k i ∈ outerVisibleBand c j then frequency c (k i)^2 else 0

/-- A dyad is eligible precisely when the energy of the legs above its own
inverse fourth-power frequency clears that dyad. -/
def outerVisibleEligible (c : Constants) (first j : ℕ) {n : ℕ} (k : Shell n) : Prop :=
  first ≤ j ∧ outerDyadic j ≤ rareReturn_outerVisibleEnergy c (outerVisibleCut j) k

/-- The selected dyad is the largest eligible one. The definition uses its
level set directly, so the empty case contributes no common row. -/
def outerVisibleSelected (c : Constants) (first j : ℕ) {n : ℕ} (k : Shell n) : Prop :=
  outerVisibleEligible c first j k ∧ ∀ i > j, ¬ outerVisibleEligible c first i k

private theorem outerVisible_le_total (c : Constants) (j : ℕ) {n : ℕ} (k : Shell n) :
    rareReturn_outerVisibleEnergy c (outerVisibleCut j) k ≤ Body.energy c k := by
  unfold rareReturn_outerVisibleEnergy Body.energy
  apply Finset.sum_le_sum
  intro i _
  split
  · rfl
  · exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

/-- Selection is attained whenever some dyad is eligible. The total energy
provides a finite upper index even when the visibility threshold is moving. -/
theorem outerVisibleSelected_exists (c : Constants) (first : ℕ) {n : ℕ} (k : Shell n)
    (h : ∃ j, outerVisibleEligible c first j k) : ∃! j, outerVisibleSelected c first j k := by
  have hPow : Tendsto outerDyadic atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hPow.eventually_gt_atTop (Body.energy c k))
  have hBound (j : ℕ) (hj : outerVisibleEligible c first j k) : j ≤ m := by
    by_contra hNo
    exact (hm j (by omega)).not_ge (hj.2.trans (outerVisible_le_total c j k))
  let P (j : ℕ) := outerVisibleEligible c first j k
  let j := Nat.findGreatest P m
  obtain ⟨i, hi⟩ := h
  have hj : P j := Nat.findGreatest_spec (hBound i hi) hi
  have hjMax : ∀ l, P l → l ≤ j := fun l hl => Nat.le_findGreatest (hBound l hl) hl
  refine ⟨j, ⟨hj, fun l hlt hl => hlt.not_ge (hjMax l hl)⟩, ?_⟩
  intro l hl
  exact (hjMax l hl.1).antisymm (not_lt.mp fun hlt => hl.2 j hlt hj)

private theorem outerVisibleEligible_measurable (c : Constants) (first j n : ℕ) :
    MeasurableSet {k : Shell n | outerVisibleEligible c first j k} := by
  by_cases hj : first ≤ j
  · have hm : Measurable (fun k : Shell n => rareReturn_outerVisibleEnergy c (outerVisibleCut j) k) :=
      (rareReturn_outerVisibleObservable c (outerVisibleCut j)).measurable n
    simpa only [outerVisibleEligible, hj, true_and] using measurableSet_le
      (f := fun _ : Shell n => outerDyadic j) measurable_const hm
  · simp [outerVisibleEligible, hj]

private theorem outerVisibleSelected_measurable (c : Constants) (first j n : ℕ) :
    MeasurableSet {k : Shell n | outerVisibleSelected c first j k} := by
  have hEq : {k : Shell n | outerVisibleSelected c first j k} =
      {k | outerVisibleEligible c first j k} ∩
        ⋂ i : ℕ, {k | j < i → ¬ outerVisibleEligible c first i k} := by
    ext k
    simp only [outerVisibleSelected, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [hEq]
  apply (outerVisibleEligible_measurable c first j n).inter
  refine MeasurableSet.iInter fun i => ?_
  by_cases hi : j < i
  · convert (outerVisibleEligible_measurable c first i n).compl using 1
    ext k
    simp [hi]
  · simp [hi]

private theorem outerVisibleSelected_perm (c : Constants) (first j : ℕ) {n : ℕ}
    (π : Equiv.Perm (Fin n)) (k : Shell n) :
    outerVisibleSelected c first j (k ∘ π) ↔ outerVisibleSelected c first j k := by
  have hE (i : ℕ) : rareReturn_outerVisibleEnergy c (outerVisibleCut i) (k ∘ π) =
      rareReturn_outerVisibleEnergy c (outerVisibleCut i) k :=
    (rareReturn_outerVisibleObservable c (outerVisibleCut i)).perm n π k
  simp only [outerVisibleSelected, outerVisibleEligible, hE]

/-- The original visible carrier includes the selected dyad, total energy
upper bound, visible square lower bound and visible count lower bound. -/
def outerVisibleCarrier (c : Constants) (first j : ℕ) (stage : ℕ → ℕ) {n : ℕ}
    (k : Shell n) : Prop :=
  outerVisibleSelected c first j k ∧ Body.energy c k ≤ 10^5 * outerDyadic j ∧
    (1 + (stage j : ℝ))⁻¹ ≤ (outerVisibleSquare c j).value n k ∧
    5 ≤ (relativeEntry_countBandNumber (outerVisibleBand c j) (outerVisibleBand_measurable c j)).value n k

private theorem outerVisibleCarrier_measurable (c : Constants) (first j : ℕ) (stage : ℕ → ℕ)
    (n : ℕ) : MeasurableSet {k : Shell n | outerVisibleCarrier c first j stage k} := by
  have hE : Measurable (fun k : Shell n => Body.energy c k) := by
    unfold Body.energy
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i).norm
  exact (outerVisibleSelected_measurable c first j n).inter
    ((measurableSet_le hE measurable_const).inter
      ((measurableSet_le measurable_const ((outerVisibleSquare c j).measurable n)).inter
        (measurableSet_le measurable_const
          ((relativeEntry_countBandNumber _ (outerVisibleBand_measurable c j)).measurable n))))

private def outerVisibleCarrierObservable (c : Constants) (first j : ℕ) (stage : ℕ → ℕ) :
    ShellObservable ℝ where
  value _ k := if outerVisibleCarrier c first j stage k then 1 else 0
  measurable n := measurable_const.ite (outerVisibleCarrier_measurable c first j stage n) measurable_const
  perm n π k := by
    have hE : Body.energy c (k ∘ π) = Body.energy c k :=
      Equiv.sum_comp π fun i => frequency c (k i)
    simp only [outerVisibleCarrier, outerVisibleSelected_perm, hE, ShellObservable.perm]
    split_ifs with h <;> simp [h]

/-- The physical projection of the common subtraction row, using the
original position-independent tests in the order of `sp:I:qu:visible`. -/
def outerVisibleCarrierProjection {H : Hilbert} (S : Sectors H)
    (c : Constants) (first j : ℕ) (stage : ℕ → ℕ) : Op H :=
  ((outerVisibleCarrierObservable c first j stage).spectral S).P {1}

private theorem outerVisibleCarrier_mem (c : Constants) (first j : ℕ) (stage : ℕ → ℕ)
    {n : ℕ} (k : Shell n) :
    (outerVisibleCarrierObservable c first j stage).value n k ∈ ({1} : Set ℝ) ↔
      outerVisibleCarrier c first j stage k := by
  change (if outerVisibleCarrier c first j stage k then (1 : ℝ) else 0) ∈
    ({1} : Set ℝ) ↔ _
  by_cases h : outerVisibleCarrier c first j stage k <;> simp [h]

/-- Applying the visible-count gate before the common row leaves the
same carrier projection. This discharges the right count support in
the low-count kernel proof on the original physical modes. -/
theorem outerVisibleCarrierProjection_count {H : Hilbert} (S : Sectors H)
    (c : Constants) (first j : ℕ) (stage : ℕ → ℕ) :
    (outerVisibleCarrierProjection S c first j stage).comp
      (((relativeEntry_countBandNumber (outerVisibleBand c j) (outerVisibleBand_measurable c j)).spectral S).P
        (Ici 5)) = outerVisibleCarrierProjection S c first j stage := by
  let A := outerVisibleCarrierObservable c first j stage
  let B := relativeEntry_countBandNumber (outerVisibleBand c j) (outerVisibleBand_measurable c j)
  let P := (B.spectral S).P (Ici 5)
  ext v : 1
  apply S.ext
  intro n
  filter_upwards [A.spectral_event S {1} (measurableSet_singleton 1) n (P v),
    A.spectral_event S {1} (measurableSet_singleton 1) n v,
    B.spectral_event S (Ici 5) measurableSet_Ici n v] with k h₁ h₂ h₃
  change S.wave n ((A.spectral S).P {1} (P v)) k = S.wave n ((A.spectral S).P {1} v) k
  rw [h₁, h₂, h₃]
  split_ifs with hA hB
  · rfl
  · exact (hB ((outerVisibleCarrier_mem c first j stage k).mp hA).2.2.2).elim
  · rfl

/-- Distinct selected dyads have orthogonal common carriers even
when the visible frequencies at their two thresholds overlap. -/
theorem outerVisibleCarrierProjection_orthogonal {H : Hilbert} (S : Sectors H)
    (c : Constants) (first : ℕ) (stage : ℕ → ℕ) {i j : ℕ} (hij : i ≠ j) :
    (outerVisibleCarrierProjection S c first i stage).comp
      (outerVisibleCarrierProjection S c first j stage) = 0 := by
  let A := outerVisibleCarrierObservable c first i stage
  let B := outerVisibleCarrierObservable c first j stage
  let P := (B.spectral S).P {1}
  ext v : 1
  apply S.ext
  intro n
  filter_upwards [A.spectral_event S {1} (measurableSet_singleton 1) n (P v),
    B.spectral_event S {1} (measurableSet_singleton 1) n v, wave_zero S n] with k hA hB hZero
  change S.wave n ((A.spectral S).P {1} (P v)) k = S.wave n 0 k
  change S.wave n 0 k = 0 at hZero
  rw [hA, hB, hZero]
  split_ifs with hi hj
  · have hA := ((outerVisibleCarrier_mem c first i stage k).mp hi).1
    have hB := ((outerVisibleCarrier_mem c first j stage k).mp hj).1
    rcases lt_or_gt_of_ne hij with hij | hij
    · exact (hA.2 j hij hB.1).elim
    · exact (hB.2 i hij hA.1).elim
  · rfl
  · rfl

/-- The common carrier misses the physical vacuum through four particles
at every free energy, because its visible count is at least five. -/
theorem outerVisibleCarrierProjection_low_count {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (first j : ℕ) (stage : ℕ → ℕ)
    {v : x.H.E} (hv : finiteCount x 4 v) :
    outerVisibleCarrierProjection S c first j stage v = 0 := by
  have h := DFunLike.congr_fun (outerVisibleCarrierProjection_count S c first j stage) v
  rw [← h, ContinuousLinearMap.comp_apply,
    rareReturn_outer_visible_count_zero S hF (outerVisibleBand_measurable c j) hv, map_zero]

end QG.Scalar.Fields
