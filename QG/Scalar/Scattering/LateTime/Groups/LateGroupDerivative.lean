import QG.Scalar.Scattering.LateTime.Groups.LateGroupLine
import QG.Scalar.Scattering.PhaseSpace.Submersion

/-! Log-mass variation of the grouped phase at fixed spatial total. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

private theorem lateGroupActive_left {m n : ℕ} (i : Fin m) :
    i.castAdd n ∈ lateGroupActive m n :=
  Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩

private theorem lateGroupActive_right {m n : ℕ} (i : Fin n) :
    i.natAdd m ∉ lateGroupActive m n := by
  intro hi
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hi
  have h := congrArg Fin.val hj
  change j.val = m + i.val at h
  omega

private theorem lateGroupLine_active_total (c : Constants) (ϑ : Cutoff)
    {m n : ℕ} (z : Shell n) (v : Space3) {q : Shell m} (hq : total q = (1,0)) (y : ℝ) :
    lateGroupVector (lateGroupActive m n) (lateGroupLine c ϑ z v q y) = c.hbar⁻¹ • v ∧
    lateGroupEnergy (lateGroupActive m n) (lateGroupLine c ϑ z v q y) =
      c.hbar⁻¹ * (momentumAt ϑ v y).1 := by
  let p := shellAt q (massAt ϑ y) (momentumAt ϑ v y)
  have hTotal : total p = momentumAt ϑ v y := total_shellAt_momentumAt ϑ q hq v y
  have hSpace : (∑ i, p i) = v := by
    simpa only [total, Prod.snd_sum, nullVec, momentumAt] using congrArg Prod.snd hTotal
  have hEnergy : (∑ i, ‖p i‖) = (momentumAt ϑ v y).1 := by
    simpa only [total, Prod.fst_sum, nullVec] using congrArg Prod.fst hTotal
  have hc : 0 ≤ c.hbar⁻¹ := inv_nonneg.mpr c.quantum.le
  constructor
  · simp only [lateGroupVector, lateGroupActive, Finset.sum_map, Fin.castAddEmb_apply,
      lateGroupLine, Fin.append_left, Pi.smul_apply, ← Finset.smul_sum]
    exact congrArg (fun w : Space3 => c.hbar⁻¹ • w) hSpace
  · simp only [lateGroupEnergy, lateGroupActive, Finset.sum_map, Fin.castAddEmb_apply,
      lateGroupLine, Fin.append_left, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc,
      ← Finset.mul_sum]
    exact congrArg (fun e : ℝ => c.hbar⁻¹ * e) hEnergy

private theorem lateGroupLine_slot_derivative (c : Constants) (ϑ : Cutoff)
    {m n : ℕ} (z : Shell n) (v : Space3) (q : Shell m) (y : ℝ) (j : Fin (m+n)) :
    let L := lateGroupLine c ϑ z v q
    let E := (momentumAt ϑ v y).1
    HasDerivAt (fun r => L r j)
      (if j ∈ lateGroupActive m n then L y j - (‖L y j‖ / E) • v else 0) y := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [lateGroupActive_left, ite_true, lateGroupLine, Fin.append_left, Pi.smul_apply]
    refine ((late_group_leg ϑ v q i y).const_smul c.hbar⁻¹).congr_deriv ?_
    rw [smul_sub, smul_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr c.quantum.le),
      mul_div_assoc]
  · simpa only [lateGroupActive_right, ite_false, lateGroupLine, Fin.append_right]
      using hasDerivAt_const y (z i)

private theorem lateGroupLine_vector_derivative (c : Constants) (ϑ : Cutoff)
    {m n : ℕ} (z : Shell n) (v : Space3) {q : Shell m} (hq : total q = (1,0)) (y : ℝ)
    (B : Finset (Fin (m+n))) :
    let I := lateGroupActive m n
    let L := lateGroupLine c ϑ z v q
    HasDerivAt (fun r => lateGroupVector B (L r))
      ((lateGroupEnergy I (L y))⁻¹ • lateGroupDrift I B (L y)) y := by
  intro I L
  let E := (momentumAt ϑ v y).1
  have hE : 0 < E := (norm_nonneg v).trans_lt (momentumAt_future ϑ v y)
  obtain ⟨hSpace, hEnergy⟩ := lateGroupLine_active_total c ϑ z v hq y
  change lateGroupVector I (L y) = c.hbar⁻¹ • v at hSpace
  change lateGroupEnergy I (L y) = c.hbar⁻¹ * E at hEnergy
  have hEpositive : 0 < lateGroupEnergy I (L y) := by
    rw [hEnergy]
    exact mul_pos (inv_pos.mpr c.quantum) hE
  have hsum := HasDerivAt.fun_sum (u := B) fun j _ =>
    lateGroupLine_slot_derivative c ϑ z v q y j
  change HasDerivAt (fun r => lateGroupVector B (L r))
    (∑ j ∈ B, if j ∈ I then L y j - (‖L y j‖ / E) • v else 0) y at hsum
  apply hsum.congr_deriv
  have hFilter : B.filter (fun j => j ∈ I) = B ∩ I := by ext j; simp
  rw [← Finset.sum_filter, hFilter, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.sum_div]
  change lateGroupVector (B ∩ I) (L y) - (lateGroupEnergy (B ∩ I) (L y) / E) • v =
    (lateGroupEnergy I (L y))⁻¹ • lateGroupDrift I B (L y)
  rw [lateGroupDrift, smul_sub, smul_smul, inv_mul_cancel₀ hEpositive.ne', one_smul,
    hSpace, smul_smul, smul_smul, hEnergy]
  congr 2
  field_simp [c.quantum.ne', hE.ne']

-- The unsigned norm sum is differentiable without the partition hypothesis.
set_option linter.unusedVariables false in
theorem late_group_derivative (c : Constants) (ϑ : Cutoff) {m n g : ℕ}
    (z : Shell n) (v : Space3) {q : Shell m} (hq : total q = (1,0))
    {π : SignedPhasePartition (m+n)} (hp : FieldBlocks g π) (y : ℝ)
    (h : ∀ a ∈ π, lateGroupVector a.1 (lateGroupLine c ϑ z v q y) ≠ 0) :
    HasDerivAt (fun r => lateGroupFrequency π (lateGroupLine c ϑ z v q r))
      (lateGroupSlope (lateGroupActive m n) π (lateGroupLine c ϑ z v q y)) y := by
  rw [lateGroupSlope, lateGroupRate, Finset.sum_div]
  unfold lateGroupFrequency
  apply HasDerivAt.fun_sum
  intro a ha
  have hd := lateGroupLine_vector_derivative c ϑ z v hq y a.1
  have hn := (hasFDerivAt_norm_direction (h a ha)).comp_hasDerivAt y hd
  simpa only [Function.comp_def, innerSL_apply_apply, real_inner_smul_right, div_eq_mul_inv,
    mul_comm] using hn

private theorem lateGroupLine_spectator (c : Constants) (ϑ : Cutoff)
    {m n : ℕ} (z : Shell n) (v : Space3) (q : Shell m) (y r : ℝ)
    (j : Fin (m+n)) (hj : j ∉ lateGroupActive m n) :
    lateGroupLine c ϑ z v q y j = lateGroupLine c ϑ z v q r j := by
  revert hj
  refine Fin.addCases (fun i hi => (hi (lateGroupActive_left i)).elim) (fun i _ => ?_) j
  simp only [lateGroupLine, Fin.append_right]

theorem late_group_constant (c : Constants) (ϑ : Cutoff) {m n g : ℕ}
    (z : Shell n) (v : Space3) {q : Shell m} (hq : total q = (1,0))
    {π : SignedPhasePartition (m+n)} (hp : FieldBlocks g π)
    (ha : ∃ a ∈ π, lateGroupActive m n ⊆ a.1) (y r : ℝ) :
    lateGroupFrequency π (lateGroupLine c ϑ z v q y) =
      lateGroupFrequency π (lateGroupLine c ϑ z v q r) := by
  let I := lateGroupActive m n
  let L := lateGroupLine c ϑ z v q
  obtain ⟨a, haπ, haI⟩ := ha
  have hActive (s : ℝ) : lateGroupVector I (L s) = c.hbar⁻¹ • v :=
    (lateGroupLine_active_total c ϑ z v hq s).1
  have hSplit (B : Finset (Fin (m+n))) (s : ℝ) :
      lateGroupVector B (L s) =
        lateGroupVector (B ∩ I) (L s) + lateGroupVector (B \ I) (L s) :=
    (Finset.sum_inter_add_sum_sdiff B I (L s)).symm
  unfold lateGroupFrequency
  apply Finset.sum_congr rfl
  intro b hb
  apply congrArg (fun w : Space3 => ‖w‖)
  change lateGroupVector b.1 (L y) = lateGroupVector b.1 (L r)
  rw [hSplit b.1 y, hSplit b.1 r]
  have hFixed : lateGroupVector (b.1 \ I) (L y) = lateGroupVector (b.1 \ I) (L r) :=
    Finset.sum_congr rfl fun j hj =>
      lateGroupLine_spectator c ϑ z v q y r j (Finset.mem_sdiff.mp hj).2
  rw [hFixed]
  by_cases hba : b = a
  · subst b
    rw [Finset.inter_eq_right.mpr haI, hActive y, hActive r]
  · have hEmpty : b.1 ∩ I = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨j, hj⟩
      obtain ⟨d, _, hd⟩ := hp.1.2.1 j
      obtain ⟨hjb, hjI⟩ := Finset.mem_inter.mp hj
      exact hba ((hd b ⟨hb, hjb⟩).trans (hd a ⟨haπ, haI hjI⟩).symm)
    rw [hEmpty]
    simp only [lateGroupVector, Finset.sum_empty]

end QG.Scalar.Scattering
