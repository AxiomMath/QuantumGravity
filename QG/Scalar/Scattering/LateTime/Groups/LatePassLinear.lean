import QG.Scalar.Scattering.LateTime.Groups.LatePass

/-! Fixed spin sums and numerical factors commute with a uniform choice
of exponents for the band family. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering.LatePass

open private lateMany_mul_pow lateMany_mul_inv_pow from QG.Scalar.Scattering.LateTime.Waves.LateManyLinear

variable {X Y ι : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {P : LateFamily X} {Q : LateFamily Y}
    {T T' : ι → X →L[ℂ] Y}

theorem zero (hq : LateLinear Q) : LatePass P Q (fun _ : ι => 0) := by
  refine ⟨⟨0,le_rfl,fun _ => (norm_zero).le⟩,?_⟩
  intro F hF
  refine ⟨F, hF, ?_⟩
  intro _ k
  refine ⟨0, ?_⟩
  intro b
  refine ⟨0, ?_⟩
  intro H _
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with s hs
  intro t _ _ u _
  refine ⟨0, ?_, hq.mono hq.zero le_rfl ?_ ?_⟩
  · simpa only [zero_apply, sub_zero, norm_zero] using pow_nonneg hs.1.le k
  · exact inv_nonneg.mpr (pow_nonneg hs.1.le _)
  · exact mul_nonneg (abs_nonneg t) (pow_nonneg hs.1.le b)

theorem add (h : LatePass P Q T) (h' : LatePass P Q T') (hp : LateMonotone P)
    (hQ : LateLinear Q) : LatePass P Q (fun i => T i + T' i) := by
  obtain ⟨A,hA,hT⟩ := h.bounded
  obtain ⟨B,hB,hT'⟩ := h'.bounded
  refine ⟨⟨A+B,add_nonneg hA hB,fun i =>
    (norm_add_le _ _).trans (add_le_add (hT i) (hT' i))⟩,?_⟩
  intro F hF
  obtain ⟨E, hE, hT⟩ := h.act F hF
  obtain ⟨E', hE', hT'⟩ := h'.act F hF
  refine ⟨min E E', lt_min hE hE', ?_⟩
  intro p k
  obtain ⟨q, hq⟩ := hT p (k+1)
  obtain ⟨q', hq'⟩ := hT' p (k+1)
  refine ⟨max q q'+1, ?_⟩
  intro b
  obtain ⟨l, hl⟩ := hq (b+1)
  obtain ⟨l', hl'⟩ := hq' (b+1)
  refine ⟨max l l', ?_⟩
  intro H hH
  filter_upwards [hl H ((le_max_left _ _).trans hH), hl' H ((le_max_right _ _).trans hH),
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/2)] with s h₁ h₂ hs
  intro t ht i u hu
  have hs₁ : s ≤ 1 := hs.2.le.trans (by norm_num)
  have hsmall : 2*s ≤ 1 := by linarith [hs.2]
  have hpowers {a b : ℕ} (hab : a ≤ b) : s^b ≤ s^a :=
    pow_le_pow_of_le_one hs.1.le hs₁ hab
  have hinput {a : ℕ} (ha : a ≤ max l l') : |t| * s^(max l l') ≤ |t| * s^a :=
    mul_le_mul_of_nonneg_left (hpowers ha) (abs_nonneg t)
  obtain ⟨v, hv, hvWave⟩ := h₁ t ht i u (hp hu (min_le_left _ _) le_rfl (hinput (le_max_left _ _)))
  obtain ⟨w, hw, hwWave⟩ := h₂ t ht i u (hp hu (min_le_right _ _) le_rfl (hinput (le_max_right _ _)))
  have hsize {a : ℕ} (ha : a ≤ max q q') : (s^a)⁻¹ ≤ (s^(max q q'))⁻¹ :=
    (inv_le_inv₀ (pow_pos hs.1 _) (pow_pos hs.1 _)).mpr (hpowers ha)
  refine ⟨v+w, ?_, hQ.mono (hQ.add hvWave hwWave) le_rfl ?_ ?_⟩
  · rw [add_apply, add_sub_add_comm]
    apply (norm_add_le _ _).trans ((add_le_add hv hw).trans _)
    rw [← two_mul]
    exact lateMany_mul_pow hs.1.le hsmall k
  · refine (add_le_add (hsize (le_max_left _ _)) (hsize (le_max_right _ _))).trans ?_
    rw [← two_mul]
    exact lateMany_mul_inv_pow hs.1 hsmall _
  · rw [← mul_add, ← two_mul]
    exact mul_le_mul_of_nonneg_left (lateMany_mul_pow hs.1.le hsmall b) (abs_nonneg t)

theorem smul (h : LatePass P Q T) (hQ : LateLinear Q) (z : ℂ) :
    LatePass P Q (fun i => z • T i) := by
  obtain ⟨C,hC,hC'⟩ := h.bounded
  refine ⟨⟨‖z‖*C,by positivity,fun i => (norm_smul z (T i)).trans_le
    (mul_le_mul_of_nonneg_left (hC' i) (norm_nonneg _))⟩,?_⟩
  intro F hF
  obtain ⟨E, hE, hT⟩ := h.act F hF
  refine ⟨E, hE, ?_⟩
  intro p k
  obtain ⟨q, hq⟩ := hT p (k+1)
  refine ⟨q+1, ?_⟩
  intro b
  obtain ⟨l, hl⟩ := hq (b+1)
  refine ⟨l, ?_⟩
  intro H hH
  have hz : 0 < ‖z‖+1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  filter_upwards [hl H hH, Ioo_mem_nhdsGT (div_pos zero_lt_one hz)] with s h₁ hs
  intro t ht i u hu
  have hsmall : ‖z‖ * s ≤ 1 := calc
    _ ≤ s * (‖z‖+1) := by
      rw [mul_comm ‖z‖ s]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hs.1.le
    _ ≤ 1 := ((lt_div_iff₀ hz).mp hs.2).le
  obtain ⟨v, hv, hvWave⟩ := h₁ t ht i u hu
  refine ⟨z • v, ?_, hQ.mono (hQ.smul hvWave z) le_rfl (lateMany_mul_inv_pow hs.1 hsmall q) ?_⟩
  · rw [smul_apply, ← smul_sub, norm_smul]
    exact (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans (lateMany_mul_pow hs.1.le hsmall k)
  · rw [mul_left_comm ‖z‖]
    exact mul_le_mul_of_nonneg_left (lateMany_mul_pow hs.1.le hsmall b) (abs_nonneg t)

theorem sum {κ : Type} (s : Finset κ) {V : κ → ι → X →L[ℂ] Y}
    (hp : LateMonotone P) (hQ : LateLinear Q) (h : ∀ j ∈ s, LatePass P Q (V j)) :
    LatePass P Q (fun i => ∑ j ∈ s, V j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (ι:=ι) (P:=P) hQ)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) hp hQ

end QG.Scalar.Scattering.LatePass
