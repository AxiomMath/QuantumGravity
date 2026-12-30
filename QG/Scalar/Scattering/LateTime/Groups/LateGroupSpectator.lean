import QG.Scalar.Scattering.LateTime.Groups.LateGroupRate

/-! On a line varying one spectator, only the direction of its own
block changes. The other terms and every radial drift are fixed. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

variable {n g : ℕ} {π : SignedPhasePartition n} {I : Finset (Fin n)}
    {a : Finset (Fin n) × Bool} {i : Fin n}

theorem measurable_lateGroupRate (I : Finset (Fin n)) (π : SignedPhasePartition n) :
    Measurable (lateGroupRate I π) := by
  unfold lateGroupRate lateGroupDrift lateGroupVector lateGroupEnergy unitDirection
  fun_prop

private theorem drift_update (hi : i ∉ I) (B : Finset (Fin n)) (k : Shell n) (v : Space3) :
    lateGroupDrift I B (Function.update k i v) = lateGroupDrift I B k := by
  have hsum (S : Finset (Fin n)) (hS : S ⊆ I) :
      lateGroupVector S (Function.update k i v) = lateGroupVector S k ∧
      lateGroupEnergy S (Function.update k i v) = lateGroupEnergy S k := by
    have h (j) (hj : j ∈ S) : Function.update k i v j = k j :=
      Function.update_of_ne (fun e : j = i => hi (e ▸ hS hj)) _ _
    exact ⟨Finset.sum_congr rfl h,Finset.sum_congr rfl fun j hj => congrArg norm (h j hj)⟩
  obtain ⟨h₁,h₂⟩ := hsum I (Finset.Subset.refl I)
  obtain ⟨h₃,h₄⟩ := hsum (B ∩ I) Finset.inter_subset_right
  rw [lateGroupDrift,lateGroupDrift,h₁,h₂,h₃,h₄]

private theorem group_rate_update (hp : FieldBlocks g π) (ha : a ∈ π)
    (hi : i ∈ a.1) (hs : i ∉ I) (k : Shell n) :
    ∃ q : Space3, ∃ r : ℝ, ∀ v : Space3,
      lateGroupVector a.1 (Function.update k i v) = v+q ∧
      lateGroupRate I π (Function.update k i v) =
        ⟪unitDirection (v+q),lateGroupDrift I a.1 k⟫_ℝ + r := by
  let q := lateGroupVector (a.1.erase i) k
  let term (z : Shell n) (b : Finset (Fin n) × Bool) :=
    ⟪unitDirection (lateGroupVector b.1 z),lateGroupDrift I b.1 z⟫_ℝ
  refine ⟨q,∑ b ∈ π.erase a, term k b,fun v => ?_⟩
  have hv : lateGroupVector a.1 (Function.update k i v) = v+q := by
    rw [lateGroupVector,← Finset.add_sum_erase _ _ hi,Function.update_self]
    exact congrArg (v+·) (Finset.sum_congr rfl fun j hj =>
      Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _)
  refine ⟨hv,?_⟩
  change ∑ b ∈ π, term (Function.update k i v) b = _
  rw [← Finset.add_sum_erase _ _ ha]
  congr 1
  · unfold term
    rw [hv,drift_update hs]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hn : i ∉ b.1 := fun h => Finset.ne_of_mem_erase hb
    ((hp.1.2.1 i).unique ⟨Finset.mem_of_mem_erase hb,h⟩ ⟨ha,hi⟩)
  have he : lateGroupVector b.1 (Function.update k i v) = lateGroupVector b.1 k :=
    Finset.sum_congr rfl fun j hj =>
      Function.update_of_ne (fun e : j = i => hn (e ▸ hj)) _ _
  unfold term
  rw [he,drift_update hs]

open private late_direction_strip_shifted from QG.Scalar.Scattering.LateTime.Groups.LateTangent

set_option maxHeartbeats 520000 in
theorem late_group_spectator (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {g : ℕ} {π : SignedPhasePartition n} {I : Finset (Fin n)}
      {a : Finset (Fin n) × Bool} {i : Fin n} {η : ℝ},
      FieldBlocks g π → a ∈ π → i ∈ a.1 → i ∉ I → 0 < η → ∀ k : Shell n,
      (volume : Measure Space3) {v | let z := Function.update k i v
        ‖z‖ ≤ 1 ∧ η^3/2 ≤ ‖lateGroupDrift I a.1 z‖ ∧ |lateGroupRate I π z| ≤ η^4/4}
        ≤ ENNReal.ofReal (C*η) := by
  obtain ⟨C,hC,strip⟩ := late_direction_strip_shifted
  let R := (n:ℝ)+1
  have hR : 0 < R := by unfold R; positivity
  refine ⟨C*R^3,by positivity,?_⟩
  intro g π I a i η hp ha hi hs hη k
  let d := lateGroupDrift I a.1 k
  by_cases hd : η^3/2 ≤ ‖d‖
  · have hd₀ : 0 < ‖d‖ := lt_of_lt_of_le (by positivity) hd
    have hu : ‖unitDirection d‖ = 1 := by
      rw [unitDirection,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hd₀.ne']
    obtain ⟨q,r,h⟩ := group_rate_update hp ha hi hs k
    refine (measure_mono ?_).trans (strip _ hu q (-r / ‖d‖) R hR η hη.le)
    rintro v ⟨hz,_,he⟩
    obtain ⟨hv,hv'⟩ := h v
    constructor
    · rw [← hv]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
        (1:ℝ) fun j _ => (norm_le_pi_norm (Function.update k i v) j).trans hz).trans ?_)
      rw [nsmul_eq_mul,mul_one]
      exact (Nat.cast_le.mpr (a.1.card_le_univ.trans_eq (Fintype.card_fin n))).trans
        (le_add_of_nonneg_right zero_le_one)
    · rw [hv'] at he
      change |⟪unitDirection (v+q), ‖d‖⁻¹ • d⟫_ℝ - -r / ‖d‖| ≤ η
      rw [real_inner_smul_right,inv_mul_eq_div,← sub_div,sub_neg_eq_add,
        abs_div,abs_of_pos hd₀,div_le_iff₀ hd₀]
      exact he.trans ((show η^4/4 ≤ η*(η^3/2) by nlinarith [pow_pos hη 4]).trans
        (mul_le_mul_of_nonneg_left hd hη.le))
  · refine (measure_mono (t:=∅) ?_).trans (by rw [measure_empty]; exact bot_le)
    rintro v ⟨_,hv,_⟩
    rw [drift_update hs] at hv
    exact (hd hv).elim

end QG.Scalar.Scattering
