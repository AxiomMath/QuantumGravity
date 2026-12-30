import QG.Scalar.Scattering.LateTime.Groups.LateGroupRate

/-! Quantitative lower bounds for grouped phase derivatives. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

private theorem lateGroup_norm_smul_unit (v : Space3) : ‖v‖ • unitDirection v = v := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [unitDirection, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]

private theorem lateGroup_norm_unit {v : Space3} (hv : 0 < ‖v‖) :
    ‖unitDirection v‖ = 1 := by
  rw [unitDirection, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le),
    inv_mul_cancel₀ hv.ne']

private theorem lateGroup_norm_le_energy {n : ℕ} (B : Finset (Fin n)) (k : Shell n) :
    ‖lateGroupVector B k‖ ≤ lateGroupEnergy B k :=
  norm_sum_le B k

theorem late_group_drift {n : ℕ} {η : ℝ} {k : Shell n} (hη : 0 < η)
    (hk : LateGroupRegular η k) (I B : Finset (Fin n))
    (h₁ : (B ∩ I).Nonempty) (h₂ : (I \ B).Nonempty) :
    η^3 / 2 ≤ ‖lateGroupDrift I B k‖ := by
  let A := B ∩ I
  let C := I \ B
  let p := lateGroupVector A k
  let q := lateGroupVector C k
  let a := unitDirection p
  let b := unitDirection q
  let u := lateGroupEnergy C k * ‖p‖
  let v := lateGroupEnergy A k * ‖q‖
  have hp : η ≤ ‖p‖ := hk.1 A h₁
  have hq : η ≤ ‖q‖ := hk.1 C h₂
  have ha : ‖a‖ = 1 := lateGroup_norm_unit (hη.trans_le hp)
  have hb : ‖b‖ = 1 := lateGroup_norm_unit (hη.trans_le hq)
  have hu : η^2 ≤ u := by
    simpa only [pow_two] using
      mul_le_mul (hq.trans (lateGroup_norm_le_energy C k)) hp hη.le
        ((hη.trans_le hq).le.trans (lateGroup_norm_le_energy C k))
  have hv : η^2 ≤ v := by
    simpa only [pow_two] using
      mul_le_mul (hp.trans (lateGroup_norm_le_energy A k)) hq hη.le
        ((hη.trans_le hp).le.trans (lateGroup_norm_le_energy A k))
  have hu₀ := (sq_nonneg η).trans hu
  have hv₀ := (sq_nonneg η).trans hv
  have hDisj : Disjoint A C := by
    refine Finset.disjoint_left.mpr fun i hiA hiC => ?_
    exact (Finset.mem_sdiff.mp hiC).2 (Finset.mem_inter.mp hiA).1
  have hDir : η ≤ ‖a-b‖ := hk.2 A C h₁ h₂ hDisj
  have hEnergy : lateGroupEnergy I k = lateGroupEnergy A k + lateGroupEnergy C k := by
    dsimp only [A, C, lateGroupEnergy]
    rw [Finset.inter_comm B I, Finset.sum_inter_add_sum_sdiff]
  have hVector : lateGroupVector I k = p + q := by
    dsimp only [p, q, A, C, lateGroupVector]
    rw [Finset.inter_comm B I, Finset.sum_inter_add_sum_sdiff]
  have hDrift : lateGroupDrift I B k = u • a - v • b := by
    change lateGroupEnergy I k • p - lateGroupEnergy A k • lateGroupVector I k = _
    rw [hEnergy, hVector, add_smul, smul_add]
    have hcancel : (lateGroupEnergy A k • p + lateGroupEnergy C k • p) -
        (lateGroupEnergy A k • p + lateGroupEnergy A k • q) =
        lateGroupEnergy C k • p - lateGroupEnergy A k • q := by abel
    rw [hcancel]
    dsimp only [u, v, a, b]
    rw [← smul_smul, ← smul_smul, lateGroup_norm_smul_unit, lateGroup_norm_smul_unit]
  have hSquare : ‖u • a - v • b‖^2 = (u-v)^2 + (u*v)*‖a-b‖^2 := by
    rw [norm_sub_sq_real (u • a), norm_sub_sq_real a b, norm_smul, norm_smul,
      Real.norm_of_nonneg hu₀, Real.norm_of_nonneg hv₀, ha, hb,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have hprod : η^2 * η^2 ≤ u*v := mul_le_mul hu hv (sq_nonneg _) hu₀
  have hsqDir : η^2 ≤ ‖a-b‖^2 := (sq_le_sq₀ hη.le (norm_nonneg _)).2 hDir
  have hnorm : (η^3)^2 ≤ ‖u • a - v • b‖^2 := calc
    (η^3)^2 = (η^2*η^2)*η^2 := by ring
    _ ≤ (u*v)*‖a-b‖^2 := mul_le_mul hprod hsqDir (sq_nonneg _) (mul_nonneg hu₀ hv₀)
    _ ≤ _ := by rw [hSquare]; linarith only [sq_nonneg (u-v)]
  have hstrong := (sq_le_sq₀ (pow_nonneg hη.le 3) (norm_nonneg _)).1 hnorm
  rw [hDrift]
  exact (by linarith only [pow_nonneg hη.le 3] : η^3/2 ≤ η^3).trans hstrong

theorem late_group_rate_positive {n g : ℕ} {η : ℝ} {k : Shell n}
    {π : SignedPhasePartition n} (hη : 0 < η) (hk : LateGroupRegular η k)
    (hp : FieldBlocks g π) (I : Finset (Fin n)) (hi : I.Nonempty)
    (hsep : ∀ a ∈ π, ¬ I ⊆ a.1)
    (hwhole : ∀ a ∈ π, (a.1 ∩ I).Nonempty → a.1 ⊆ I) :
    η^4/2 ≤ lateGroupRate I π k := by
  classical
  let Q := π.filter fun a => (a.1 ∩ I).Nonempty
  let P (a : Finset (Fin n) × Bool) := lateGroupVector a.1 k
  let E (a : Finset (Fin n) × Bool) := lateGroupEnergy a.1 k
  let U (a : Finset (Fin n) × Bool) := unitDirection (P a)
  let G (a b : Finset (Fin n) × Bool) := E a * ‖P b‖ * (1 - ⟪U a,U b⟫_ℝ)
  have hmem {a} (ha : a ∈ Q) : a ∈ π ∧ (a.1 ∩ I).Nonempty := Finset.mem_filter.mp ha
  have hcover : Q.biUnion Prod.fst = I := by
    ext i
    constructor
    · intro hiQ
      obtain ⟨a, ha, hai⟩ := Finset.mem_biUnion.mp hiQ
      exact hwhole a (hmem ha).1 (hmem ha).2 hai
    · intro hiI
      obtain ⟨a, ha, _⟩ := hp.1.2.1 i
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr
        ⟨ha.1, ⟨i, Finset.mem_inter.mpr ⟨ha.2, hiI⟩⟩⟩, ha.2⟩
  have hDisj : Set.PairwiseDisjoint (↑Q : Set (Finset (Fin n) × Bool)) Prod.fst := by
    intro a ha b hb hab
    refine Finset.disjoint_left.mpr fun i hai hbi => ?_
    obtain ⟨d, _, hd⟩ := hp.1.2.1 i
    exact hab ((hd a ⟨(hmem ha).1, hai⟩).trans (hd b ⟨(hmem hb).1, hbi⟩).symm)
  have hEnergy : lateGroupEnergy I k = ∑ a ∈ Q, E a := by
    change (∑ i ∈ I, ‖k i‖) = ∑ a ∈ Q, ∑ i ∈ a.1, ‖k i‖
    rw [← hcover, Finset.sum_biUnion hDisj]
  have hVector : lateGroupVector I k = ∑ a ∈ Q, P a := by
    change (∑ i ∈ I, k i) = ∑ a ∈ Q, ∑ i ∈ a.1, k i
    rw [← hcover, Finset.sum_biUnion hDisj]
  have hBlock {a} (ha : a ∈ Q) : a.1.Nonempty := hp.1.1 a (hmem ha).1
  have hP {a} (ha : a ∈ Q) : η ≤ ‖P a‖ := hk.1 a.1 (hBlock ha)
  have hU {a} (ha : a ∈ Q) : ‖U a‖ = 1 := lateGroup_norm_unit (hη.trans_le (hP ha))
  have hInner (a b) : ⟪U a,P b⟫_ℝ = ‖P b‖ * ⟪U a,U b⟫_ℝ := calc
    _ = ⟪U a, ‖P b‖ • U b⟫_ℝ :=
      congrArg (fun w : Space3 => ⟪U a,w⟫_ℝ) (lateGroup_norm_smul_unit (P b)).symm
    _ = _ := real_inner_smul_right _ _ _
  have hRestrict : lateGroupRate I π k = ∑ a ∈ Q, ⟪U a,lateGroupDrift I a.1 k⟫_ℝ := by
    unfold lateGroupRate
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a ha hnot
    have hEmpty : a.1 ∩ I = ∅ := Finset.not_nonempty_iff_eq_empty.mp
      (fun h => hnot (Finset.mem_filter.mpr ⟨ha,h⟩))
    simp [lateGroupDrift, hEmpty, lateGroupEnergy, lateGroupVector]
  have hExpand (a) (ha : a ∈ Q) :
      ⟪U a,lateGroupDrift I a.1 k⟫_ℝ =
      ∑ b ∈ Q, (E b * ‖P a‖ - E a * ‖P b‖ * ⟪U a,U b⟫_ℝ) := by
    have hFull : a.1 ∩ I = a.1 := Finset.inter_eq_left.mpr (hwhole a (hmem ha).1 (hmem ha).2)
    have hSelf : ⟪U a,P a⟫_ℝ = ‖P a‖ := by
      rw [hInner, real_inner_self_eq_norm_sq, hU ha]
      ring
    have hSum : ⟪U a, lateGroupVector I k⟫_ℝ =
        ∑ b ∈ Q, ‖P b‖ * ⟪U a,U b⟫_ℝ := by
      rw [hVector, inner_sum]
      exact Finset.sum_congr rfl fun b _ => hInner a b
    unfold lateGroupDrift
    rw [hFull, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    change lateGroupEnergy I k * ⟪U a,P a⟫_ℝ - E a * ⟪U a,lateGroupVector I k⟫_ℝ = _
    rw [hSelf, hSum, hEnergy, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hSwap : (∑ a ∈ Q, ∑ b ∈ Q, E b * ‖P a‖) =
      ∑ a ∈ Q, ∑ b ∈ Q, E a * ‖P b‖ := Finset.sum_comm
  have hRate : lateGroupRate I π k = ∑ a ∈ Q, ∑ b ∈ Q, G a b := calc
    _ = ∑ a ∈ Q, ⟪U a,lateGroupDrift I a.1 k⟫_ℝ := hRestrict
    _ = ∑ a ∈ Q, ∑ b ∈ Q, (E b * ‖P a‖ - E a * ‖P b‖ * ⟪U a,U b⟫_ℝ) :=
      Finset.sum_congr rfl hExpand
    _ = (∑ a ∈ Q, ∑ b ∈ Q, E b * ‖P a‖) -
        (∑ a ∈ Q, ∑ b ∈ Q, E a * ‖P b‖ * ⟪U a,U b⟫_ℝ) := by
      simp only [Finset.sum_sub_distrib]
    _ = _ := by
      rw [hSwap, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by dsimp only [G]; ring
  have hGnonneg (a) (ha : a ∈ Q) (b) (hb : b ∈ Q) : 0 ≤ G a b := by
    have hAngle := real_inner_le_norm (U a) (U b)
    rw [hU ha, hU hb, one_mul] at hAngle
    exact mul_nonneg (mul_nonneg ((norm_nonneg _).trans (lateGroup_norm_le_energy a.1 k))
      (norm_nonneg _)) (sub_nonneg.mpr hAngle)
  obtain ⟨i, hiI⟩ := hi
  obtain ⟨a, ha, _⟩ := hp.1.2.1 i
  obtain ⟨j, hjI, hja⟩ := Finset.not_subset.mp (hsep a ha.1)
  obtain ⟨b, hb, _⟩ := hp.1.2.1 j
  have haQ : a ∈ Q := Finset.mem_filter.mpr ⟨ha.1, ⟨i, Finset.mem_inter.mpr ⟨ha.2,hiI⟩⟩⟩
  have hbQ : b ∈ Q := Finset.mem_filter.mpr ⟨hb.1, ⟨j, Finset.mem_inter.mpr ⟨hb.2,hjI⟩⟩⟩
  have hab : a ≠ b := fun h => hja (h.symm ▸ hb.2)
  have hGap : η^2/2 ≤ 1 - ⟪U a,U b⟫_ℝ := by
    have hd : η ≤ ‖U a - U b‖ := hk.2 a.1 b.1 (hBlock haQ) (hBlock hbQ) (hDisj haQ hbQ hab)
    have hd2 := (sq_le_sq₀ hη.le (norm_nonneg _)).2 hd
    rw [norm_sub_sq_real, hU haQ, hU hbQ] at hd2
    linarith only [hd2]
  have hEa : η ≤ E a := (hP haQ).trans (lateGroup_norm_le_energy a.1 k)
  have hWeight : η^2 ≤ E a * ‖P b‖ := by
    simpa only [pow_two] using mul_le_mul hEa (hP hbQ) hη.le (hη.le.trans hEa)
  calc
    η^4/2 = η^2 * (η^2/2) := by ring
    _ ≤ G a b := mul_le_mul hWeight hGap (by positivity) ((sq_nonneg η).trans hWeight)
    _ ≤ ∑ d ∈ Q, G a d := Finset.single_le_sum (hGnonneg a haQ) hbQ
    _ ≤ ∑ c ∈ Q, ∑ d ∈ Q, G c d :=
      Finset.single_le_sum (fun c hc => Finset.sum_nonneg (hGnonneg c hc)) haQ
    _ = lateGroupRate I π k := hRate.symm

end QG.Scalar.Scattering
