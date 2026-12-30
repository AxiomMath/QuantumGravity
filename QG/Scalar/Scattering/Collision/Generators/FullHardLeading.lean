import QG.Scalar.Scattering.Collision.Angular.PairHardPacket
import QG.Scalar.Scattering.Probability

/-! The full quartic hard coefficient including the actual mixed adjustment. -/

noncomputable section

open Filter Set
open scoped Classical Topology

namespace QG.Scalar.Scattering
open ScalarModel

private theorem adjust_linear_near_zero (A : CollisionData) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), |A.adjust t| ≤ C * t := by
  obtain ⟨b, B, hb⟩ := A.adjustment.2.2.2.2.2
  let q := max b 0
  have hlim := (power_mul_log_limit q).eventually (gt_mem_nhds one_pos)
  refine ⟨|B| * (2 : ℝ)^q, by positivity, ?_⟩
  filter_upwards [hb, hlim, Ioc_mem_nhdsGT (Real.exp_pos (-1))] with t ht htlim htr
  have hl : 1 ≤ |Real.log t| := by
    have h := Real.log_le_log htr.1 htr.2
    rw [Real.log_exp] at h
    linarith [neg_le_abs (Real.log t)]
  have hlog : (1 + |Real.log t|)^b ≤ (2 : ℝ)^q * |Real.log t|^q := by
    calc
      _ ≤ (1 + |Real.log t|)^q :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
      _ ≤ (2 * |Real.log t|)^q :=
        Real.rpow_le_rpow (by positivity) (by linarith) (le_max_right _ _)
      _ = _ := Real.mul_rpow (by norm_num) (abs_nonneg _)
  refine ht.trans ?_
  calc
    _ ≤ |B| * t^3 * (1 + |Real.log t|)^b := by
      have ht3 : 0 ≤ t^3 := pow_nonneg htr.1.le 3
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self B) ht3)
        (Real.rpow_nonneg (by positivity) _)
    _ ≤ |B| * t^3 * ((2 : ℝ)^q * |Real.log t|^q) :=
      mul_le_mul_of_nonneg_left hlog (by positivity [htr.1])
    _ = (|B| * (2 : ℝ)^q * t) * (t^2 * |Real.log t|^q) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity [htr.1]) htlim.le

private theorem exists_bump_bound (A : CollisionData) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b, |A.bump b| ≤ C := by
  let S := Icc (1/3 : ℝ) (2/3)
  have hc : ContinuousOn (fun b => |A.bump b|) S :=
    ((A.adjustment.1 0).1.continuous.abs).continuousOn
  obtain ⟨C, hC⟩ := (show IsCompact S from isCompact_Icc).bddAbove_image hc
  refine ⟨max C 0, le_max_right _ _, fun b => ?_⟩
  by_cases h : b ∈ S
  · exact (hC (mem_image_of_mem _ h)).trans (le_max_left _ _)
  · have hz : A.bump b = 0 := by
      by_contra hn
      exact h (Ioo_subset_Icc_self (A.adjustment.2.1 (subset_closure hn)))
    rw [hz, abs_zero]
    exact le_max_right _ _

private theorem pairKernel_adjust_sub (A : CollisionData) (c : Constants)
    (p q : Shell 2) (i j : Spins 2) :
    pairKernel A c true p q i j - pairKernel A c false p q i j =
      if ¬(allScalar i ∧ allScalar j) ∧ mixedPair i ∧ mixedPair j then
        (treeEntry c p q i j / 2) *
          (((A.adjust (c.G * invariantMass (total p)^2 / c.hbar) * A.bump (pairCos p q i j) : ℝ)) : ℂ)
      else 0 := by
  by_cases hs : allScalar i ∧ allScalar j
  · simp [pairKernel, hs]
  by_cases hm : mixedPair i ∧ mixedPair j
  · simp only [pairKernel, hs, ite_false, true_and, hm, ite_true, Bool.false_eq_true,
      false_and, add_zero, not_false_eq_true]
    push_cast
    ring
  · simp [pairKernel, hs, hm]

/-- On arbitrary compact conserving hard supports the adjusted quartic
has the same logarithmic error bound as the reference quartic. -/
theorem full_pairKernel_hard (A : CollisionData) (c : Constants)
    (hcharge : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ y in 𝓝[>] (0 : ℝ),
      |A.u y / y - 1| ≤ B * y * (1 + |Real.log y|))
    {P Q : Set (Shell 2)} (h : Hard P Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ p ∈ P, ∀ q ∈ Q,
      (∑ l, signedLegs p q l) = 0 → ∀ i j,
      ‖pairKernel A c true (a • p) (a • q) i j - treeEntry c (a • p) (a • q) i j / 2‖ ≤
        C * a^4 * (1 + |Real.log a|)^ (2 : ℕ) := by
  obtain ⟨C, hC, hbase⟩ := pairKernel_hard A c hcharge h
  obtain ⟨T, hT, htree⟩ := pairHard_tree_bound c h
  obtain ⟨B, hB, hbump⟩ := exists_bump_bound A
  obtain ⟨L, H, δ, hL, hH, _, _, hscale⟩ := scalar_hard_controls c h
  obtain ⟨J, hJ, hj⟩ := adjust_linear_near_zero A
  obtain ⟨e, he, he'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hj
  refine ⟨C + T*J*H*B, by positivity, ?_⟩
  filter_upwards [hbase,Ioc_mem_nhdsGT (lt_min one_pos (div_pos he hH))]
    with a ha har p hp q hq hz i j
  let ξ := c.G * invariantMass (total p)^2 / c.hbar
  obtain ⟨_, hξ, _, _⟩ := hscale p hp q hq hz
  have hξ₀ : 0 < ξ := hL.trans_le hξ.1
  have hξ' : c.G * invariantMass (total (a • p))^2 / c.hbar = a^2*ξ := by
    rw [total_smul a har.1.le, invariantMass_smul a har.1.le]
    dsimp only [ξ]
    ring
  have hsmall : a^2 * ξ ∈ Ioc (0 : ℝ) e := by
    refine ⟨mul_pos (sq_pos_of_pos har.1) hξ₀, ?_⟩
    have h₁ := har.2.trans (min_le_left _ _)
    have h₂ := (le_div_iff₀ hH).mp (har.2.trans (min_le_right _ _))
    have h₃ : a^2 * ξ ≤ a * H := by
      rw [pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hξ₀.le h₁).trans hξ.2) har.1.le
    exact h₃.trans h₂
  have hZ : ‖treeEntry c (a • p) (a • q) i j / 2‖ ≤ a^2 * T := by
    rw [treeEntry_dilate c a har.1, norm_div, norm_smul, Real.norm_of_nonneg (sq_nonneg a),
      mul_div_assoc, ← norm_div]
    exact mul_le_mul_of_nonneg_left (htree p hp q hq hz i j) (sq_nonneg a)
  have hadj : ‖pairKernel A c true (a • p) (a • q) i j - pairKernel A c false (a • p) (a • q) i j‖ ≤
      T*J*H*B*a^4 := by
    rw [pairKernel_adjust_sub]
    split
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, hξ']
      have hrate : |A.adjust (a^2 * ξ)| ≤ J * (a^2*H) :=
        (he' hsmall).trans (by gcongr; exact hξ.2)
      calc
        _ ≤ a^2*T * (J*(a^2*H)*B) := by gcongr; exact hbump _
        _ = _ := by ring
    · rw [norm_zero]
      positivity
  have hlog : 1 ≤ (1 + |Real.log a|)^2 := by
    nlinarith only [abs_nonneg (Real.log a), sq_nonneg |Real.log a|]
  calc
    _ ≤ ‖pairKernel A c true (a • p) (a • q) i j - pairKernel A c false (a • p) (a • q) i j‖ +
        ‖pairKernel A c false (a • p) (a • q) i j - treeEntry c (a • p) (a • q) i j / 2‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ T*J*H*B*a^4 + C*a^4*(1+|Real.log a|)^2 := add_le_add hadj (ha p hp q hq hz i j)
    _ ≤ _ := by
      rw [add_mul, add_mul, add_comm]
      exact add_le_add_right (le_mul_of_one_le_right (by positivity) hlog) _

end QG.Scalar.Scattering
