import QG.Scalar.Integration.Placement.RegisteredCutGrowth

/-! Spectral propagation for sums, compositions and full decompositions
of a bounded operator. No counting constant enters the sublevel test. -/

noncomputable section
open MeasureTheory Set ContinuousLinearMap

namespace QG.Scalar.Integration.CutGrowth

open ScalarModel Recognition

set_option autoImplicit false

variable {H : Hilbert} {A : Spectrum H} {T S : Op H} {α β : ℝ}

theorem widen {I J : Set ℝ} (hi : MeasurableSet I) (hj : MeasurableSet J)
    (h : I ⊆ J) {v : H.E} (hv : A.P I v = v) : A.P J v = v := by
  have hmul : A.P J * A.P I = A.P I := by rw [← A.inter _ _ hj hi, inter_eq_right.mpr h]
  simpa only [mul_apply_eq_comp, hv] using DFunLike.congr_fun hmul v

theorem one (A : Spectrum H) : CutGrowth A 1 1 := by
  refine ⟨1, le_rfl, ?_⟩
  intro b _ v hv
  simpa only [Real.rpow_one, one_mul, one_apply_eq_self] using hv

theorem mono (h : CutGrowth A T α) (hab : α ≤ β) : CutGrowth A T β := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, ?_⟩
  intro b hb v hv
  exact widen measurableSet_Iic measurableSet_Iic (Iic_subset_Iic.mpr
    (sub_le_sub (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hb hab) (zero_le_one.trans hC)) le_rfl)) (h b hb v hv)

theorem add (hT : CutGrowth A T α) (hS : CutGrowth A S α) : CutGrowth A (T + S) α := by
  obtain ⟨C, hC, hT⟩ := hT
  obtain ⟨D, _, hS⟩ := hS
  refine ⟨max C D, hC.trans (le_max_left _ _), ?_⟩
  intro b hb v hv
  rw [add_apply, map_add]
  have hb₀ := Real.rpow_nonneg (zero_le_one.trans hb) α
  exact congrArg₂ (· + ·)
    (widen measurableSet_Iic measurableSet_Iic (Iic_subset_Iic.mpr
      (sub_le_sub (mul_le_mul_of_nonneg_right (le_max_left C D) hb₀) le_rfl))
        (hT b hb v hv))
    (widen measurableSet_Iic measurableSet_Iic (Iic_subset_Iic.mpr
      (sub_le_sub (mul_le_mul_of_nonneg_right (le_max_right C D) hb₀) le_rfl))
        (hS b hb v hv))

theorem mul (hT : CutGrowth A T α) (hS : CutGrowth A S β) (ha : 0 ≤ α) (hb : 0 ≤ β) :
    CutGrowth A (T * S) (β * α) := by
  obtain ⟨C, hC, hT⟩ := hT
  obtain ⟨D, hD, hS⟩ := hS
  refine ⟨C * D ^ α, one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hD ha), ?_⟩
  intro b hb₁ v hv
  have h := hT _ (one_le_mul_of_one_le_of_one_le hD (Real.one_le_rpow hb₁ hb))
    (S v) (hS b hb₁ v hv)
  rw [Real.mul_rpow (zero_le_one.trans hD)
    (Real.rpow_nonneg (zero_le_one.trans hb₁) _), ← Real.rpow_mul (zero_le_one.trans hb₁),
    ← mul_assoc] at h
  exact h

theorem after (hT : CutGrowth A T 1) (hS : CutGrowth A S β) (hb : 0 ≤ β) :
    CutGrowth A (T * S) β := by
  simpa only [mul_one] using hT.mul hS zero_le_one hb

theorem before (hT : CutGrowth A T α) (hS : CutGrowth A S 1) (ha : 0 ≤ α) :
    CutGrowth A (T * S) α := by
  simpa only [one_mul] using hT.mul hS ha zero_le_one

/-- A block supported between these two ordinary bands cannot send
any low-energy vector above the prescribed threshold. -/
theorem sublevel_block {C b l u l' u' : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ α)
    (hl : 0 ≤ l) (h : 1 + u' ≤ C * (1 + l) ^ α)
    (hin : T * A.P (Icc l u) = T) (hout : A.P (Icc l' u') * T = T)
    (v : H.E) (hv : A.P (Iic (b - 1)) v = v) :
    A.P (Iic (C * b ^ α - 1)) (T v) = T v := by
  rcases le_or_gt (1 + l) b with hb | hb
  · have hu := h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hb ha) hC)
    refine widen measurableSet_Icc measurableSet_Iic ?_ (DFunLike.congr_fun hout v)
    intro t ht
    exact ht.2.trans (by linarith)
  · have he : Icc l u ∩ Iic (b - 1) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro e he
      exact hb.not_ge (by linarith only [he.1.1, (show e ≤ b - 1 from he.2)])
    have hz : A.P (Icc l u) v = 0 := by
      calc
        _ = (A.P (Icc l u) * A.P (Iic (b - 1))) v := by rw [mul_apply_eq_comp, hv]
        _ = A.P ∅ v := by rw [← A.inter _ _ measurableSet_Icc measurableSet_Iic, he]
        _ = 0 := (lawZero A MeasurableSet.empty v).mp measure_empty
    have hit := DFunLike.congr_fun hin v
    rw [mul_apply_eq_comp, hz, map_zero] at hit
    rw [← hit, map_zero]

/-- The strong sum may have arbitrarily many terms in each dyad.
Only its boundedness and the support of each summand are needed. -/
theorem of_sum {ι : Type*} (U : ι → Op H) (hU : ∀ v, HasSum (fun i => U i v) (T v))
    {C : ℝ} (hC : 1 ≤ C)
    (h : ∀ i, ∀ b ≥ (1 : ℝ), ∀ v, A.P (Iic (b - 1)) v = v →
      A.P (Iic (C * b ^ α - 1)) (U i v) = U i v) :
    CutGrowth A T α := by
  refine ⟨C, hC, ?_⟩
  intro b hb v hv
  exact ((hU v).mapL (A.P (Iic (C * b ^ α - 1)))).unique
    ((hU v).congr_fun (fun i => h i b hb v hv))

end QG.Scalar.Integration.CutGrowth
