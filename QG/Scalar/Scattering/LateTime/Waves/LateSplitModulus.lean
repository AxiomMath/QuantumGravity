import QG.Scalar.Scattering.LateTime.Waves.LateSplitPair

/-! A fixed-sector split pairing from a dilation modulus on its two inputs. -/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel

private theorem lateSplitModulus_pow_sub_one {r : ℝ} (hr : 1 ≤ r) (hr₂ : r ≤ 2)
    (d : ℕ) : r ^ d - 1 ≤ (2 ^ d - 1) * (r - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
      have hd : 0 ≤ (2 : ℝ) ^ d - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
      calc
        _ = r * (r ^ d - 1) + (r - 1) := by rw [pow_succ]; ring
        _ ≤ 2 * ((2 ^ d - 1) * (r - 1)) + (r - 1) := by
          exact add_le_add_left (mul_le_mul hr₂ ih (sub_nonneg.mpr (one_le_pow₀ hr))
            (by positivity)) _
        _ = _ := by rw [pow_succ]; ring

/-- A common input dilation modulus of size `D * η` and one late split arm
bound the Cartesian sector pairing by `C * D² * η`. -/
theorem late_split_modulus (n : ℕ) : ∃ C ≥ (0 : ℝ),
    ∀ (c : Constants) (p q : SignedPhasePartition n),
      IsSignedPhasePartition p → IsSignedPhasePartition q →
      ∀ (t s T η D : ℝ), t ≤ 0 → 0 ≤ s → 0 < T → η ∈ Ioc 0 1 → 1 ≤ T * η ^ 6 →
        0 ≤ D → ((IsSplitPartition p ∧ T ≤ -t) ∨ (IsSplitPartition q ∧ T ≤ s)) →
        ∀ (u v : Sector n),
          (∀ w ∈ ({u, v} : Set (Sector n)), ∀ i,
            Measurable (fun k => w k i) ∧ (∀ k, ‖w k i‖ ≤ D) ∧
            (∀ k, 1 < ‖k‖ → w k i = 0) ∧
            (∀ r ∈ Icc 1 (1 + 1 / (T * η ^ 5)), ∀ k, ‖k‖ ≤ 1 →
              ‖w (r • k) i - w k i‖ ≤ D * η)) →
          ‖sectorInner (fun k i => cis (s * splitGap c q k) * v k i)
              (fun k i => cis (t * splitGap c p k) * u k i)‖ ≤ C * D ^ 2 * η := by
  obtain ⟨A, hA, hpair⟩ := late_split_pair n
  let B := Metric.closedBall (0 : Shell n) 1
  let ν := (volume : Measure (Shell n)).restrict B
  let V := (volume : Measure (Shell n)).real B
  let d := Module.finrank ℝ (Shell n)
  let J : ℝ := 2 ^ d + 1
  let N : ℝ := Fintype.card (Spins n)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hvol : ν.real univ = V := by simp [ν, V, Measure.real]
  let _ : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  refine ⟨N * V * J + 2 * A, by positivity, ?_⟩
  intro c p q hp hq t s T η D ht hs hT hη hScale hD hsplit u v hw
  let h := 1 / (T * η ^ 5)
  have hden : 0 < T * η ^ 5 := mul_pos hT (pow_pos hη.1 _)
  have hh : 0 < h := one_div_pos.mpr hden
  have hhη : h ≤ η := by
    apply (div_le_iff₀ hden).mpr
    calc
      1 ≤ T * η ^ 6 := hScale
      _ = η * (T * η ^ 5) := by ring
  have hprice : 1 / (h * T * η ^ 4) = η := by
    dsimp only [h]
    field_simp [hT.ne', hη.1.ne']
  have hu (i : Spins n) := hw u (by simp) i
  have hv (i : Spins n) := hw v (by simp) i
  let f (i : Spins n) (k : Shell n) := conj (v k i) * u k i
  have hfMeas (i : Spins n) : Measurable (f i) :=
    (Complex.continuous_conj.measurable.comp (hv i).1).mul (hu i).1
  have hfBound (i : Spins n) (k : Shell n) : ‖f i k‖ ≤ D ^ 2 := by
    dsimp only [f]
    rw [norm_mul, Complex.norm_conj, _root_.sq]
    exact mul_le_mul ((hv i).2.1 k) ((hu i).2.1 k) (norm_nonneg _) hD
  have hfZero (i : Spins n) (k : Shell n) (hk : 1 < ‖k‖) : f i k = 0 := by
    simp [f, (hu i).2.2.1 k hk]
  have hfInt (i : Spins n) : Integrable (f i) := by
    have hi : Integrable (f i) ν :=
      Integrable.of_bound (hfMeas i).aestronglyMeasurable (D ^ 2) (.of_forall (hfBound i))
    refine ((integrable_indicator_iff hB).mpr hi).congr (.of_forall fun k => ?_)
    by_cases hk : k ∈ B
    · exact indicator_of_mem hk _
    · rw [indicator_of_notMem hk, hfZero i k]
      exact lt_of_not_ge (fun hnorm => hk (by simpa [B, Metric.mem_closedBall] using hnorm))
  let M := V * (J * D ^ 2 * η)
  have hdilation (i : Spins n) (r : ℝ) (hr : r ∈ Icc 1 (1 + h)) :
      (∫ k, ‖(r ^ d : ℝ) • f i (r • k) - f i k‖) ≤ M := by
    have hr₀ : 0 ≤ r := zero_le_one.trans hr.1
    have hr₂ : r ≤ 2 := by linarith only [hr.2, hhη, hη.2]
    have hJac₀ : 0 ≤ r ^ d - 1 := sub_nonneg.mpr (one_le_pow₀ hr.1)
    have hJac : r ^ d - 1 ≤ ((2 : ℝ) ^ d - 1) * η := by
      refine (lateSplitModulus_pow_sub_one hr.1 hr₂ d).trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith only [hr.2, hhη])
        (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
    let g (k : Shell n) := ‖(r ^ d : ℝ) • f i (r • k) - f i k‖
    have hzero : ∀ᵐ k ∂volume, k ∉ B → g k = 0 := by
      refine .of_forall fun k hk => ?_
      have hk₁ : 1 < ‖k‖ :=
        lt_of_not_ge (fun hnorm => hk (by simpa [B, Metric.mem_closedBall] using hnorm))
      have hrk : 1 < ‖r • k‖ := by
        rw [norm_smul, Real.norm_of_nonneg hr₀]
        exact hk₁.trans_le (le_mul_of_one_le_left (norm_nonneg _) hr.1)
      simp only [g, hfZero i k hk₁, hfZero i (r • k) hrk, smul_zero, sub_zero, norm_zero]
    have hbound : ∀ k ∈ B, ‖g k‖ ≤ J * D ^ 2 * η := by
      intro k hk
      have hk₁ : ‖k‖ ≤ 1 := by simpa [B, Metric.mem_closedBall] using hk
      have hdiff : ‖f i (r • k) - f i k‖ ≤ 2 * D ^ 2 * η := by
        have he : f i (r • k) - f i k =
            conj (v (r • k) i - v k i) * u (r • k) i +
              conj (v k i) * (u (r • k) i - u k i) := by
          simp only [f, map_sub]
          ring
        rw [he]
        calc
          _ ≤ ‖conj (v (r • k) i - v k i) * u (r • k) i‖ +
              ‖conj (v k i) * (u (r • k) i - u k i)‖ := norm_add_le _ _
          _ ≤ D * η * D + D * (D * η) := by
            simp only [norm_mul, Complex.norm_conj]
            exact add_le_add
              (mul_le_mul ((hv i).2.2.2 r hr k hk₁) ((hu i).2.1 _) (norm_nonneg _)
                (mul_nonneg hD hη.1.le))
              (mul_le_mul ((hv i).2.1 _) ((hu i).2.2.2 r hr k hk₁) (norm_nonneg _) hD)
          _ = _ := by ring
      have he : (r ^ d : ℝ) • f i (r • k) - f i k =
          (r ^ d - 1 : ℝ) • f i (r • k) + (f i (r • k) - f i k) := by
        rw [sub_smul, one_smul]
        abel
      dsimp only [g]
      rw [Real.norm_of_nonneg (norm_nonneg _), he]
      calc
        _ ≤ ‖(r ^ d - 1 : ℝ) • f i (r • k)‖ + ‖f i (r • k) - f i k‖ := norm_add_le _ _
        _ ≤ ((2 : ℝ) ^ d - 1) * η * D ^ 2 + 2 * D ^ 2 * η := by
          rw [norm_smul, Real.norm_of_nonneg hJac₀]
          exact add_le_add (mul_le_mul hJac (hfBound i _) (norm_nonneg _) (hJac₀.trans hJac)) hdiff
        _ = J * D ^ 2 * η := by dsimp only [J]; ring
    have hg := norm_integral_le_of_norm_le_const (μ := ν) (f := g)
      ((ae_restrict_mem (μ := (volume : Measure (Shell n))) hB).mono hbound)
    rw [hvol, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hg
    change (∫ k, g k) ≤ M
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hzero]
    exact hg.trans_eq (mul_comm _ _)
  calc
    _ ≤ N * M + A * D ^ 2 * (η + 1 / (h * T * η ^ 4)) :=
      hpair c p q hp hq t s T h η (D ^ 2) M ht hs hT hh hη (sq_nonneg D) hsplit u v hfInt
        (fun i => .of_forall (hfBound i)) (fun i => .of_forall (hfZero i)) hdilation
    _ = _ := by rw [hprice]; dsimp only [M]; ring

end QG.Scalar.Scattering
