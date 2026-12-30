import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingFrequencyCompact

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Measurements.Stations
open scoped ContDiff SchwartzMap

set_option autoImplicit false

theorem flight_frame_divided {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U)
    (D : ℕ → ℝ) (hD : ∀ n, 0 ≤ D n) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧
    ∀ f ∈ U, ∀ {l : ℝ}, 1 ≤ l → ∀ y : Space3,
    ∀ (a : Space3 → ℂ), ContDiff ℝ ∞ a →
    (∀ n x, ‖iteratedFDeriv ℝ n a x‖ ≤ D n) →
    ∃ g ∈ V, ∀ X : Space3, g X =
      (l:ℂ) * (a (y + l⁻¹ • X) - a y) * f X := by
  have hSeminorm (q : ℕ × ℕ) : ∃ B ≥ (0 : ℝ),
      ∀ f ∈ U, schwartzSeminormFamily ℝ Space3 ℂ q f ≤ B := by
    have hc := (schwartz_withSeminorms ℝ Space3 ℂ).continuous_seminorm q
    obtain ⟨B, hB⟩ := hU.bddAbove_image hc.continuousOn
    exact ⟨max 0 B, le_max_left _ _, fun f hf => (hB ⟨f, hf, rfl⟩).trans (le_max_right _ _)⟩
  choose B hB₀ hB using hSeminorm
  let D' (n : ℕ) := D n + D 1
  have hD' (n : ℕ) : 0 ≤ D' n := add_nonneg (hD n) (hD 1)
  let S (q : ℕ × ℕ) := ∑ j ∈ Finset.range (q.2 + 1),
    (q.2.choose j : ℝ) * D' j * (B (q.1,q.2-j) + B (q.1+1,q.2-j))
  obtain ⟨V, hV, hBox⟩ := pilotGrazingEnvelopeCompact S
  refine ⟨V, hV, ?_⟩
  intro f hf l hl y a ha hA
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hInv₀ : 0 ≤ l⁻¹ := inv_nonneg.mpr hl₀.le
  have hInv₁ : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl
  let a₀ (x : Space3) := a (y + x) - a y
  let r (x : Space3) := l • a₀ (l⁻¹ • x)
  have haTrans : ContDiff ℝ ∞ (fun x : Space3 => a (y + x)) :=
    ha.comp (contDiff_const.add contDiff_id)
  have ha₀ : ContDiff ℝ ∞ a₀ := haTrans.sub contDiff_const
  have hPull : ContDiff ℝ ∞ (fun z : Space3 => a₀ (l⁻¹ • z)) :=
    ha₀.comp (contDiff_id.const_smul l⁻¹)
  have hDeriv (n : ℕ) (x : Space3) : ‖iteratedFDeriv ℝ n r x‖ ≤ D' n * (1 + ‖x‖) := by
    cases n with
    | zero =>
        have hFirst (z : Space3) (_hz : z ∈ (Set.univ : Set Space3)) :
            ‖fderiv ℝ a z‖ ≤ D 1 := by
          simpa only [norm_iteratedFDeriv_one] using hA 1 z
        have hMean := (convex_univ : Convex ℝ (Set.univ : Set Space3)).norm_image_sub_le_of_norm_fderiv_le
          (fun z _ => ha.differentiable (by simp) z) hFirst (Set.mem_univ y) (Set.mem_univ (y + l⁻¹ • x))
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hInv₀] at hMean
        rw [norm_iteratedFDeriv_zero]
        change ‖l • (a (y + l⁻¹ • x) - a y)‖ ≤ _
        rw [norm_smul, Real.norm_of_nonneg hl₀.le]
        calc
          _ ≤ l * (D 1 * (l⁻¹ * ‖x‖)) := mul_le_mul_of_nonneg_left hMean hl₀.le
          _ = (l * l⁻¹) * (D 1 * ‖x‖) := by ring
          _ = D 1 * ‖x‖ := by rw [mul_inv_cancel₀ hl₀.ne', one_mul]
          _ ≤ _ := mul_le_mul (le_add_of_nonneg_left (hD 0))
            (le_add_of_nonneg_left zero_le_one) (norm_nonneg _) (hD' 0)
    | succ n =>
        have hSub : iteratedFDeriv ℝ (n + 1) a₀ (l⁻¹ • x) =
            iteratedFDeriv ℝ (n + 1) a (y + l⁻¹ • x) := by
          change iteratedFDeriv ℝ (n + 1) (fun z => a (y + z) - a y) (l⁻¹ • x) = _
          rw [fun_iteratedFDeriv_sub_apply (haTrans.of_le (by simp)).contDiffAt
            contDiffAt_const, iteratedFDeriv_succ_const, Pi.zero_apply, sub_zero,
            iteratedFDeriv_comp_add_left]
        have hScale : l * (l⁻¹)^(n + 1) = (l⁻¹)^n := by
          rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hl₀.ne', one_mul]
        have he : iteratedFDeriv ℝ (n + 1) r x =
            (l⁻¹)^n • iteratedFDeriv ℝ (n + 1) a (y + l⁻¹ • x) := by
          change iteratedFDeriv ℝ (n + 1) (fun z => l • a₀ (l⁻¹ • z)) x = _
          rw [iteratedFDeriv_const_smul_apply' (hPull.of_le (by simp)).contDiffAt,
            iteratedFDeriv_comp_const_smul l⁻¹ (ha₀.of_le (by simp))]
          change l • ((l⁻¹)^(n + 1) • iteratedFDeriv ℝ (n + 1) a₀ (l⁻¹ • x)) = _
          rw [hSub, smul_smul, hScale]
        rw [he, norm_smul, Real.norm_of_nonneg (pow_nonneg hInv₀ _)]
        calc
          _ ≤ (l⁻¹)^n * D (n + 1) := mul_le_mul_of_nonneg_left (hA _ _) (pow_nonneg hInv₀ _)
          _ ≤ D (n + 1) := mul_le_of_le_one_left (hD _) (pow_le_one₀ hInv₀ hInv₁)
          _ ≤ D' (n + 1) := le_add_of_nonneg_right (hD 1)
          _ ≤ _ := le_mul_of_one_le_right (hD' _) (le_add_of_nonneg_right (norm_nonneg _))
  have hr : r.HasTemperateGrowth := ⟨hPull.const_smul l, fun n => ⟨1, D' n, fun x => by
    simpa only [pow_one] using hDeriv n x⟩⟩
  let g := SchwartzMap.smulLeftCLM ℂ r f
  have hg (q : ℕ × ℕ) : schwartzSeminormFamily ℝ Space3 ℂ q g ≤ S q := by
    obtain ⟨k,n⟩ := q
    apply SchwartzMap.seminorm_le_bound ℝ k n g
      (Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hD' j))
        (add_nonneg (hB₀ (k,n-j)) (hB₀ (k+1,n-j))))
    intro x
    rw [SchwartzMap.smulLeftCLM_apply hr]
    refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_smul_le hr.1 (f.smooth ⊤) x
      (by simp : (n : ℕ∞ω) ≤ ∞)) (pow_nonneg (norm_nonneg _) _)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hWeighted : ‖x‖^k * (1 + ‖x‖) * ‖iteratedFDeriv ℝ (n-j) f x‖ ≤
        B (k,n-j) + B (k+1,n-j) := by
      calc
        _ = ‖x‖^k * ‖iteratedFDeriv ℝ (n-j) f x‖ +
            ‖x‖^(k+1) * ‖iteratedFDeriv ℝ (n-j) f x‖ := by rw [pow_succ]; ring
        _ ≤ _ := add_le_add
          ((SchwartzMap.le_seminorm ℝ k (n-j) f x).trans (hB (k,n-j) f hf))
          ((SchwartzMap.le_seminorm ℝ (k+1) (n-j) f x).trans (hB (k+1,n-j) f hf))
    calc
      _ = ((n.choose j : ℝ) * ‖iteratedFDeriv ℝ j r x‖) *
          (‖x‖^k * ‖iteratedFDeriv ℝ (n-j) f x‖) := by ring
      _ ≤ ((n.choose j : ℝ) * (D' j * (1 + ‖x‖))) *
          (‖x‖^k * ‖iteratedFDeriv ℝ (n-j) f x‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hDeriv j x) (Nat.cast_nonneg _))
          (by positivity)
      _ = ((n.choose j : ℝ) * D' j) *
          (‖x‖^k * (1 + ‖x‖) * ‖iteratedFDeriv ℝ (n-j) f x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hWeighted (mul_nonneg (Nat.cast_nonneg _) (hD' _))
  refine ⟨g, hBox g hg, fun X => ?_⟩
  rw [SchwartzMap.smulLeftCLM_apply_apply hr]
  simp only [r, a₀, Complex.real_smul, smul_eq_mul]

end QG.Scalar.Fields
