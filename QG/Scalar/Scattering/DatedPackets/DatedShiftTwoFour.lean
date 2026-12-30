import QG.Scalar.Scattering.DatedPackets.DatedShiftSecond
import QG.Scalar.Scattering.Clustering.FastShiftChannels
import QG.Scalar.Scattering.Clustering.FastConversionDifference

/-! The two shifted columns at counts two and four. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Recognition

open private conversion_adjoint_free from QG.Scalar.Scattering.Clustering.FastConversionDifference

private theorem datedShift_inner_count_ne {c : Constants} {x : Realized c}
    {m n : ℝ} (hne : m ≠ n) {v u : x.H.E}
    (hv : x.F.number.P {m} v = v) (hu : x.F.number.P {n} u = u) :
    ⟪v, u⟫_ℂ = 0 := by
  have hEmpty : x.F.number.P (∅ : Set ℝ) = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    exact (Recognition.lawZero x.F.number MeasurableSet.empty z).mp measure_empty
  have hProj : x.F.number.P {m} * x.F.number.P {n} = 0 := by
    rw [← x.F.number.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _),
      Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton.mpr hne), hEmpty]
  calc
    _ = ⟪x.F.number.P {m} v, x.F.number.P {n} u⟫_ℂ := by rw [hv, hu]
    _ = ⟪v, (x.F.number.P {m} * x.F.number.P {n}) u⟫_ℂ := by
      rw [mul_apply_eq_comp, ← (x.F.number.P {m}).adjoint_inner_left,
        (x.F.number.symm _ (measurableSet_singleton _)).adjoint_eq]
    _ = 0 := by rw [hProj, zero_apply, inner_zero_right]

/-- With no lowering on either free input, the count-two and count-four
columns pair only at cubic order in the small shift norm. The estimate
holds for two independent free dates. -/
theorem datedShift_two_four {c : Constants} (x : Realized c) {B : ℝ} (hB : 0 < B)
    (hb : B ≤ c.mass/2) :
    ∃ C ≥ (0:ℝ), ∀ {b : ℝ}, 0 < b → b ≤ 1 → 8*b^5 ≤ c.mass →
      ∀ {u v : x.H.E}, boundedEnergy x (b^5) u → boundedEnergy x (b^5) v →
      x.F.number.P {2} u = u → x.F.number.P {4} v = v →
      (∀ t : ℝ, (hardShiftGatedRaising hB hb).adjoint (x.F.free t u) = 0) →
      (∀ t : ℝ, (hardShiftGatedRaising hB hb).adjoint (x.F.free t v) = 0) →
      ∀ t s : ℝ,
      let W := delayFreeConjugate x (unitaryOp ((hardShiftGatedFlow hB hb).run 1))
      ‖⟪W s v, W t u⟫_ℂ‖ ≤ C*b^12*‖u‖*‖v‖ := by
  obtain ⟨K, hK, hFirst⟩ := fastShift_taylor x hB hb (ρ := 1/5) (by norm_num) (by norm_num)
  obtain ⟨M, hM, hSecond⟩ := datedShift_second x hB hb
  refine ⟨2*M + 3*K^2, by positivity, ?_⟩
  intro b hpos hb₁ hMass u v hu hv hu₂ hv₄ hMissU hMissV t s W
  let J := delayFreeConjugate x (hardShiftGatedSkew hB hb)
  have hJAdj (r : ℝ) : (J r).adjoint = -J r := by
    dsimp only [J]
    rw [conversion_adjoint_free, hardShiftGatedSkew_adjoint]
    simp only [delayFreeConjugate, mul_neg, neg_mul]
  have hCount {n : ℕ} {w : x.H.E} (r : ℝ) (hw : x.F.number.P {(n : ℝ)} w = w)
      (hMiss : (hardShiftGatedRaising hB hb).adjoint (x.F.free r w) = 0) :
      x.F.number.P {((n+1 : ℕ) : ℝ)} (J r w) = J r w := by
    simp only [J, delayFreeConjugate_apply, hardShiftGatedSkew, sub_apply, hMiss, sub_zero]
    exact fastSharp_free (fastShift_raise_sharp hB hb (fastSharp_free hw r)) (-r)
  have hU₃ (r : ℝ) : x.F.number.P {3} (J r u) = J r u := hCount (n := 2) r hu₂ (hMissU r)
  have hV₅ (r : ℝ) : x.F.number.P {5} (J r v) = J r v := hCount (n := 4) r hv₄ (hMissV r)
  have hBase : ⟪v, u⟫_ℂ = 0 := datedShift_inner_count_ne (by norm_num) hv₄ hu₂
  have hRightLinear : ⟪v, J t u⟫_ℂ = 0 := datedShift_inner_count_ne (by norm_num) hv₄ (hU₃ t)
  have hLeftLinear : ⟪J s v, u⟫_ℂ = 0 := datedShift_inner_count_ne (by norm_num) (hV₅ s) hu₂
  have hCrossLinear (r q : ℝ) : ⟪J r v, J q u⟫_ℂ = 0 :=
    datedShift_inner_count_ne (by norm_num) (hV₅ r) (hU₃ q)
  have hRightQuad : ⟪v, J t (J t u)⟫_ℂ = 0 := by
    rw [← (J t).adjoint_inner_left, hJAdj, neg_apply, inner_neg_left, hCrossLinear, neg_zero]
  have hLeftQuad : ⟪J s (J s v), u⟫_ℂ = 0 := by
    rw [← (J s).adjoint_inner_right, hJAdj, neg_apply, inner_neg_right, hCrossLinear, neg_zero]
  let du := W t u - u
  let dv := W s v - v
  let eu := du - J t u
  let ev := dv - J s v
  have hRight : ‖⟪v, du⟫_ℂ‖ ≤ M*b^12*‖u‖*‖v‖ := by
    calc
      _ = ‖⟪v, eu - (1/2 : ℂ) • J t (J t u)⟫_ℂ‖ := by
        simp only [eu, inner_sub_right, inner_smul_right, hRightLinear, hRightQuad, mul_zero, sub_zero]
      _ ≤ ‖v‖ * ‖eu - (1/2 : ℂ) • J t (J t u)‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (M*b^12*‖u‖) :=
        mul_le_mul_of_nonneg_left (hSecond hpos hMass hu t) (norm_nonneg _)
      _ = _ := by ring
  have hLeft : ‖⟪dv, u⟫_ℂ‖ ≤ M*b^12*‖u‖*‖v‖ := by
    calc
      _ = ‖⟪ev - (1/2 : ℂ) • J s (J s v), u⟫_ℂ‖ := by
        simp only [ev, inner_sub_left, inner_smul_left, hLeftLinear, hLeftQuad, mul_zero, sub_zero]
      _ ≤ ‖ev - (1/2 : ℂ) • J s (J s v)‖ * ‖u‖ := norm_inner_le_norm _ _
      _ ≤ (M*b^12*‖v‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (hSecond hpos hMass hv s) (norm_nonneg _)
      _ = _ := by ring
  have hPow₄ : (b^5)^(1 - (1/5 : ℝ)) = b^4 := by
    rw [← Real.rpow_natCast_mul hpos.le]
    norm_num
  have hPow₈ : (b^5)^(2 - 2*(1/5 : ℝ)) = b^8 := by
    rw [← Real.rpow_natCast_mul hpos.le]
    norm_num
  have hMass₄ : 4*b^5 ≤ c.mass := by linarith [pow_pos hpos 5]
  have hFirstAt {w : x.H.E} (hw : boundedEnergy x (b^5) w) (r : ℝ) :
      ‖J r w‖ ≤ K*b^4*‖w‖ ∧ ‖W r w - w - J r w‖ ≤ K*b^8*‖w‖ := by
    obtain ⟨_, hJ, hError⟩ := hFirst (pow_pos hpos 5) hMass₄ hw r
    exact ⟨by simpa only [J, hPow₄] using hJ, by simpa only [J, W, hPow₈] using hError⟩
  obtain ⟨hJu, hEu⟩ := hFirstAt hu t
  obtain ⟨hJv, hEv⟩ := hFirstAt hv s
  have hDu : ‖du‖ ≤ 2*K*b^4*‖u‖ := by
    calc
      _ = ‖J t u + eu‖ := by congr 1; dsimp only [eu]; abel
      _ ≤ ‖J t u‖ + ‖eu‖ := norm_add_le _ _
      _ ≤ K*b^4*‖u‖ + K*b^8*‖u‖ := add_le_add hJu hEu
      _ ≤ 2*K*b^4*‖u‖ := by
        have hPow : b^8 ≤ b^4 := pow_le_pow_of_le_one hpos.le hb₁ (by decide)
        have hTerm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hPow hK.le) (norm_nonneg u)
        linarith [hTerm]
  have hCross : ‖⟪dv, du⟫_ℂ‖ ≤ 3*K^2*b^12*‖u‖*‖v‖ := by
    have hSplit : ⟪dv, du⟫_ℂ = ⟪ev, du⟫_ℂ + ⟪J s v, eu⟫_ℂ := by
      simp only [ev, eu, inner_sub_left, inner_sub_right, hCrossLinear, sub_zero]
      ring
    rw [hSplit]
    calc
      _ ≤ ‖⟪ev, du⟫_ℂ‖ + ‖⟪J s v, eu⟫_ℂ‖ := norm_add_le _ _
      _ ≤ ‖ev‖ * ‖du‖ + ‖J s v‖ * ‖eu‖ := add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ ≤ (K*b^8*‖v‖)*(2*K*b^4*‖u‖) + (K*b^4*‖v‖)*(K*b^8*‖u‖) :=
        add_le_add (mul_le_mul hEv hDu (norm_nonneg _) (by positivity))
          (mul_le_mul hJv hEu (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have hTotal : ⟪W s v, W t u⟫_ℂ = ⟪v, du⟫_ℂ + ⟪dv, u⟫_ℂ + ⟪dv, du⟫_ℂ := by
    simp only [du, dv, inner_sub_left, inner_sub_right, hBase, sub_zero]
    ring
  rw [hTotal]
  calc
    _ ≤ (‖⟪v, du⟫_ℂ‖ + ‖⟪dv, u⟫_ℂ‖) + ‖⟪dv, du⟫_ℂ‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (M*b^12*‖u‖*‖v‖ + M*b^12*‖u‖*‖v‖) + 3*K^2*b^12*‖u‖*‖v‖ :=
      add_le_add (add_le_add hRight hLeft) hCross
    _ = _ := by ring

end QG.Scalar.Scattering
