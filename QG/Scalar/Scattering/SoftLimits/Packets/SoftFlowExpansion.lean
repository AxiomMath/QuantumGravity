import QG.Scalar.Scattering.Clustering.FastFlowCorrection
import QG.Scalar.Scattering.Radial.SoftRadialDifference

/-! A two-date insertion expansion retaining each single column correction. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Canonical.RadialGroup

/-- The two-date flow agrees to order sixteen with the original insertion
and the insertions linear in either first-order column correction. -/
theorem softFlow_expansion {c : Constants} {x : Realized c} (F : Flow x) {K : ℝ} (hK : 0 ≤ K) :
    ∃ L ≥ (0 : ℝ), ∀ {b : ℝ}, 0 < b → b ≤ 1 →
      ∀ (t : Dates) (u v j k r q : x.H.E),
        ‖j‖ ≤ K * b^4 → ‖k‖ ≤ K * b^4 → ‖r‖ ≤ K * b^8 → ‖q‖ ≤ K * b^8 →
        FastFlowColumn F (K * b^9) u → FastFlowColumn F (K * b^9) v →
        FastFlowColumn F (K * b^13) j → FastFlowColumn F (K * b^13) k →
        let R := delayFreeConjugate x (unitaryOp (F.run 1))
        let U := u + j + r
        let V := v + k + q
        ‖(⟪R t.outgoing V, R t.incoming U⟫_ℂ - ⟪V, U⟫_ℂ) / Complex.I -
          (datedInsertion F t u v + datedInsertion F t j v + datedInsertion F t u k)‖ ≤ L * b^16 := by
  obtain ⟨C, hC, hCorrect⟩ := fastFlow_correction F (K := 2 * K) (by positivity)
  refine ⟨C + 2 * K^2, by positivity, ?_⟩
  intro b hb hb₁ t u v j k r q hj hk hr hq hu hv hjCol hkCol R U V
  have hAdd {a : ℝ} {l m y z : x.H.E}
      (hy : HasDerivAt (fun s => F.run s (x.F.free a l)) y 0)
      (hz : HasDerivAt (fun s => F.run s (x.F.free a m)) z 0) :
      HasDerivAt (fun s => F.run s (x.F.free a (l + m))) (y + z) 0 := by
    have hMap : (fun s => F.run s (x.F.free a (l + m))) =
        (fun s => F.run s (x.F.free a l)) + (fun s => F.run s (x.F.free a m)) := by
      funext s
      simp only [Pi.add_apply, map_add]
    rw [hMap]
    exact hy.add hz
  have hSumCol {l m : x.H.E} (hl : FastFlowColumn F (K * b^9) l)
      (hm : FastFlowColumn F (K * b^13) m) : FastFlowColumn F ((2 * K) * b^9) (l + m) := by
    intro a
    obtain ⟨y, hy, hyBound⟩ := hl a
    obtain ⟨z, hz, hzBound⟩ := hm a
    refine ⟨y + z, hAdd hy hz, ?_⟩
    have hPow : b^13 ≤ b^9 := pow_le_pow_of_le_one hb.le hb₁ (by decide)
    calc
      ‖y + z‖ ≤ K * b^9 + K * b^13 := (norm_add_le _ _).trans (add_le_add hyBound hzBound)
      _ ≤ K * b^9 + K * b^9 := add_le_add_right (mul_le_mul_of_nonneg_left hPow hK) _
      _ = _ := by ring
  have hZeroDeriv (a : ℝ) :
      HasDerivAt (fun s => F.run s (x.F.free a (0 : x.H.E))) 0 0 := by
    simpa only [map_zero] using hasDerivAt_const (0 : ℝ) (0 : x.H.E)
  have hZeroCol : FastFlowColumn F ((2 * K) * b^13) 0 := by
    intro a
    exact ⟨0, hZeroDeriv a, by rw [norm_zero]; positivity⟩
  have hZeroLeft : FastFlowSmallPair F ((2 * K) * b^16) 0 (v + k) := by
    intro a y hy
    rw [hy.unique (hZeroDeriv a), inner_zero_right, norm_zero]
    positivity
  have hZeroRight : FastFlowSmallPair F ((2 * K) * b^16) (u + j) 0 := by
    intro a y _
    rw [map_zero, inner_zero_left, norm_zero]
    positivity
  have hCap (l : x.H.E) (hl : ‖l‖ ≤ K * b^8) : ‖l‖ ≤ (2 * K) * b^8 :=
    hl.trans (mul_le_mul_of_nonneg_right (by linarith only [hK]) (pow_nonneg hb.le _))
  obtain ⟨yi, hyi, _⟩ := hu t.incoming
  obtain ⟨yo, hyo, _⟩ := hu t.outgoing
  obtain ⟨ji, hji, hjiBound⟩ := hjCol t.incoming
  obtain ⟨jo, hjo, hjoBound⟩ := hjCol t.outgoing
  have hi := hAdd hyi hji
  have ho := hAdd hyo hjo
  let Q := (⟪R t.outgoing V, R t.incoming U⟫_ℂ - ⟪V, U⟫_ℂ) / Complex.I
  have hMain : ‖Q - datedInsertion F t (u + j) (v + k)‖ ≤ C * b^16 := by
    have h := hCorrect hb hb₁ t.incoming t.outgoing (u + j) (v + k) 0 0 r q
      (by rw [norm_zero]; positivity) (by rw [norm_zero]; positivity)
      (hCap r hr) (hCap q hq) (hSumCol hu hjCol) (hSumCol hv hkCol) hZeroCol hZeroCol
      hZeroLeft hZeroRight _ _ hi ho
    simpa only [Q, R, U, V, datedInsertion, hi.deriv, ho.deriv, ← sub_div, norm_div,
      Complex.norm_I, div_one, add_zero] using h
  have hSplit : datedInsertion F t (u + j) (v + k) =
      datedInsertion F t u v + datedInsertion F t j v + datedInsertion F t u k +
        datedInsertion F t j k := by
    simp only [datedInsertion, hi.deriv, ho.deriv, hyi.deriv, hyo.deriv, hji.deriv, hjo.deriv]
    simp only [map_add, inner_add_left, inner_add_right, sub_div, add_div]
    abel
  have hMixedAt (a : ℝ) (z : x.H.E) (hz : ‖z‖ ≤ K * b^13) :
      ‖⟪x.F.free a k, z⟫_ℂ‖ ≤ K^2 * b^16 := by
    calc
      _ ≤ ‖k‖ * ‖z‖ := by simpa only [free_norm] using norm_inner_le_norm (x.F.free a k) z
      _ ≤ (K * b^4) * (K * b^13) := mul_le_mul hk hz (norm_nonneg _) (by positivity)
      _ = K^2 * b^17 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb.le hb₁ (by decide)) (sq_nonneg _)
  have hMixed : ‖datedInsertion F t j k‖ ≤ 2 * (K^2 * b^16) := by
    simp only [datedInsertion, hji.deriv, hjo.deriv, norm_div, Complex.norm_I, div_one, two_mul]
    exact (norm_sub_le _ _).trans
      (add_le_add (hMixedAt t.incoming ji hjiBound) (hMixedAt t.outgoing jo hjoBound))
  change ‖Q - (datedInsertion F t u v + datedInsertion F t j v + datedInsertion F t u k)‖ ≤ _
  rw [show Q - (datedInsertion F t u v + datedInsertion F t j v + datedInsertion F t u k) =
      (Q - datedInsertion F t (u + j) (v + k)) + datedInsertion F t j k by rw [hSplit]; abel]
  exact ((norm_add_le _ _).trans (add_le_add hMain hMixed)).trans_eq (by ring)

end QG.Scalar.Scattering
