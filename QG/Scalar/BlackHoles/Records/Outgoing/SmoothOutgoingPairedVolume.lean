import QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingPairedLines
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The volume integral of the paired bumps, obtained by slicing along
a signed Cartesian direction selected from the central phase gradient. -/

noncomputable section

set_option maxHeartbeats 1500000

open MeasureTheory Set Filter Metric
open scoped InnerProductSpace Interval ENNReal BigOperators

namespace QG.Scalar.Records.SmoothOutgoingHard

open ScalarModel ScalarModel.BH
open private unitBump unitBump_smooth unitBump_zero from QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingHardPacket
open private boundedData partner direction transverse linear strength base detuning point from QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingPairedLines

private abbrev Transverse := Fin 2 → ℝ

private def axis (j : Fin 3) : Space3 := EuclideanSpace.single j 1

private theorem axis_norm (j : Fin 3) : ‖axis j‖ = 1 := by simp [axis]

private theorem large_axis (v : Space3) :
    ∃ j : Fin 3, ‖v‖ / 3 ≤ |⟪v, axis j⟫_ℝ| := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun j : Fin 3 => |v j|) Finset.univ_nonempty
  refine ⟨j, ?_⟩
  rw [axis, EuclideanSpace.inner_single_right, conj_trivial, one_mul, div_le_iff₀ (by norm_num)]
  have hsq : ‖v‖ ^ 2 ≤ 3 * |v j| ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      ∑ l : Fin 3, ‖v l‖ ^ 2 ≤ ∑ _l : Fin 3, |v j| ^ 2 := by
        exact Finset.sum_le_sum fun l hl => pow_le_pow_left₀ (abs_nonneg _) (hj l hl) 2
      _ = _ := by simp
  nlinarith only [hsq, norm_nonneg v, abs_nonneg (v j), sq_nonneg (v j)]

private def cartesian (j : Fin 3) : (ℝ × Transverse) ≃ᵐ Space3 :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm.trans (MeasurableEquiv.toLp 2 _)

private theorem cartesian_preserving (j : Fin 3) :
    MeasurePreserving (cartesian j) ((volume : Measure ℝ).prod volume) volume :=
  (PiLp.volume_preserving_toLp _).comp (volume_preserving_piFinSuccAbove (fun _ => ℝ) j).symm

private theorem cartesian_eq (j : Fin 3) (t : ℝ) (q : Transverse) :
    cartesian j (t,q) = cartesian j (0,q) + t • axis j := by
  ext k
  refine (Fin.forall_iff_succAbove (P := fun k => cartesian j (t,q) k =
    (cartesian j (0,q) + t • axis j) k) j).mpr ⟨?_, fun l => ?_⟩ k
  · simp [cartesian, axis]
  · simp [cartesian, axis, Fin.succAbove_ne]

private theorem cartesian_ortho (j : Fin 3) (q : Transverse) :
    ⟪cartesian j (0,q), axis j⟫_ℝ = 0 := by
  simp [cartesian, axis, EuclideanSpace.inner_single_right]

private theorem cartesian_transverse_bound (j : Fin 3) {q : Transverse}
    (hq : ‖cartesian j (0,q)‖ ≤ 1) : q ∈ closedBall (0 : Transverse) 1 := by
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonempty]
  intro k
  have hk := PiLp.norm_apply_le (p := (2 : ℝ≥0∞)) (cartesian j (0,q)) (j.succAbove k)
  exact (by simpa [cartesian] using hk : ‖q k‖ ≤ ‖cartesian j (0,q)‖) |>.trans hq

private def pairedIntegrand (P a : Space3) (B d Δ z L : ℝ) (u : Space3) : ℂ :=
  let R := radialDifference P z u
  (↑(unitBump (Δ + R) * unitBump u) : ℂ) *
    cis (L * (⟪a,u⟫_ℝ + B * (d * R + z / 2 * R ^ 2)))

private theorem pairedIntegrand_zero (P a : Space3) (B d Δ z L : ℝ) {u : Space3}
    (hu : 1 ≤ ‖u‖) : pairedIntegrand P a B d Δ z L u = 0 := by
  simp [pairedIntegrand, unitBump_zero _ hu]

private theorem pairedIntegrand_continuous {P : Space3} (hP : P ≠ 0)
    (a : Space3) (B d Δ z L : ℝ) : Continuous (pairedIntegrand P a B d Δ z L) := by
  have hR : Continuous (radialDifference P z) := by
    unfold radialDifference
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro u
    exact (add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr hP)).ne'
  unfold pairedIntegrand cis
  dsimp only
  exact ((Complex.continuous_ofReal.comp
    ((unitBump_smooth.continuous.comp (continuous_const.add hR)).mul unitBump_smooth.continuous))).mul
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul ((continuous_const.inner continuous_id).add
        (continuous_const.mul ((continuous_const.mul hR).add (continuous_const.mul (hR.pow 2)))))))))

/-- Uniform all-order bound after integrating over the two transverse
coordinates with their ordinary product Lebesgue measure. -/
theorem paired_volume_bound (b ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    ∃ ζ > 0, ∃ C ≥ 0, ∀ z, |z| ≤ ζ → ∀ (P a : Space3) (B d Δ L : ℝ),
      ‖P‖ ∈ Icc (1/32 : ℝ) 1 → ‖a‖ ≤ 1 → B ∈ Icc 0 b → d ∈ Icc 0 2 →
      Δ ∈ Icc (-1) 1 → 0 < L → 3 * ε ≤ ‖a + (B * d / ‖P‖) • P‖ →
      ‖∫ u, pairedIntegrand P a B d Δ z L u‖ ≤ C / L ^ n := by
  obtain ⟨ζ, hζ, C, hC, hl⟩ := paired_line_integral_bound b ε hε n
  let V := closedBall (0 : Transverse) 1
  refine ⟨ζ, hζ, (volume V).toReal * C, by positivity, ?_⟩
  intro z hz P a B d Δ L hP ha hB hd hΔ hL hG
  let G := a + (B * d / ‖P‖) • P
  obtain ⟨j, hj⟩ := large_axis G
  have he : ε ≤ |⟪G, axis j⟫_ℝ| := (by linarith only [hG] : ε ≤ ‖G‖ / 3).trans hj
  let e := if 0 ≤ ⟪G, axis j⟫_ℝ then axis j else -axis j
  have hen : ‖e‖ = 1 := by unfold e; split_ifs <;> simp [axis_norm]
  have heG : ε ≤ ⟪G,e⟫_ℝ := by
    by_cases h : 0 ≤ ⟪G,axis j⟫_ℝ
    · simpa [e, h, abs_of_nonneg h] using he
    · simpa [e, h, abs_of_neg (lt_of_not_ge h)] using he
  have hPn : 0 < ‖P‖ := (by norm_num : (0 : ℝ) < 1/32).trans_le hP.1
  let F := pairedIntegrand P a B d Δ z L
  have hFc : Continuous F := pairedIntegrand_continuous (norm_pos_iff.mp hPn) a B d Δ z L
  have hFs : HasCompactSupport F := HasCompactSupport.intro (isCompact_closedBall (0 : Space3) 1)
    (fun u hu => pairedIntegrand_zero P a B d Δ z L (by
      rw [mem_closedBall, dist_zero_right, not_le] at hu
      exact hu.le))
  have hFI := (cartesian_preserving j).integrable_comp_of_integrable
    (hFc.integrable_of_hasCompactSupport hFs)
  rw [← (cartesian_preserving j).integral_comp' F]
  change ‖∫ q, (F ∘ cartesian j) q ∂(volume.prod volume)‖ ≤ _
  rw [integral_prod_symm _ hFI]
  let K (q : Transverse) := ∫ t : ℝ, F (cartesian j (t,q))
  have hline (q : Transverse) : K q = ∫ t : ℝ, F (cartesian j (0,q) + t • e) := by
    unfold K e
    split_ifs with h
    · apply integral_congr_ae
      filter_upwards with t
      rw [cartesian_eq j t q]
    · calc
        _ = ∫ t : ℝ, F (cartesian j (0,q) + (-t) • axis j) := by
          simp only [← cartesian_eq]
          exact (integral_neg_eq_self (fun t : ℝ => F (cartesian j (t,q))) volume).symm
        _ = _ := by simp only [neg_smul, smul_neg]
  have horth (q : Transverse) : ⟪cartesian j (0,q),e⟫_ℝ = 0 := by
    unfold e
    split_ifs <;> simp [cartesian_ortho]
  have hnorm (q : Transverse) (t : ℝ) :
      ‖cartesian j (0,q) + t • e‖ ^ 2 = ‖cartesian j (0,q)‖ ^ 2 + t ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, horth, norm_smul, hen, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have hzero (q : Transverse) (hq : 1 < ‖cartesian j (0,q)‖) : K q = 0 := by
    rw [hline]
    apply integral_eq_zero_of_ae
    filter_upwards with t
    apply pairedIntegrand_zero
    nlinarith only [hnorm q t, sq_nonneg t, norm_nonneg (cartesian j (0,q) + t • e),
      mul_pos (sub_pos.mpr hq) (by positivity : 0 < ‖cartesian j (0,q)‖ + 1)]
  have hbound (q : Transverse) : ‖K q‖ ≤ C / L ^ n := by
    by_cases hq : ‖cartesian j (0,q)‖ ≤ 1
    · let p : PairLineData := (P,e,cartesian j (0,q),a,B,d,Δ)
      have hp : p ∈ boundedData b ε := by
        refine ⟨hP, hen, hq, ha, hB, hd, hΔ, horth q, ?_⟩
        change ε * ‖P‖ ≤ ⟪a,e⟫_ℝ * ‖P‖ + B * (d * ⟪P,e⟫_ℝ)
        have h := mul_le_mul_of_nonneg_right heG hPn.le
        rw [show ⟪G,e⟫_ℝ * ‖P‖ = ⟪a,e⟫_ℝ * ‖P‖ + B * (d * ⟪P,e⟫_ℝ) by
          simp only [G, inner_add_left, real_inner_smul_left]
          field_simp] at h
        exact h
      rw [hline, ← intervalIntegral.integral_eq_integral_of_support_subset]
      · exact hl z hz p hp L hL
      · intro t ht
        have ha' : |t| ≤ 1 := by
          by_contra! h
          have hu : 1 ≤ ‖cartesian j (0,q) + t • e‖ := by
            nlinarith only [hnorm q t, sq_nonneg ‖cartesian j (0,q)‖, sq_abs t,
              norm_nonneg (cartesian j (0,q) + t • e),
              mul_pos (sub_pos.mpr h) (by positivity : 0 < |t| + 1)]
          exact ht (pairedIntegrand_zero P a B d Δ z L hu)
        exact ⟨by linarith [(abs_le.mp ha').1], by linarith [(abs_le.mp ha').2]⟩
    · rw [hzero q (lt_of_not_ge hq), norm_zero]
      positivity
  change ‖∫ q, K q‖ ≤ _
  have hV : MeasurableSet V := isClosed_closedBall.measurableSet
  have hrestrict : (∫ q, K q) = ∫ q in V, K q := by
    rw [← integral_indicator hV]
    apply integral_congr_ae
    filter_upwards with q
    by_cases hq : q ∈ V
    · rw [indicator_of_mem hq]
    · rw [indicator_of_notMem hq, hzero]
      exact lt_of_not_ge fun h => hq (cartesian_transverse_bound j h)
  rw [hrestrict]
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := V) measure_closedBall_lt_top (fun q _ => hbound q)
  exact h.trans_eq (by unfold Measure.real; ring)

end QG.Scalar.Records.SmoothOutgoingHard
