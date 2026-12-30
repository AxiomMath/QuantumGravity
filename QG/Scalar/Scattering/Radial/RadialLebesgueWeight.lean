import QG.Scalar.Scattering.Delay.StarStripCutoff
import Mathlib.MeasureTheory.Covering.DensityTheorem

/-! The integrable majorant for the difference between a radially averaged
singular kernel and its sharp excision. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology ENNReal
namespace QG.Scalar.Scattering

/-- Radial approximate identity majorant. No normalization is imposed. -/
def radialPVWeight (ε x y : ℝ) : ℝ := ε / (ε + |y - x|) ^ 2

theorem radialPVWeight_nonneg (ε x y : ℝ) (hε : 0 ≤ ε) : 0 ≤ radialPVWeight ε x y :=
  div_nonneg hε (sq_nonneg _)

private theorem radialPVWeight_le (ε x y r : ℝ) (hε : 0 < ε) (hr : 0 ≤ r)
    (hy : r ≤ |y - x|) : radialPVWeight ε x y ≤ ε / (ε + r) ^ 2 := by
  apply div_le_div_of_nonneg_left hε.le (by positivity)
  exact pow_le_pow_left₀ (add_nonneg hε.le hr) (by linarith) 2

private theorem radialPVWeight_le_inv (ε x y : ℝ) (hε : 0 < ε) :
    radialPVWeight ε x y ≤ ε⁻¹ := by
  refine (radialPVWeight_le ε x y 0 hε le_rfl (abs_nonneg _)).trans_eq ?_
  rw [add_zero, pow_two, div_mul_eq_div_div, div_self hε.ne', one_div]

private theorem radialPVWeight_dyadic_bound (x ε a : ℝ) (hε : 0 < ε) (ha : 0 ≤ a)
    (F : ℝ → ℝ≥0∞)
    (hF : ∀ r > 0, (∫⁻ y in closedBall x r, F y) ≤ ENNReal.ofReal (a * r)) :
    (∫⁻ y, ENNReal.ofReal (radialPVWeight ε x y) * F y) ≤ ENNReal.ofReal (5 * a) := by
  classical
  let B (n : ℕ) := closedBall x ((2 : ℝ)^n * ε)
  let A (n : ℕ) := B (n+1) \ B n
  let W y := ENNReal.ofReal (radialPVWeight ε x y) * F y
  have hb (n : ℕ) : MeasurableSet (B n) := measurableSet_closedBall
  have ha' (n : ℕ) : MeasurableSet (A n) := (hb (n+1)).diff (hb n)
  have hcover : closedBall x ε ∪ (⋃ n, A n) = univ := by
    apply eq_univ_of_forall
    intro y
    have h : ∃ n : ℕ, y ∈ B n := by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (dist y x / ε) (by norm_num : (1 : ℝ) < 2)
      refine ⟨n, ?_⟩
      exact (div_lt_iff₀ hε).mp hn |>.le
    by_cases h₀ : y ∈ closedBall x ε
    · exact Or.inl h₀
    · have hmin : y ∈ B (Nat.find h) := Nat.find_spec h
      have hn : Nat.find h ≠ 0 := by
        intro hh
        rw [hh] at hmin
        exact h₀ (by simpa only [B, pow_zero, one_mul] using hmin)
      let n := (Nat.find h).pred
      have he : n + 1 = Nat.find h := Nat.succ_pred_eq_of_ne_zero hn
      refine Or.inr (mem_iUnion.mpr ⟨n, ?_⟩)
      exact ⟨by simpa only [he] using hmin, Nat.find_min h (by omega : n < Nat.find h)⟩
  have hdisj : Disjoint (closedBall x ε) (⋃ n, A n) := by
    apply disjoint_left.mpr
    intro y hy hyn
    obtain ⟨n, hn⟩ := mem_iUnion.mp hyn
    apply hn.2
    change dist y x ≤ (2 : ℝ)^n * ε
    exact (show dist y x ≤ ε from hy).trans
      (le_mul_of_one_le_left hε.le (one_le_pow₀ (by norm_num)))
  have hfirst : (∫⁻ y in closedBall x ε, W y) ≤ ENNReal.ofReal a := by
    calc
      _ ≤ ∫⁻ y in closedBall x ε, ENNReal.ofReal ε⁻¹ * F y :=
        lintegral_mono (fun y => mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
          (radialPVWeight_le_inv ε x y hε)) bot_le)
      _ ≤ ENNReal.ofReal ε⁻¹ * ENNReal.ofReal (a * ε) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_of_nonneg_left (hF ε hε) bot_le
      _ = _ := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hε.le)]
        congr 1
        field_simp
  have hshell (n : ℕ) : (∫⁻ y in A n, W y) ≤ ENNReal.ofReal (2 * a) * (2 : ℝ≥0∞)⁻¹ ^ n := by
    let r := (2 : ℝ)^n * ε
    let c := ε / r^2
    have hr : 0 < r := by dsimp [r]; positivity
    have hc : 0 ≤ c := by positivity
    calc
      _ ≤ ∫⁻ y in A n, ENNReal.ofReal c * F y := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (ha' n)] with y hy
        have hd : r ≤ |y - x| := by
          have hn : ¬dist y x ≤ r := hy.2
          simpa only [Real.dist_eq] using (le_of_lt (lt_of_not_ge hn))
        apply mul_le_mul_of_nonneg_right _ bot_le
        apply ENNReal.ofReal_le_ofReal
        refine (radialPVWeight_le ε x y r hε hr.le hd).trans ?_
        exact div_le_div_of_nonneg_left hε.le (sq_pos_of_pos hr)
          (pow_le_pow_left₀ hr.le (by linarith) 2)
      _ ≤ ∫⁻ y in B (n+1), ENNReal.ofReal c * F y := lintegral_mono_set sdiff_subset
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal (a * ((2 : ℝ)^(n+1) * ε)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_of_nonneg_left (hF _ (by positivity)) bot_le
      _ = _ := by
        rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_ofNat (n := 2),
          ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
          ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
          ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2*a)]
        congr 1
        dsimp only [c, r]
        rw [inv_pow, pow_succ]
        field_simp
        ring
  rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← hcover,
    lintegral_union (MeasurableSet.iUnion ha') hdisj]
  calc
    _ ≤ ENNReal.ofReal a + ∑' n, ∫⁻ y in A n, W y :=
      add_le_add hfirst (lintegral_iUnion_le _ _)
    _ ≤ ENNReal.ofReal a + ∑' n : ℕ, ENNReal.ofReal (2*a) * (2 : ℝ≥0∞)⁻¹ ^ n :=
      add_le_add_right (ENNReal.tsum_le_tsum hshell) _
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, ← ENNReal.ofReal_ofNat (n := 2),
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2*a),
        ← ENNReal.ofReal_add ha (by positivity)]
      congr 1
      ring

private theorem radialPV_positive_average (u : StarFibre volume) :
    ∀ᵐ x ∂volume, Tendsto (fun r : ℝ => ⨍ y in closedBall x r, ‖u y - u x‖)
      (𝓝[>] 0) (𝓝 0) := by
  have hl := (Lp.memLp u).locallyIntegrable (by norm_num)
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hl 1] with x hx
  apply hx (fun _ : ℝ => x) id tendsto_id
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
  exact mem_closedBall_self (by simpa only [id_eq, one_mul] using (show 0 < r from hr).le)

private theorem average_small_integral (u : StarFibre volume) (x : ℝ)
    (h : Tendsto (fun r : ℝ => ⨍ y in closedBall x r, ‖u y - u x‖)
      (𝓝[>] 0) (𝓝 0)) {a : ℝ} (ha : 0 < a) :
    ∃ δ > (0 : ℝ), ∀ r, 0 < r → r < δ →
      (∫⁻ y in closedBall x r, ENNReal.ofReal ‖u y - u x‖) ≤ ENNReal.ofReal (a * r) := by
  have hs := (tendsto_order.mp h).2 (a / 2) (half_pos ha)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hs)
  refine ⟨δ, hδ, fun r hr hdr => ?_⟩
  have hrd : r ∈ ball (0 : ℝ) δ := by
    simpa only [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr] using hdr
  have havg : (⨍ y in closedBall x r, ‖u y - u x‖) < a / 2 := hd hrd hr
  have hi : IntegrableOn (fun y => ‖u y - u x‖) (closedBall x r) :=
    ((Lp.memLp u).locallyIntegrable (by norm_num) |>.integrableOn_isCompact (isCompact_closedBall _ _)
      |>.sub (integrableOn_const (measure_closedBall_lt_top.ne))).norm
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [average_eq, Measure.real, Measure.restrict_apply_univ, Real.volume_closedBall, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, ← div_eq_inv_mul, div_lt_iff₀ (show 0 < 2 * r by positivity)] at havg
  linarith

/-- At almost every log mass the integrable inverse-square majorants
annihilate the local (L^2) representative oscillation. -/
theorem radialPVWeight_average_zero (u : StarFibre volume) (R : ℝ) :
    ∀ᵐ x ∂volume, Tendsto (fun ε => ∫ y in closedBall x R,
      radialPVWeight ε x y * ‖u y - u x‖) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [radialPV_positive_average u] with x hx
  let F := fun y => ‖u y - u x‖
  have hF : IntegrableOn F (closedBall x R) :=
    ((Lp.memLp u).locallyIntegrable (by norm_num) |>.integrableOn_isCompact (isCompact_closedBall _ _)
      |>.sub (integrableOn_const (measure_closedBall_lt_top.ne))).norm
  rw [Metric.tendsto_nhds]
  intro ζ hζ
  let a := ζ / 20
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨δ, hδ, hsmall⟩ := average_small_integral u x hx ha
  let ρ := δ / 2
  have hρ : 0 < ρ := half_pos hδ
  have hρδ : ρ < δ := half_lt_self hδ
  let B := closedBall x R
  let S := closedBall x ρ
  let M := ∫ y in B, F y
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  let ε₀ := ζ * ρ^2 / (4 * (M + 1))
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε₀)] with ε hε he
  have hε' : 0 < ε := hε
  let G := fun y => radialPVWeight ε x y * F y
  have hG : IntegrableOn G B := by
    refine (hF.const_mul ε⁻¹).mono' ?_ (Eventually.of_forall fun y => ?_)
    · exact (by unfold radialPVWeight; fun_prop : Measurable (radialPVWeight ε x)).aestronglyMeasurable.mul hF.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (radialPVWeight_nonneg ε x y hε'.le) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (radialPVWeight_le_inv ε x y hε') (norm_nonneg _)
  have hnear : (∫ y in B ∩ S, G y) ≤ 5 * a := by
    let H := S.indicator (fun y => ENNReal.ofReal (F y))
    have hball (r : ℝ) (hr : 0 < r) :
        (∫⁻ y in closedBall x r, H y) ≤ ENNReal.ofReal (a * r) := by
      by_cases h : r < ρ
      · refine (lintegral_mono (fun y => ?_)).trans (hsmall r hr (h.trans hρδ))
        exact indicator_le_self' (fun _ _ => bot_le) y
      · rw [lintegral_indicator measurableSet_closedBall, Measure.restrict_restrict measurableSet_closedBall]
        have hh : S ∩ closedBall x r = S := inter_eq_left.mpr (closedBall_subset_closedBall (le_of_not_gt h))
        rw [hh]
        exact (hsmall ρ hρ hρδ).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_of_not_gt h) ha.le))
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 5*a)).mp
    rw [ofReal_integral_eq_lintegral_ofReal (hG.mono_set inter_subset_left)
      (Eventually.of_forall fun y => mul_nonneg (radialPVWeight_nonneg ε x y hε'.le) (norm_nonneg _))]
    refine (le_trans ?_ (radialPVWeight_dyadic_bound x ε a hε' ha.le H hball))
    rw [← lintegral_indicator (measurableSet_closedBall.inter measurableSet_closedBall)]
    apply lintegral_mono
    intro y
    by_cases hy : y ∈ B ∩ S
    · change (B ∩ S).indicator (fun y => ENNReal.ofReal (G y)) y ≤
        ENNReal.ofReal (radialPVWeight ε x y) * H y
      rw [indicator_of_mem hy, ENNReal.ofReal_mul (radialPVWeight_nonneg ε x y hε'.le),
        show H y = ENNReal.ofReal (F y) from indicator_of_mem hy.2 _]
    · rw [indicator_of_notMem hy]
      exact bot_le
  have hfar : (∫ y in B \ S, G y) ≤ ε / ρ^2 * M := by
    refine (setIntegral_mono_on (hG.mono_set sdiff_subset) ((hF.mono_set sdiff_subset).const_mul (ε / ρ^2))
      (measurableSet_closedBall.diff measurableSet_closedBall) (fun y hy => ?_)).trans ?_
    · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hdist : ρ ≤ |y - x| := by
        exact (lt_of_not_ge (show ¬|y - x| ≤ ρ from fun hh => hy.2 (by simpa [Real.dist_eq] using hh))).le
      refine (radialPVWeight_le ε x y ρ hε' hρ.le hdist).trans ?_
      exact div_le_div_of_nonneg_left hε'.le (sq_pos_of_pos hρ)
        (pow_le_pow_left₀ hρ.le (by linarith) 2)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hF (Eventually.of_forall fun _ => norm_nonneg _)
          (Eventually.of_forall fun _ hy => hy.1)) (by positivity)
  have hsplit : (∫ y in B, G y) = (∫ y in B \ S, G y) + ∫ y in B ∩ S, G y := by
    rw [← setIntegral_union (disjoint_sdiff_inter : Disjoint (B \ S) (B ∩ S))
      (measurableSet_closedBall.inter measurableSet_closedBall)
      (hG.mono_set sdiff_subset) (hG.mono_set inter_subset_left), sdiff_union_inter]
  have hfar' : ε / ρ^2 * M < ζ / 4 := by
    have h1 : ε < ζ * ρ^2 / (4 * (M+1)) := he
    have h2 := (lt_div_iff₀ (by positivity : 0 < 4*(M+1))).mp h1
    have h3 : ε * (4 * M) < ζ * ρ^2 := by nlinarith
    rw [div_mul_eq_mul_div, div_lt_iff₀ (sq_pos_of_pos hρ)]
    linarith
  change dist (∫ y in B, G y) 0 < ζ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ =>
    mul_nonneg (radialPVWeight_nonneg ε x _ hε'.le) (norm_nonneg _)), hsplit]
  dsimp only [a] at hnear
  linarith [hfar.trans_lt hfar', hnear]

end QG.Scalar.Scattering
