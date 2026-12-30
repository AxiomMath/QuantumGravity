import QG.Scalar.Geometry.Flow.CutFlow

/-! Extend the truncated phase equation by a bounded Lipschitz vector field
which coincides with it on one fixed physical neighborhood. -/

noncomputable section
open Filter MeasureTheory Set
open scoped NNReal Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1200000

private def radialProject {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (r : ℝ) (x : V) : V := (r / max r ‖x‖) • x

private theorem radialProject_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r : ℝ} (hr : 0 < r) {x : V} (hx : ‖x‖ ≤ r) : radialProject r x = x := by
  simp only [radialProject, max_eq_left hx, div_self hr.ne', one_smul]

private theorem radialProject_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r : ℝ} (hr : 0 < r) (x : V) : ‖radialProject r x‖ ≤ r := by
  have hM : 0 < max r ‖x‖ := hr.trans_le (le_max_left _ _)
  rw [radialProject, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hM.le), div_mul_eq_mul_div,
    div_le_iff₀ hM]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le

private theorem radialProject_lipschitz {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r : ℝ} (hr : 0 < r) : LipschitzWith 2 (radialProject r : V → V) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  change ‖radialProject r x - radialProject r y‖ ≤ 2 * ‖x - y‖
  let Mx := max r ‖x‖
  let My := max r ‖y‖
  let ax := r / Mx
  let ay := r / My
  have hMx : 0 < Mx := hr.trans_le (le_max_left _ _)
  have hMy : 0 < My := hr.trans_le (le_max_left _ _)
  have hax : 0 ≤ ax := div_nonneg hr.le hMx.le
  have hax₁ : ax ≤ 1 := (div_le_one hMx).mpr (le_max_left _ _)
  have hquot : 0 ≤ ‖y‖ / My := div_nonneg (norm_nonneg _) hMy.le
  have hquot₁ : ‖y‖ / My ≤ 1 := (div_le_one hMy).mpr (le_max_right _ _)
  have hMdiff : |My - Mx| ≤ ‖x - y‖ := by
    have h := abs_max_sub_max_le_abs ‖y‖ ‖x‖ r
    rw [max_comm ‖y‖ r, max_comm ‖x‖ r] at h
    have hnorm := dist_norm_norm_le y x
    rw [Real.dist_eq, norm_sub_rev y x] at hnorm
    exact h.trans hnorm
  have hfactor : ax - ay = ax * (My - Mx) / My := by
    dsimp [ax, ay]
    field_simp
  have hterm : |ax - ay| * ‖y‖ ≤ ‖x - y‖ := by
    rw [hfactor, abs_div, abs_mul, abs_of_nonneg hax, abs_of_pos hMy]
    calc
      _ = (ax * (‖y‖ / My)) * |My - Mx| := by ring
      _ ≤ 1 * |My - Mx| :=
        mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left hquot hax₁).trans hquot₁) (abs_nonneg _)
      _ ≤ ‖x - y‖ := by simpa only [one_mul] using hMdiff
  change ‖ax • x - ay • y‖ ≤ 2 * ‖x - y‖
  rw [show ax • x - ay • y = ax • (x - y) + (ax - ay) • y by
    rw [smul_sub, sub_smul]; abel]
  calc
    _ ≤ ‖ax • (x - y)‖ + ‖(ax - ay) • y‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ + ‖x - y‖ := by
      simp only [norm_smul, Real.norm_of_nonneg hax, Real.norm_eq_abs]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hax₁) hterm
    _ = 2 * ‖x - y‖ := (two_mul _).symm

private theorem bounded_lipschitz_ode {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {F : V → V} {K M : ℝ≥0} (hLip : LipschitzWith K F)
    (hM : ∀ p, ‖F p‖ ≤ M) (p₀ : V) {T : ℝ} (hT : 0 < T) :
    ∃ q : ℝ → V, q 0 = p₀ ∧ ∀ t ∈ Ioo (-T) T, HasDerivAt q (F (q t)) t := by
  let S : ℝ≥0 := ⟨T, hT.le⟩
  let t₀ : Icc (-T) T := ⟨0, neg_nonpos.mpr hT.le, hT.le⟩
  have hPL : IsPicardLindelof (fun (_ : ℝ) => F) t₀ p₀ (M * S) 0 M K := by
    refine ⟨fun _ _ => hLip.lipschitzOnWith, fun _ _ => continuous_const.continuousOn,
      fun _ _ x _ => hM x, ?_⟩
    change (M : ℝ) * max (T - 0) (0 - -T) ≤ (M : ℝ) * T - 0
    simp
  obtain ⟨q, hq₀, hq⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨q, hq₀, fun t ht => (hq t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

/-- One radius, independent of the spectral cutoff, on which the extended
bounded Lipschitz equation agrees with the physical cutoff equation. -/
theorem PhaseGradient.cutVector_extension {c : Constants} {B : StationaryEnergy c}
    (G : PhaseGradient B) :
    ∃ r₀ > 0, r₀ ≤ G.radius ∧ ∃ σ : Phase → Phase,
      (∀ p, ‖p‖ ≤ r₀ → σ p = p) ∧
      ∀ (n : ℕ) (p₀ : Phase) {T : ℝ}, 0 < T →
        ∃ q : ℝ → Phase, q 0 = p₀ ∧
          ∀ t ∈ Ioo (-T) T, HasDerivAt q (G.cutVector n (σ (q t))) t := by
  let P := fun p => physicalRiesz (G.load p)
  have hp : ContDiffAt ℝ 1 P 0 :=
    ((physicalRiesz.analyticAt _).comp (G.analytic 0 (Metric.mem_ball_self G.positive))).contDiffAt
  obtain ⟨K, U, hU, hLip⟩ := hp.exists_lipschitzOnWith
  obtain ⟨a, ha, hsub⟩ := Metric.mem_nhds_iff.mp hU
  let r₀ := min (a / 2) G.radius
  have hr₀ : 0 < r₀ := lt_min (half_pos ha) G.positive
  have hr₀a : r₀ < a := (min_le_left _ _).trans_lt (half_lt_self ha)
  have hrU (x : Phase) (hx : ‖x‖ ≤ r₀) : x ∈ U :=
    hsub (by rw [Metric.mem_ball, dist_zero_right]; exact hx.trans_lt hr₀a)
  let σ : Phase → Phase := radialProject r₀
  have hσ := radialProject_bound (V := Phase) hr₀
  have hσLip := radialProject_lipschitz (V := Phase) hr₀
  have hLip' : LipschitzWith (K * 2) (P ∘ σ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    calc
      _ ≤ (K : ℝ) * dist (σ x) (σ y) := hLip.dist_le_mul _ (hrU _ (hσ x)) _ (hrU _ (hσ y))
      _ ≤ (K : ℝ) * (2 * dist x y) :=
        mul_le_mul_of_nonneg_left (hσLip.dist_le_mul x y) K.coe_nonneg
      _ = _ := by simp only [NNReal.coe_mul, NNReal.coe_ofNat, mul_assoc]
  refine ⟨r₀, hr₀, min_le_right _ _, σ, fun p hp => radialProject_eq hr₀ hp, ?_⟩
  intro n p₀ T hT
  let F := (cutJ n) ∘ P ∘ σ
  have hJLip : LipschitzWith (n : ℝ≥0) (cutJ n) :=
    (cutJ n).lipschitzWith_of_opNorm_le (cutJ_opNorm n)
  have hF := hJLip.comp hLip'
  let L : ℝ≥0 := ⟨‖P 0‖ + (K : ℝ) * r₀, by positivity⟩
  have hL (p : Phase) : ‖P (σ p)‖ ≤ L := by
    have hb := hLip.dist_le_mul _ (hrU _ (hσ p)) _ (hrU 0 (by simpa using hr₀.le))
    rw [dist_eq_norm, dist_zero_right] at hb
    calc
      _ = ‖(P (σ p) - P 0) + P 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖P (σ p) - P 0‖ + ‖P 0‖ := norm_add_le _ _
      _ ≤ L := by
        have h := hb.trans (mul_le_mul_of_nonneg_left (hσ p) K.coe_nonneg)
        change ‖P (σ p) - P 0‖ + ‖P 0‖ ≤ ‖P 0‖ + (K : ℝ) * r₀
        linarith
  have hm (p : Phase) : ‖F p‖ ≤ ((n : ℝ≥0) * L : ℝ≥0) := by
    change ‖cutJ n (P (σ p))‖ ≤ (n : ℝ) * L
    exact ((cutJ n).le_opNorm _).trans
      (mul_le_mul (cutJ_opNorm n) (hL p) (norm_nonneg _) (Nat.cast_nonneg n))
  exact bounded_lipschitz_ode hF hm p₀ hT

end QG.Scalar.Geometry.Dirichlet
