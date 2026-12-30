import QG.ScalarModel.ResolvedStress
import QG.Scalar.Laboratory.Communication.Probes.Smoothing

/-! Positive normalized profiles for signed spatial tests. -/

noncomputable section

open MeasureTheory Metric Set

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel (Space3 Test)
open ScalarModel.Lab (unitBump)

set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem profile_smul_support (c : ℝ) (f : Test) :
    tsupport (⇑(c • f)) ⊆ tsupport (⇑f) :=
  tsupport_smul_subset_right (fun _ : Space3 => c) (⇑f)

private theorem profile_add_support (f g : Test) :
    tsupport (⇑(f + g)) ⊆ tsupport (⇑f) ∪ tsupport (⇑g) :=
  tsupport_add (⇑f) (⇑g)

private theorem profile_normalize (f : Test) (hc : HasCompactSupport (f : Space3 → ℝ))
    (hs : tsupport (f : Space3 → ℝ) ⊆ ball 0 1) (hn : ∀ z, 0 ≤ f z) (h0 : 0 < f 0) :
    0 < (∫ z, f z) ∧ unitBump ((∫ z, f z)⁻¹ • f) 1 0 := by
  have hI : 0 < ∫ z, f z :=
    f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hc hn h0.ne'
  refine ⟨hI, zero_lt_one, ?_, (profile_smul_support _ f).trans hs, ?_, ?_⟩
  · exact hc.of_isClosed_subset isClosed_closure (profile_smul_support _ f)
  · intro z
    change 0 ≤ (∫ z, f z)⁻¹ * f z
    exact mul_nonneg (inv_nonneg.mpr hI.le) (hn z)
  · change (∫ z, (∫ y, f y)⁻¹ • f z) = 1
    rw [integral_smul, smul_eq_mul, inv_mul_cancel₀ hI.ne']

/-- A signed test supported in the open unit ball is a real linear
combination of two nonnegative normalized profiles in the same ball. -/
theorem profile_signed (g : Test) (hc : HasCompactSupport (g : Space3 → ℝ))
    (hs : tsupport (g : Space3 → ℝ) ⊆ ball 0 1) :
    ∃ (p q : Test) (a b : ℝ), unitBump p 1 0 ∧ unitBump q 1 0 ∧ g = a • p + b • q := by
  let s : Set Space3 := insert 0 (tsupport (g : Space3 → ℝ))
  have hCompact : IsCompact s := hc.insert 0
  have hInside : s ⊆ ball 0 1 := insert_subset (mem_ball_self zero_lt_one) hs
  obtain ⟨z, hz, hMax⟩ := hCompact.exists_isMaxOn (insert_nonempty 0 _)
    (continuous_norm : Continuous (fun x : Space3 => ‖x‖)).continuousOn
  have hz₁ : ‖z‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hInside hz
  obtain ⟨r, hzr, hr₁⟩ := exists_between hz₁
  obtain ⟨R, hrR, hR₁⟩ := exists_between hr₁
  have hr : 0 < r := (norm_nonneg z).trans_lt hzr
  let cut : ContDiffBump (0 : Space3) := ⟨r, R, hr, hrR⟩
  let w : Test := cut.hasCompactSupport.toSchwartzMap cut.contDiff
  have hwc : HasCompactSupport (w : Space3 → ℝ) := cut.hasCompactSupport
  have hws : tsupport (w : Space3 → ℝ) ⊆ ball 0 1 := by
    change tsupport (cut : Space3 → ℝ) ⊆ ball 0 1
    rw [cut.tsupport_eq]
    exact closedBall_subset_ball hR₁
  have hwOne (x : Space3) (hx : x ∈ s) : w x = 1 := by
    apply cut.one_of_mem_closedBall
    rw [mem_closedBall, dist_zero_right]
    exact ((isMaxOn_iff.mp hMax) x hx).trans hzr.le
  let C := SchwartzMap.seminorm ℝ 0 0 g
  let M := C + 1
  have hM : 0 < M := by
    have hC : 0 ≤ C := apply_nonneg _ _
    dsimp only [M]
    linarith
  let q₀ : Test := M • w
  let p₀ : Test := g + q₀
  have hqc : HasCompactSupport (q₀ : Space3 → ℝ) :=
    hwc.of_isClosed_subset isClosed_closure (profile_smul_support M w)
  have hqs : tsupport (q₀ : Space3 → ℝ) ⊆ ball 0 1 :=
    (profile_smul_support M w).trans hws
  have hpc : HasCompactSupport (p₀ : Space3 → ℝ) := hc.add hqc
  have hps : tsupport (p₀ : Space3 → ℝ) ⊆ ball 0 1 :=
    (profile_add_support g q₀).trans (union_subset hs hqs)
  have hqn (x : Space3) : 0 ≤ q₀ x := mul_nonneg hM.le (cut.nonneg' x)
  have hpOn (x : Space3) (hx : x ∈ s) : 0 < p₀ x := by
    have hBound : -C ≤ g x := by
      have hNorm : ‖g x‖ ≤ C := g.norm_le_seminorm ℝ x
      exact (neg_le_neg hNorm).trans (by
        rw [Real.norm_eq_abs]
        exact neg_abs_le _)
    change 0 < g x + M * w x
    rw [hwOne x hx, mul_one]
    dsimp only [M]
    linarith
  have hpn (x : Space3) : 0 ≤ p₀ x := by
    by_cases hx : x ∈ s
    · exact (hpOn x hx).le
    · have hg : g x = 0 := image_eq_zero_of_notMem_tsupport
        (fun hx' => hx (mem_insert_of_mem _ hx'))
      change 0 ≤ g x + q₀ x
      rw [hg, zero_add]
      exact hqn x
  have hq0 : 0 < q₀ 0 := by
    change 0 < M * w 0
    rw [hwOne 0 (mem_insert _ _), mul_one]
    exact hM
  obtain ⟨hpI, hp⟩ := profile_normalize p₀ hpc hps hpn (hpOn 0 (mem_insert _ _))
  obtain ⟨hqI, hq⟩ := profile_normalize q₀ hqc hqs hqn hq0
  refine ⟨_, _, (∫ z, p₀ z), -(∫ z, q₀ z), hp, hq, ?_⟩
  rw [smul_smul, mul_inv_cancel₀ hpI.ne', one_smul, neg_smul, smul_smul,
    mul_inv_cancel₀ hqI.ne', one_smul]
  change g = g + q₀ + -q₀
  abel

private theorem profile_convex_aux {u p : Test} (hu : unitBump u 1 0) (hp : unitBump p 1 0)
    {c : ℝ} (hc : 0 ≤ c) : unitBump ((1 / (1 + c)) • (u + c • p)) 1 0 := by
  obtain ⟨_, huc, hus, hun, huI⟩ := hu
  obtain ⟨_, hpc, hps, hpn, hpI⟩ := hp
  have hcp : HasCompactSupport (⇑(c • p)) :=
    hpc.of_isClosed_subset isClosed_closure (profile_smul_support c p)
  have hSum : HasCompactSupport (⇑(u + c • p)) := huc.add hcp
  have hd : 0 < 1 + c := by linarith
  refine ⟨zero_lt_one, ?_, ?_, ?_, ?_⟩
  · exact hSum.of_isClosed_subset isClosed_closure (profile_smul_support _ _)
  · exact (profile_smul_support _ _).trans <| (profile_add_support u (c • p)).trans <|
      union_subset hus ((profile_smul_support c p).trans hps)
  · intro z
    change 0 ≤ (1 / (1 + c)) * (u z + c * p z)
    exact mul_nonneg (div_nonneg zero_le_one hd.le) (add_nonneg (hun z) (mul_nonneg hc (hpn z)))
  · have hiU : Integrable (u : Space3 → ℝ) := u.continuous.integrable_of_hasCompactSupport huc
    have hiP : Integrable (p : Space3 → ℝ) := p.continuous.integrable_of_hasCompactSupport hpc
    have hiCP : Integrable (fun z => c • p z) volume := hiP.smul c
    change (∫ z, (1 / (1 + c)) • (u z + c • p z)) = 1
    rw [integral_smul, integral_add hiU hiCP, integral_smul, huI, hpI]
    simp only [smul_eq_mul, mul_one]
    exact div_mul_cancel₀ _ hd.ne'

/-- Both convex averages are nonnegative normalized profiles in the open unit ball. -/
theorem profile_convex {u p : Test} (hu : unitBump u 1 0) (hp : unitBump p 1 0) :
    unitBump ((1/2 : ℝ) • (u + p)) 1 0 ∧
      unitBump ((1/3 : ℝ) • (u + (2 : ℝ) • p)) 1 0 := by
  constructor
  · simpa only [one_smul, show (1 : ℝ) + 1 = 2 by norm_num] using
      profile_convex_aux hu hp zero_le_one
  · simpa only [show (1 : ℝ) + 2 = 3 by norm_num] using
      profile_convex_aux hu hp (by norm_num : (0 : ℝ) ≤ 2)

end QG.Scalar.Measurements.Laboratory
