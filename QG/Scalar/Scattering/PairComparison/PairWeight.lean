import QG.Scalar.Scattering.PhaseSpace.Rest
import QG.Scalar.Scattering.Collision.Angular.Edge

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel

theorem positive_u_bound (A : CollisionData) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s > 0, |A.u s| ≤ B := by
  have hnear : ∀ᶠ s in 𝓝[>] (0 : ℝ), A.u s / s < 2 :=
    A.positive.2.2.2.2.1.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
  obtain ⟨ε, hε, hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hnear
  have hfar : ∀ᶠ s in atTop, A.u s < A.fixedPoint + 1 :=
    A.positive.2.2.2.2.2.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨R, hlarge⟩ := eventually_atTop.mp hfar
  have hcts : ContinuousOn A.u (Icc ε R) :=
    A.positive.2.2.2.1.mono (fun _ hx => hε.trans_le hx.1)
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcts
  refine ⟨max (2 * ε) (max (A.fixedPoint + 1) M), ?_, ?_⟩
  · exact (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hε.le).trans (le_max_left _ _)
  intro s hs
  rw [abs_of_pos (A.positive.2.2.1 s hs)]
  by_cases hse : s ≤ ε
  · calc
      A.u s ≤ 2 * s := (div_lt_iff₀ hs).mp (hsmall ⟨hs, hse⟩) |>.le
      _ ≤ 2 * ε := by gcongr
      _ ≤ _ := le_max_left _ _
  by_cases hsr : R ≤ s
  · exact (hlarge s hsr).le.trans ((le_max_left _ _).trans (le_max_right _ _))
  exact (hM (mem_image_of_mem A.u ⟨le_of_not_ge hse, le_of_not_ge hsr⟩)).trans
    ((le_max_right _ _).trans (le_max_right _ _))

theorem edgeShort_lower (A : CollisionData) {l t : ℝ} (hl : 0 < l) (hlt : l ≤ t) :
    ∃ η > (0 : ℝ), ∀ w ∈ Icc l t, η ≤ edgeShort A w := by
  have hdiv : ContinuousOn (fun w : ℝ => 1 / w) (Icc l t) :=
    continuousOn_const.div continuousOn_id (fun _ hw => (hl.trans_le hw.1).ne')
  have hlog : ContinuousOn (fun w : ℝ => Real.log (1 / w)) (Icc l t) :=
    Real.continuousOn_log.comp hdiv
      (fun _ hw => one_div_ne_zero (hl.trans_le hw.1).ne')
  have hc : ContinuousOn (edgeShort A) (Icc l t) :=
    Real.continuous_exp.comp_continuousOn
      (((continuousOn_const.mul (hlog.pow 2)).add hlog).add continuousOn_const)
  obtain ⟨w, _, hw⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlt) hc
  exact ⟨edgeShort A w, edgeShort_pos _ _, fun _ he => hw he⟩

/-- The fixed positive collision scale gives a first-order angular endpoint bound. -/
theorem ordered_weight_bound (A : CollisionData) (t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, |b| ≤ 1 →
      let r := (1 - b) / 2
      let d := r * (1 - r)
      let w := t * Real.sqrt (1 - d)
      let v₀ := d / (1 - d) ^ (3 / 2 : ℝ)
      let z := 4 * w / v₀
      let y := hStar * w
      let α := A.zeta (w / A.edge)
      let Q := if w ≤ A.edge then edgeQ A.χ w v₀ else 0
      |α * Q * (A.u y / y) + (1 - α) * (A.u z / z)| ≤ C * d := by
  obtain ⟨B, hB, hu⟩ := positive_u_bound A
  let l : ℝ := t / 2
  have hl : 0 < l := half_pos ht
  obtain ⟨η, hη, hη_le⟩ := edgeShort_lower A hl (half_le_self ht.le)
  let q : ℝ := (3 / 4 : ℝ) ^ (3 / 2 : ℝ)
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hStar_pos : 0 < hStar := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  let P := B / (hStar * l)
  let R := B / (4 * l)
  have hP : 0 ≤ P := div_nonneg hB (mul_nonneg hStar_pos.le hl.le)
  have hR : 0 ≤ R := div_nonneg hB (mul_nonneg (by norm_num) hl.le)
  refine ⟨(P / η + R) / q, by positivity, ?_⟩
  intro b hb r d w v₀ z y α Q
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  have hr : 0 ≤ r ∧ r ≤ 1 := by dsimp [r]; constructor <;> linarith
  have hd : 0 ≤ d := mul_nonneg hr.1 (sub_nonneg.mpr hr.2)
  have hd₁ : d ≤ 1 / 4 := by dsimp [d]; nlinarith [sq_nonneg (r - 1 / 2)]
  have hw : w ∈ Icc l t := by
    have h₁ : (1 / 2 : ℝ) ≤ Real.sqrt (1 - d) :=
      Real.le_sqrt_of_sq_le (by linarith)
    have h₂ : Real.sqrt (1 - d) ≤ 1 := (Real.sqrt_le_iff).mpr ⟨zero_le_one, by linarith⟩
    exact ⟨by simpa only [l, w, div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left h₁ ht.le,
      by simpa [w] using mul_le_mul_of_nonneg_left h₂ ht.le⟩
  have hw_pos : 0 < w := hl.trans_le hw.1
  have hv : 0 ≤ v₀ := div_nonneg hd (Real.rpow_nonneg (by linarith) _)
  have hv_le : v₀ ≤ d / q := by
    apply div_le_div_of_nonneg_left hd hq
    exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have hy_le : hStar * l ≤ y := mul_le_mul_of_nonneg_left hw.1 hStar_pos.le
  have hy_pos : 0 < y := (mul_pos hStar_pos hl).trans_le hy_le
  have hy : |A.u y / y| ≤ P := by
    rw [abs_div, abs_of_pos hy_pos]
    exact (div_le_div_of_nonneg_right (hu y hy_pos) hy_pos.le).trans
      (div_le_div_of_nonneg_left hB (mul_pos hStar_pos hl) hy_le)
  have hz : |A.u z / z| ≤ R * v₀ := by
    by_cases hv₀ : v₀ = 0
    · simp [z, hv₀]
    have hz_pos : 0 < z := div_pos (by positivity) (lt_of_le_of_ne hv (Ne.symm hv₀))
    rw [show A.u z / z = A.u z * v₀ / (4 * w) from div_div_eq_mul_div _ _ _,
      abs_div, abs_mul, abs_of_nonneg hv, abs_of_pos (show (0 : ℝ) < 4 * w by positivity)]
    calc
      _ ≤ (B * v₀) / (4 * w) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hu z hz_pos) hv) (by positivity)
      _ ≤ (B * v₀) / (4 * l) :=
        div_le_div_of_nonneg_left (mul_nonneg hB hv) (by positivity)
          (mul_le_mul_of_nonneg_left hw.1 (by norm_num))
      _ = R * v₀ := by dsimp [R]; ring
  have hstep : 0 ≤ A.χ (2 * (w / A.edge)) ∧ A.χ (2 * (w / A.edge)) ≤ 1 := by
    let s := 2 * (w / A.edge)
    exact ⟨(A.step.2.1 _ (min_le_left 1 s)).symm.trans_le (A.step.1 (min_le_right 1 s)),
      (A.step.1 (le_max_left s 2)).trans_eq (A.step.2.2 _ (le_max_right s 2))⟩
  have hα : 0 ≤ α ∧ α ≤ 1 := by dsimp [α, CollisionData.zeta]; constructor <;> linarith [hstep.1, hstep.2]
  have hQ : |Q| ≤ v₀ / η := by
    by_cases hwe : w ≤ A.edge
    · have hwe' : w ∈ Ioc 0 A.edge := ⟨hw_pos, hwe⟩
      change |(if w ≤ A.edge then edgeQ A.χ w v₀ else 0)| ≤ v₀ / η
      rw [ite_eq_left hwe]
      by_cases hvη : v₀ ≤ η
      · rw [edgeQ_zero A hwe' (hvη.trans (hη_le w hw)), abs_zero]
        exact div_nonneg hv hη.le
      exact (edgeQ_bound A hwe' v₀).trans ((le_div_iff₀ hη).mpr (by linarith))
    simpa [Q, hwe] using (div_nonneg hv hη.le)
  calc
    _ ≤ |α * Q * (A.u y / y)| + |(1 - α) * (A.u z / z)| := abs_add_le _ _
    _ ≤ (v₀ / η) * P + R * v₀ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hα.1, abs_of_nonneg (sub_nonneg.mpr hα.2)]
      apply add_le_add
      · calc
          _ ≤ (1 * (v₀ / η)) * P := by
            gcongr
            exact hα.2
          _ = _ := by rw [one_mul]
      · calc
          _ ≤ 1 * (R * v₀) := by
            gcongr
            exact sub_le_self _ hα.1
          _ = _ := one_mul _
    _ = (P / η + R) * v₀ := by ring
    _ ≤ (P / η + R) * (d / q) := mul_le_mul_of_nonneg_left hv_le (by positivity)
    _ = (P / η + R) / q * d := by ring

end QG.Scalar.Scattering
