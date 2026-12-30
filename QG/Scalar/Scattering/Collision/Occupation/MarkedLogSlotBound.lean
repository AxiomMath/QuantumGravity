import QG.Scalar.Scattering.Collision.Occupation.MarkedLogSupport
import QG.Scalar.Scattering.Collision.Occupation.MarkedLogPhysicalCutoff

/-! Uniform log-radial derivative estimates for the mass-normalized slot. -/

noncomputable section
open Filter Set
open scoped Topology ContDiff

namespace QG.Scalar.Scattering
open ScalarModel

/-- The mass-normalized added slot has the same single inverse soft fraction
at every log-radial derivative order. Its derivative is zero outside the
closed soft band, and the bound is uniform in the pair and triple shapes. -/
theorem exists_bound_iteratedDeriv_markedRestSlot (A : CollisionData) (c : Constants)
    (k : ℕ) (hA : A.Rs ≤ 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ b : ℕ, ∀ (p : RestShapes 0) (q : RestShapes 1)
      (a : Fin 3) (i : Spins 2) (j : Spins 3) (m : ℝ), 0 < m → c.vertex * m < 1 →
      let ρ := ‖q.val a‖
      let z := c.vertex * m
      ‖iteratedDeriv k (fun h : ℝ =>
        (m * Real.exp h) • addedMarkSlot A c ((m * Real.exp h) • p.val)
          ((m * Real.exp h) • q.val) a i j) 0‖ ≤
        if z^6 ≤ ρ ∧ ρ ≤ z^4 then C * m^3 * (1 + Real.log (1/z))^b / ρ else 0 := by
  obtain ⟨K, hK, hcut⟩ := exists_bound_iteratedDeriv_markedRadialWindow A 3 k
  obtain ⟨C, hC, b, htree⟩ := exists_marked_unitTree_bound_on_log_support c
  refine ⟨K * C, mul_nonneg hK hC, b, ?_⟩
  intro p q a i j m hm hz₁ ρ z
  have hz : 0 < z := mul_pos (vertex_pos c) hm
  have hlog : 0 ≤ 1 + Real.log (1/z) :=
    add_nonneg (by norm_num) (Real.log_nonneg
      ((le_div_iff₀ hz).2 (by simpa only [one_mul] using hz₁.le)))
  have hnonneg : 0 ≤ (if z^6 ≤ ρ ∧ ρ ≤ z^4 then K * C * m^3 * (1 + Real.log (1/z))^b / ρ else 0) := by
    split
    · have hρ : 0 ≤ ρ := norm_nonneg _
      positivity
    · rfl
  let F (h : ℝ) := Real.exp (3*h) * markedRadialWindow A c p.val q.val a (m * Real.exp h)
  let W := (m^3 • treeEntry c p.val q.val i j) / (Real.sqrt 12 : ℂ)
  by_cases hs : allScalar i ∧ (∀ b ≠ a, j b = sc)
  · cases hj : j a <;>
      simpa only [addedMarkSlot, hj, ite_eq_left hs, smul_zero, iteratedDeriv_const, ite_self, norm_zero] using hnonneg
  cases hj : j a with
  | inr t =>
    simpa only [addedMarkSlot, hj, smul_zero, iteratedDeriv_const, ite_self, norm_zero] using hnonneg
  | inl t =>
    have he (h : ℝ) :
        (m * Real.exp h) • addedMarkSlot A c ((m * Real.exp h) • p.val)
          ((m * Real.exp h) • q.val) a i j = F h • W := by
      have hr := mul_pos hm (Real.exp_pos h)
      rw [addedMarkSlot, hj, ite_eq_right hs, markedWindow_rest_dilate A c p.val q.val a (restShapes_total p) hr,
        treeEntry_dilate c _ hr]
      simp only [F, W, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow]
      rw [show Real.exp (3*h) = Real.exp h ^ 3 by
        rw [← Real.exp_nat_mul]
        norm_num]
      push_cast
      ring
    simp_rw [he]
    have hF : ContDiffAt ℝ k F 0 := by
      have hr : ContDiffAt ℝ k (fun h : ℝ => m * Real.exp h) 0 := by fun_prop
      have hw : ContDiffAt ℝ k (markedRadialWindow A c p.val q.val a) (m * Real.exp 0) :=
        contDiffAt_markedRadialWindow A c p.val q.val a k (mul_pos hm (Real.exp_pos 0))
      have hw' : ContDiffAt ℝ k (markedRadialWindow A c p.val q.val a ∘
          fun h : ℝ => m * Real.exp h) (0 : ℝ) := hw.comp 0 hr
      exact (by fun_prop : ContDiffAt ℝ k (fun h : ℝ => Real.exp (3*h)) 0).mul hw'
    rw [iteratedDeriv_smul_const hF]
    by_cases hsup : (0 : ℝ) ∈ tsupport (fun h => markedRadialWindow A c p.val q.val a (m * Real.exp h))
    · obtain ⟨hl, hu, ht⟩ := htree A p q a i j m hA hm hsup
      rw [ite_eq_left ⟨hl, hu⟩, norm_smul, Real.norm_eq_abs]
      have hcut' : |iteratedDeriv k F 0| ≤ K := hcut c p.val q.val a m hm
      have hW : ‖W‖ ≤ m^3 * ‖treeEntry c p.val q.val i j‖ := by
        have h12 : 1 ≤ Real.sqrt 12 := by
          simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 12 by norm_num)
        simp only [W, norm_div, norm_smul, Real.norm_of_nonneg (pow_nonneg hm.le _),
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact div_le_self (by positivity) h12
      calc
        _ ≤ K * (m^3 * ‖treeEntry c p.val q.val i j‖) :=
          mul_le_mul hcut' hW (norm_nonneg _) hK
        _ ≤ K * (m^3 * (C * (1 + Real.log (1/z))^b / ρ)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (pow_nonneg hm.le _)) hK
        _ = _ := by ring
    · have hzero : iteratedDeriv k F 0 = 0 :=
        iteratedDeriv_mul_markedRadialWindow_eq_zero_off_support A c p.val q.val a m
          (fun h => Real.exp (3*h)) k hsup
      simpa only [hzero, zero_smul, norm_zero] using hnonneg

end QG.Scalar.Scattering
