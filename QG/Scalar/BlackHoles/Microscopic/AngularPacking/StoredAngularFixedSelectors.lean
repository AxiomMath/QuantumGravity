import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularExplicitSeeds

/-! Fixed dimensionless selectors and their dependence on the seed length gap. -/

noncomputable section

open Set QG.ScalarModel QG.Canonical
open scoped Classical ContDiff

namespace QG.Scalar.Microscopic.StoredAngularFixedSelectors

open StoredPartnerColumns (count)
open StoredAngularExplicitSeeds
open StoredAngularFrame (selected orientation)
open private bump bump_center bump_bound from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellCutoffs

def reference : ContDiffBump (0 : ℝ) := bump 0 (show (0 : ℝ) < 1 by norm_num)

def scalarCut (a ρ : ℝ) (x : ℝ) : ℝ := reference (ρ⁻¹ • (x-a))

theorem scalarCut_smooth (a ρ : ℝ) : ContDiff ℝ ∞ (scalarCut a ρ) :=
  reference.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul ρ⁻¹)

theorem scalarCut_center (a ρ : ℝ) : scalarCut a ρ a = 1 := by
  simpa only [scalarCut, sub_self, smul_zero, reference] using
    bump_center 0 (show (0 : ℝ) < 1 by norm_num)

theorem scalarCut_support {a ρ x : ℝ} (hρ : 0 < ρ) (h : scalarCut a ρ x ≠ 0) : |x-a| < ρ := by
  have hb := bump_bound (a := 0) (r := 1) h
  simp only [sub_zero, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hρ)] at hb
  rwa [inv_mul_eq_div, div_lt_iff₀ hρ, one_mul] at hb

theorem scalarCut_derivative_bound (q : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ a ρ, 0 < ρ → ∀ x,
      ‖iteratedFDeriv ℝ q (scalarCut a ρ) x‖ ≤ K * (ρ⁻¹)^q := by
  have hcompact := reference.hasCompactSupport
  obtain ⟨K, hK, hbound⟩ := hcompact.exists_bound_iteratedFDeriv reference.contDiff q
  refine ⟨K, hK, fun a ρ hρ x => ?_⟩
  have hs : ContDiff ℝ q (reference : ℝ → ℝ) := reference.contDiff
  change ‖iteratedFDeriv ℝ q (fun z => reference (ρ⁻¹ • (z-a))) x‖ ≤ _
  rw [iteratedFDeriv_comp_sub (f := fun z => reference (ρ⁻¹ • z)) q a x,
    congrFun (iteratedFDeriv_comp_const_smul ρ⁻¹ hs) (x-a), norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (inv_pos.mpr hρ).le _), mul_comm K]
  exact mul_le_mul_of_nonneg_left (hbound q le_rfl _) (pow_nonneg (inv_pos.mpr hρ).le _)

private theorem bump_eq_scalarCut (a : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    bump a hρ x = scalarCut a ρ x := by
  rw [ContDiffBump.apply, scalarCut, reference, ContDiffBump.apply]
  change (someContDiffBumpBase ℝ).toFun (ρ/(ρ/2)) ((ρ/2)⁻¹ • (x-a)) =
    (someContDiffBumpBase ℝ).toFun (1/(1/2)) ((1/2)⁻¹ • (ρ⁻¹ • (x-a)-0))
  rw [sub_zero, smul_smul]
  have hR : ρ/(ρ/2) = (1:ℝ)/(1/2) := by field_simp [hρ.ne']
  have hI : (ρ/2)⁻¹ = ((1:ℝ)/2)⁻¹*ρ⁻¹ := by field_simp [hρ.ne']
  rw [hR, hI]

def energyCut (e : ℝ) {δ : ℝ} (hδ : 0 < δ) (E : ℝ) : ℝ := bump e hδ E

def momentumCut {δ : ℝ} (hδ : 0 < δ) (p : Space3) : ℝ :=
  bump 0 (sq_pos_of_pos hδ) (‖p‖^2)

theorem energyCut_derivative_bound (q : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ (e δ : ℝ) (hδ : 0 < δ) E,
      ‖iteratedFDeriv ℝ q (energyCut e hδ) E‖ ≤ K * (δ⁻¹)^q := by
  obtain ⟨K, hK, h⟩ := scalarCut_derivative_bound q
  refine ⟨K, hK, fun e δ hδ E => ?_⟩
  rw [show energyCut e hδ = scalarCut e δ from funext (bump_eq_scalarCut e hδ)]
  exact h _ _ hδ _

private def momentumReference (p : Space3) : ℝ := reference (‖p‖^2)

/-- Although written as a smooth bump of squared momentum, the physical
momentum cut costs one inverse momentum width per derivative. -/
theorem momentumCut_derivative_bound (q : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ δ (hδ : 0 < δ) p,
      ‖iteratedFDeriv ℝ q (momentumCut hδ) p‖ ≤ K * (δ⁻¹)^q := by
  have hs : ContDiff ℝ ∞ momentumReference := reference.contDiff.comp (contDiff_norm_sq ℝ)
  have hk : HasCompactSupport momentumReference := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Space3) 1)
    intro p hp
    by_contra! hn
    have h := bump_bound (a := 0) (r := 1) hn
    rw [sub_zero, abs_of_nonneg (sq_nonneg _)] at h
    apply hp
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith only [h, norm_nonneg p]
  obtain ⟨K, hK, hb⟩ := hk.exists_bound_iteratedFDeriv hs q
  refine ⟨K, hK, fun δ hδ p => ?_⟩
  have hr : momentumCut hδ = fun z => momentumReference (δ⁻¹ • z) := by
    funext z
    rw [momentumCut, bump_eq_scalarCut, scalarCut, sub_zero, momentumReference, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ), smul_eq_mul, mul_pow, inv_pow]
  rw [hr, congrFun (iteratedFDeriv_comp_const_smul δ⁻¹ (hs.of_le (by simp))) p, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (inv_pos.mpr hδ).le _), mul_comm K]
  exact mul_le_mul_of_nonneg_left (hb q le_rfl _) (pow_nonneg (inv_pos.mpr hδ).le _)

def weights (odd : Bool) (ε : ℝ) (i : Fin 3) : ℝ → ℝ :=
  scalarCut (‖normalized odd ε (head odd i)‖^2) (ε/400)

theorem weights_smooth (odd : Bool) (ε : ℝ) (i : Fin 3) : ContDiff ℝ ∞ (weights odd ε i) :=
  scalarCut_smooth _ _

theorem weights_derivative_bound (q : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ (odd : Bool) (ε : ℝ), 0 < ε → ∀ i x,
      ‖iteratedFDeriv ℝ q (weights odd ε i) x‖ ≤ K * ((ε/400)⁻¹)^q := by
  obtain ⟨K, hK, hb⟩ := scalarCut_derivative_bound q
  exact ⟨K, hK, fun odd ε hε i x => hb _ _ (by positivity) x⟩

theorem recovers_seed {odd : Bool} {ε : ℝ} (hε : 0 < ε) (hsmall : ε ≤ 1/10000) :
    selected (weights odd ε) (normalized odd ε) = fun i => normalized odd ε (head odd i) := by
  funext i
  unfold selected
  rw [Finset.sum_eq_single (head odd i)]
  · rw [weights, scalarCut_center, one_smul]
  · intro j _ hj
    have hj₀ : weights odd ε i (‖normalized odd ε j‖^2) = 0 := by
      by_contra hn
      have hb := abs_lt.mp (scalarCut_support (show 0 < ε/400 by positivity) hn)
      rcases lt_or_gt_of_ne hj with hl | hl
      · linarith only [hb.1, normalized_squared_gap hε hsmall hl, hε]
      · linarith only [hb.2, normalized_squared_gap hε hsmall hl, hε]
    rw [hj₀, zero_smul]
  · simp

theorem orientation_margin {odd : Bool} {ε : ℝ} (hε : 0 < ε) (hsmall : ε ≤ 1/10000) :
    (1/6000 : ℝ) ≤ orientation (weights odd ε) (normalized odd ε) := by
  rw [orientation, recovers_seed hε hsmall]
  exact normalized_determinant hε hsmall

end QG.Scalar.Microscopic.StoredAngularFixedSelectors
