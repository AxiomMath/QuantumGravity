import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularFixedSelectors

/-! Cartesian derivatives of the recovered frame on scaled regular support. -/

noncomputable section

open Set QG.ScalarModel QG.Canonical QG.Canonical.BindingRanges
open scoped Classical ContDiff Matrix.Norms.Elementwise Topology

namespace QG.Scalar.Microscopic.StoredAngularFrameDerivatives

open StoredPartnerRegularity StoredPolygonCoordinates

variable {n : ℕ} {W : Fin 3 → ℝ → ℝ}

theorem centred_smul (a : ℝ) (k : Shell n) : centred (a • k) = a • centred k := by
  funext i
  simp only [centred, Pi.smul_apply, ← Finset.smul_sum, smul_sub, smul_smul]
  rw [mul_comm a]

theorem shape_smul {a : ℝ} (ha : 0 < a) (k : Shell n) : shape (a • k) = shape k := by
  let S : ℝ := ∑ j, ‖centred k j‖
  funext i
  simp only [shape, centred_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos ha,
    ← Finset.mul_sum, smul_smul]
  change ((a*S)⁻¹ * a) • centred k i = S⁻¹ • centred k i
  by_cases hS : S = 0
  · simp [hS]
  · rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]

def read (W : Fin 3 → ℝ → ℝ) (k : Shell n) : Mat3 := StoredAngularFrame.frame W (shape k)

/-- A homogeneous degree-zero map has exact derivative scaling. The
chain rule here uses a linear equivalence, including at nonsmooth points. -/
theorem derivative_scale {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : E → V} (hg : ∀ {a : ℝ}, 0 < a → ∀ x, g (a • x) = g x)
    {a : ℝ} (ha : 0 < a) (q : ℕ) (x : E) :
    iteratedFDeriv ℝ q g (a • x) = (a⁻¹)^q • iteratedFDeriv ℝ q g x := by
  let T : E ≃L[ℝ] E := (LinearEquiv.smulOfNeZero ℝ E a⁻¹ (inv_ne_zero ha.ne')).toContinuousLinearEquiv
  have hT (z : E) : T z = a⁻¹ • z := rfl
  have hfun : g ∘ T = g := funext fun z => hg (inv_pos.mpr ha) z
  have h := T.iteratedFDerivWithin_comp_right g uniqueDiffOn_univ (x := a • x) (mem_univ _) q
  simp only [hfun, preimage_univ, iteratedFDerivWithin_univ, hT,
    smul_smul, inv_mul_cancel₀ ha.ne', one_smul] at h
  rw [h]
  ext v
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousLinearEquiv.coe_coe, hT,
    smul_apply]
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp

private def core (n : ℕ) (R α : ℝ) : Set (Shell n) :=
  Metric.closedBall 0 R ∩ ⋂ j, {k | α ≤ ‖centred k j‖}

private theorem core_compact (n : ℕ) (R α : ℝ) : IsCompact (core n R α) :=
  (isCompact_closedBall _ _).inter_right (isClosed_iInter fun j =>
    isClosed_le continuous_const ((continuous_apply j).comp contDiff_centred.continuous).norm)

private theorem shape_smooth_core (c : Constants) (hn : 0 < n) {R α : ℝ} (hα : 0 < α)
    {k : Shell n} (hk : k ∈ core n R α) : ContDiffAt ℝ ∞ shape k := by
  have hc (j : Fin n) : 0 < ‖centred k j‖ := hα.trans_le (mem_iInter.mp hk.2 j)
  have hr : 0 < radius c k := mul_pos (length_pos c) (Finset.sum_pos (fun j _ => hc j)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
  exact shape_contDiffAt (fun j => norm_ne_zero_iff.mp (hc j).ne') hr.ne'

/-- On a fixed compact family of scaled shells with centred legs and
determinant bounded below, the recovered common frame has derivative norm
at most a constant times the inverse physical scale to the derivative order. -/
theorem read_bound (c : Constants) (hn : 0 < n) (hW : ∀ i, ContDiff ℝ ∞ (W i))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (R : ℝ) (q : ℕ) :
    ∃ L : ℝ, ∀ {a : ℝ}, 0 < a → ∀ k : Shell n,
      ‖k‖ ≤ a*R → (∀ j, a*α ≤ ‖centred k j‖) →
      β ≤ |StoredAngularFrame.orientation W (shape k)| →
      ‖iteratedFDeriv ℝ q (read W) k‖ ≤ L * (a⁻¹)^q := by
  let S := core n R α
  let f (k : Shell n) : ℝ := |StoredAngularFrame.orientation W (shape k)|
  let K := S ∩ f ⁻¹' Ici β
  have hS : IsCompact S := core_compact n R α
  have hf : ContinuousOn f S := by
    intro k hk
    exact ((StoredAngularFrame.orientation_smooth hW).contDiffAt.comp k
      (shape_smooth_core c hn hα hk)).continuousAt.abs.continuousWithinAt
  have hK : IsCompact K := hf.upperSemicontinuousOn.isCompact_inter_preimage_Ici hS β
  have hF : ContinuousOn (iteratedFDeriv ℝ q (read W)) K := by
    intro k hk
    have ho : StoredAngularFrame.orientation W (shape k) ≠ 0 := by
      intro hz
      have hh : β ≤ |StoredAngularFrame.orientation W (shape k)| := hk.2
      rw [hz, abs_zero] at hh
      linarith
    have hs := (StoredAngularFrame.frame_smooth hW ho).comp k (shape_smooth_core c hn hα hk.1)
    exact (hs.continuousAt_iteratedFDeriv (k := q) (by simp)).continuousWithinAt
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn hF
  refine ⟨L, fun {a} ha k hk hcent hdet => ?_⟩
  let u : Shell n := a⁻¹ • k
  have hu : K u := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      change ‖a⁻¹ • k‖ ≤ R
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), inv_mul_eq_div]
      exact (div_le_iff₀ ha).mpr (by simpa [mul_comm] using hk)
    · apply mem_iInter.mpr
      intro j
      change α ≤ ‖centred (a⁻¹ • k) j‖
      rw [centred_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha),
        inv_mul_eq_div, le_div_iff₀ ha]
      simpa [mul_comm] using hcent j
    · change β ≤ |StoredAngularFrame.orientation W (shape (a⁻¹ • k))|
      rwa [shape_smul (inv_pos.mpr ha)]
  have hku : k = a • u := by rw [show u = a⁻¹ • k from rfl, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have hs := derivative_scale (g := read W) (fun ha k => congrArg (StoredAngularFrame.frame W)
    (shape_smul ha k)) ha q u
  rw [hku, hs, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (inv_pos.mpr ha).le _), mul_comm L]
  exact mul_le_mul_of_nonneg_left (hL _ hu) (pow_nonneg (inv_pos.mpr ha).le _)

end QG.Scalar.Microscopic.StoredAngularFrameDerivatives
