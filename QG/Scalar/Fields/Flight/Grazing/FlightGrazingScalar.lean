import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingPlacementBounds

/-! Uniform control of the scaled scalar derivative on grazing rays. -/

noncomputable section

open scoped ContDiff Topology

namespace QG.Scalar.Fields

open QG.ScalarModel.Null
open QG.Scalar.Measurements.Stations (pilotCompact_lipschitzOnWith)

set_option autoImplicit false

theorem flight_grazing_scalar {K U : Set (Param × Param)}
    (hK : IsCompact K) (hConv : Convex ℝ K) (hU : IsOpen U) (hIn : K ⊆ U)
    {f : Param × Param → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    {L : ℝ} (hL : 0 ≤ L) :
    ∃ M ≥ (1:ℝ), ∀ {x a y : Param} {l : ℝ}, ‖a‖ = 1 → |l| ≤ L → (x,y) ∈ K →
    let g := fun s : ℝ => l*f (x+s • a,y)
    HasDerivAt g (deriv g 0) 0 ∧ |deriv g 0| ≤ M ∧
    ∀ t ≥ (0:ℝ), (x+t • a,y) ∈ K →
      DifferentiableAt ℝ g t ∧ |deriv g t - deriv g 0| ≤ M*t := by
  have hD : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  obtain ⟨Lip, hLip⟩ := pilotCompact_lipschitzOnWith hK hConv hU hIn hD
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hD.continuousOn.mono hIn)
  let M := max 1 (max (L * C) (L * (Lip : ℝ)))
  have hM₀ : L * C ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM₁ : L * (Lip : ℝ) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M, le_max_left _ _, ?_⟩
  intro x a y l ha hl hx g
  have hDeriv (s : ℝ) (hs : (x + s • a, y) ∈ K) :
      HasDerivAt g (l * fderiv ℝ f (x + s • a, y) (a, 0)) s := by
    have hfAt := (hf.contDiffAt (hU.mem_nhds (hIn hs))).differentiableAt (by simp)
    have hLine : HasDerivAt (fun r : ℝ => (x + r • a, y)) (a, 0) s := by
      simpa only [one_smul] using
        (((hasDerivAt_id' s).smul_const a).const_add x).prodMk (hasDerivAt_const s y)
    exact (hfAt.hasFDerivAt.comp_hasDerivAt s hLine).const_mul l
  have hDeriv₀ : HasDerivAt g (l * fderiv ℝ f (x, y) (a, 0)) 0 := by
    have h0 : (x + (0 : ℝ) • a, y) ∈ K := by simpa only [zero_smul, add_zero] using hx
    simpa only [zero_smul, add_zero] using hDeriv 0 h0
  have hUnit : ‖((a, 0) : Param × Param)‖ = 1 := by simp [Prod.norm_def, ha]
  refine ⟨?_, ?_, ?_⟩
  · rw [hDeriv₀.deriv]
    exact hDeriv₀
  · have hApply := (fderiv ℝ f (x, y)).le_opNorm ((a, 0) : Param × Param)
    rw [hUnit, mul_one] at hApply
    rw [hDeriv₀.deriv, abs_mul, ← Real.norm_eq_abs]
    exact (mul_le_mul hl (hApply.trans (hC _ hx)) (norm_nonneg _) hL).trans hM₀
  · intro t ht hxt
    have hDerivₜ := hDeriv t hxt
    refine ⟨hDerivₜ.differentiableAt, ?_⟩
    have hDist : dist (x + t • a, y) (x, y) = t := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm,
        add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht, ha, mul_one]
    have hDiff := hLip.dist_le_mul (x + t • a, y) hxt (x, y) hx
    rw [dist_eq_norm, hDist] at hDiff
    have hApply := (fderiv ℝ f (x + t • a, y) - fderiv ℝ f (x, y)).le_opNorm
      ((a, 0) : Param × Param)
    rw [hUnit, mul_one] at hApply
    rw [hDerivₜ.deriv, hDeriv₀.deriv, ← mul_sub, abs_mul, ← Real.norm_eq_abs]
    calc
      _ ≤ L * ((Lip : ℝ) * t) :=
        mul_le_mul hl (hApply.trans hDiff) (norm_nonneg _) hL
      _ = (L * (Lip : ℝ)) * t := (mul_assoc _ _ _).symm
      _ ≤ M * t := mul_le_mul_of_nonneg_right hM₁ ht

end QG.Scalar.Fields
