import QG.Scalar.Scattering.Collision.Angular.SubleadingDuhamel

/-! The error of freezing both crossing columns and the full middle group. -/

noncomputable section
open Filter MeasureTheory NormedSpace Set
open scoped InnerProductSpace Interval

namespace QG.Scalar.Scattering
open ScalarModel

open private integral_mixedDuhamelMeasure isCompact_mixedDuhamelTimes
  from QG.Scalar.Scattering.Collision.Mixed.MixedPacketTriangle
open private continuous_exp_time from QG.Scalar.Scattering.Collision.Mixed.MixedDuhamel

private theorem subleading_triangle_mass : mixedDuhamelMeasure.real univ = 1 / 2 := by
  have h := integral_mixedDuhamelMeasure
    (F := fun _ : ℝ × ℝ => (1 : ℂ)) continuous_const
  rw [integral_const, Complex.real_smul, mul_one] at h
  simp_rw [intervalIntegral.integral_const, sub_zero, intervalIntegral.integral_smul_const,
    integral_id, Complex.real_smul, mul_one] at h
  have hr := congrArg Complex.re h
  norm_num at hr ⊢
  exact hr

/-- Freezing the two-crossing contribution gives half the undressed
column pairing, with a bound in the supplied size functional. -/
theorem subleading_crossing_price {H : Hilbert} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (G : BoundedInteraction.Group H) (B : E →L[ℂ] E) (hB : IsSelfAdjoint B)
    (J V : E →L[ℂ] H.E)
    (hD : ∀ w, HasDerivAt (fun t => G.U t (J w)) (Complex.I • (J (B w) + V w)) 0)
    (hO : ∀ w z, ⟪V w, J z⟫_ℂ = 0)
    (u v : E) (hu : ∀ w, ⟪J w, J u⟫_ℂ = ⟪w, u⟫_ℂ)
    (N : E → ℝ) (hN : ∀ x, 0 ≤ N x)
    {ξ C D M : ℝ} (hξ : 0 < ξ) (hC : 0 ≤ C) (hD₀ : 0 ≤ D) (hM : 0 ≤ M)
    (hV : ∀ x, ‖V x‖ ≤ ξ*C*N x)
    (hmid : ∀ (s : ℝ), |s| ≤ 1 → ∀ x, ‖G.U s (V x) - V x‖ ≤ ξ*M*N x)
    (hend : ∀ (s : ℝ), |s| ≤ 1 → ∀ x, let y := exp (s • (Complex.I • B)) x
      N (y-x) ≤ D*N x ∧ N y ≤ (1+D)*N x) :
    ‖⟪J v,G.U 1 (J u)⟫_ℂ - ⟪v,exp (Complex.I • B) u⟫_ℂ +
        (1/2:ℂ)*⟪V v,V u⟫_ℂ‖ ≤
      ξ^2 * (C^2*D*(1+D)+C*(C*D+M)) * N v * N u := by
  let U (s : ℝ) : E →L[ℂ] E := exp (s • (Complex.I • B))
  let K (s : ℝ × ℝ) := ⟪V (U (s.2-1) v), G.U (s.2-s.1) (V (U s.1 u))⟫_ℂ
  let Z := ⟪V v,V u⟫_ℂ
  let price := ξ^2 * (C^2*D*(1+D)+C*(C*D+M)) * N v * N u
  have hNv := hN v
  have hNu := hN u
  have hprice : 0 ≤ price := by dsimp only [price]; positivity
  have hU : Continuous U := continuous_exp_time (Complex.I • B)
  have hK : Continuous K :=
    (V.continuous.comp ((hU.comp (continuous_snd.sub continuous_const)).clm_apply
      continuous_const)).inner
      (G.continuous_joint.comp ((continuous_snd.sub continuous_fst).prodMk
        (V.continuous.comp ((hU.comp continuous_fst).clm_apply continuous_const))))
  have hInt : Integrable K mixedDuhamelMeasure :=
    hK.continuousOn.integrableOn_compact isCompact_mixedDuhamelTimes
  have hpoint (s : ℝ × ℝ) (hs : s ∈ mixedDuhamelTimes) : ‖K s - Z‖ ≤ price := by
    obtain ⟨h₀,h₁,h₂⟩ := hs
    have hl : |s.2-1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hr : |s.1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hm : |s.2-s.1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    let a := U (s.2-1) v
    let b := U s.1 u
    let W := G.U (s.2-s.1)
    have ha : N (a-v) ≤ D*N v := (hend _ hl v).1
    have hb : N (b-u) ≤ D*N u := (hend _ hr u).1
    have hb' : N b ≤ (1+D)*N u := (hend _ hr u).2
    have hAv : ‖V (a-v)‖ ≤ ξ*C*(D*N v) :=
      (hV _).trans (mul_le_mul_of_nonneg_left ha (by positivity))
    have hBu : ‖V (b-u)‖ ≤ ξ*C*(D*N u) :=
      (hV _).trans (mul_le_mul_of_nonneg_left hb (by positivity))
    have hB' : ‖V b‖ ≤ ξ*C*((1+D)*N u) :=
      (hV _).trans (mul_le_mul_of_nonneg_left hb' (by positivity))
    let F₁ := ⟪V (a-v), W (V b)⟫_ℂ
    let F₂ := ⟪V v, W (V (b-u))⟫_ℂ
    let F₃ := ⟪V v, W (V u) - V u⟫_ℂ
    have hF₁ : ‖F₁‖ ≤ (ξ*C*(D*N v)) * (ξ*C*((1+D)*N u)) := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [W.norm_map]
      exact mul_le_mul hAv hB' (norm_nonneg _) (by positivity)
    have hF₂ : ‖F₂‖ ≤ (ξ*C*N v) * (ξ*C*(D*N u)) := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [W.norm_map]
      exact mul_le_mul (hV v) hBu (norm_nonneg _) (by positivity)
    have hF₃ : ‖F₃‖ ≤ (ξ*C*N v) * (ξ*M*N u) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul (hV v) (hmid _ hm u)
        (norm_nonneg _) (by positivity))
    have he : K s - Z = F₁ + F₂ + F₃ := by
      change ⟪V a, W (V b)⟫_ℂ - ⟪V v, V u⟫_ℂ = _
      dsimp only [F₁,F₂,F₃]
      simp only [map_sub, inner_sub_left, inner_sub_right]
      abel
    rw [he]
    calc
      _ ≤ ‖F₁‖ + ‖F₂‖ + ‖F₃‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := (add_le_add (add_le_add hF₁ hF₂) hF₃).trans_eq (by dsimp only [price]; ring)
  have hdef : ⟪J v,G.U 1 (J u)⟫_ℂ - ⟪v,exp (Complex.I • B) u⟫_ℂ =
      -(∫ s, K s ∂mixedDuhamelMeasure) := by
    simpa only [one_smul, K, U] using subleading_two_crossing G B hB J V hD hO u v hu
  have hconst : (∫ _ : ℝ × ℝ, Z ∂mixedDuhamelMeasure) = (1/2:ℂ)*Z := by
    rw [integral_const, subleading_triangle_mass, Complex.real_smul]
    push_cast
    rfl
  change ‖_ + (1/2:ℂ)*Z‖ ≤ price
  rw [hdef, ← hconst, neg_add_eq_sub, norm_sub_rev, ← integral_sub hInt (integrable_const Z)]
  calc
    _ ≤ price * mixedDuhamelMeasure.real univ := by
      apply norm_integral_le_of_norm_le_const
      exact (ae_restrict_mem measurableSet_mixedDuhamelTimes).mono hpoint
    _ ≤ price := by
      rw [subleading_triangle_mass]
      exact mul_le_of_le_one_right hprice (by norm_num)

end QG.Scalar.Scattering
