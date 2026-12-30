import QG.Scalar.Laboratory.Communication.Probes.ProfileScale
import QG.Scalar.Laboratory.Communication.Probes.ProfileIntegral

/-! The trilinear extension of a split average and its exact translation
law. The extra compact window disappears on every physical diagonal. -/

noncomputable section

open MeasureTheory Set SchwartzMap

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Fields Canonical.AppliedStress

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : ℝ → Test →ₗ[ℝ] Test →ₗ[ℝ] E)
    (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) (r : Space3)

private def outsideWeight (p : ℝ × Space3) : Test →ₗ[ℝ] ℝ where
  toFun u := timeBump R ρ p.1 *
    (profileWindow hρ r p.2 * (u (ρ⁻¹ • (p.2-r)) / ρ^3))
  map_add' := fun u v => by simp only [add_apply, add_div, mul_add]
  map_smul' := fun t u => by
    simp only [smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

private def profileKernel (p : ℝ × Space3) : Test →ₗ[ℝ] Test →ₗ[ℝ] Test →ₗ[ℝ] E :=
  let A := (profileBump n p.2).toLinearMap
  (outsideWeight R hρ r p).smulRight ((B p.1).compl₁₂ A A)

private theorem profileKernel_apply (p : ℝ × Space3) (u v w : Test) :
    profileKernel B R hρ n r p u v w =
      (timeBump R ρ p.1 *
        (profileWindow hρ r p.2 * (u (ρ⁻¹ • (p.2-r)) / ρ^3))) •
        B p.1 (profileBump n p.2 v) (profileBump n p.2 w) := rfl

variable (hc : Continuous (fun q : ℝ × Test × Test => B q.1 q.2.1 q.2.2))

include hc in
private theorem profileKernel_continuous :
    Continuous (fun q : (Test × Test × Test) × (ℝ × Space3) =>
      profileKernel B R hρ n r q.2 q.1.1 q.1.2.1 q.1.2.2) := by
  simp only [profileKernel_apply]
  have hs : Continuous (fun q : (Test × Test × Test) × (ℝ × Space3) => q.2.1) :=
    continuous_fst.comp continuous_snd
  have ha : Continuous (fun q : (Test × Test × Test) × (ℝ × Space3) => q.2.2) :=
    continuous_snd.comp continuous_snd
  have hu := ((labSplit_timeShape R hρ).1 0).continuous.comp hs
  refine Continuous.smul (hu.mul ?_) ?_
  · refine ((profileWindow hρ r).continuous.comp ha).mul ?_
    refine Continuous.div_const ?_ _
    exact profile_eval_continuous.comp
      (((ha.sub continuous_const).const_smul ρ⁻¹).prodMk
        (continuous_fst.comp continuous_fst))
  · exact hc.comp (hs.prodMk
      (((profileBump_continuous n).comp (ha.prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_fst)))).prodMk
      ((profileBump_continuous n).comp (ha.prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_fst))))))

include hρ hc in
/-- A common profile displacement z moves this cut's averaging centre
by (ρ + (n+1)⁻¹) z. This formula uses the original full product measure. -/
theorem profile_kernel [CompleteSpace E] :
    ∃ L : Test →ₗ[ℝ] Test →ₗ[ℝ] Test →ₗ[ℝ] E,
      Continuous (fun q : Test × Test × Test => L q.1 q.2.1 q.2.2) ∧
      ∀ P : Smoothing, P.f = R.f → ∀ z : Space3, ‖z‖ ≤ 1 →
        let u := compSubConstCLM ℝ z P.u
        L u u u = ∫ p : ℝ × Space3, (timeBump P ρ p.1 *
          centerBump P ρ (r + (ρ + (n+1:ℝ)⁻¹) • z) p.2) •
          B p.1 (labSplitBump P n p.2) (labSplitBump P n p.2) := by
  have ht : IsCompact (tsupport (timeBump R ρ)) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
      ((labSplit_timeShape R hρ).2.1.trans Ioo_subset_Icc_self)
  have hs := (profileWindow hρ r).hasCompactSupport
  have hz : ∀ p ∉ tsupport (timeBump R ρ) ×ˢ tsupport (profileWindow hρ r),
      ∀ u v w, profileKernel B R hρ n r p u v w = 0 := by
    intro p hp u v w
    rw [profileKernel_apply]
    by_cases ht' : p.1 ∈ tsupport (timeBump R ρ)
    · have hs' : p.2 ∉ tsupport (profileWindow hρ r) := fun h => hp ⟨ht',h⟩
      rw [image_eq_zero_of_notMem_tsupport hs', zero_mul, mul_zero, zero_smul]
    · rw [image_eq_zero_of_notMem_tsupport ht', zero_mul, zero_smul]
  obtain ⟨L, hL, hEq⟩ := profile_integral (profileKernel B R hρ n r)
    (profileKernel_continuous B R hρ n r hc) (ht.prod hs) hz
  refine ⟨L,hL,?_⟩
  intro P hP z hZ u
  rw [hEq]
  let δ := (n+1:ℝ)⁻¹
  let F := fun p : ℝ × Space3 => (timeBump P ρ p.1 *
    centerBump P ρ (r + (ρ+δ) • z) p.2) • B p.1 (labSplitBump P n p.2) (labSplitBump P n p.2)
  refine Eq.trans ?_ (integral_add_right_eq_self
    (μ := (volume : Measure ℝ).prod (volume : Measure Space3)) F ((0:ℝ),δ • z))
  apply integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only [F, u, Prod.fst_add, Prod.snd_add]
  rw [profileKernel_apply, profileBump_shift, profileWindow_shift P hρ r p.2 z hZ δ, add_zero,
    show timeBump P ρ = timeBump R ρ by
      funext s
      simp only [timeBump, hP]]

end QG.Scalar.Measurements.Laboratory
