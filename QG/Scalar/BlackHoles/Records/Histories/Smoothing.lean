import QG.ScalarModel.BlackHoles.Debit
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-! Smooth guide windows and the derivative of their cumulative flux profile. -/

noncomputable section

namespace QG.Scalar.Records

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven MeasureTheory

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀}
variable {L : Route t}

/-- Use the unit-radius bump with an exact plateau on the half-radius interval. -/
def routeSmooth (L : Route t) : Smooth L := by
  let bump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨bump, bump.neg, fun _ => bump.contDiff, fun _ => ⟨bump.nonneg, bump.le_one⟩, ?_, ?_⟩
  · intro v hv
    apply bump.one_of_mem_closedBall
    simpa [bump, Real.closedBall_eq_Icc, neg_div] using hv
  · rw [bump.tsupport_eq]
    simp [bump, Real.closedBall_eq_Icc]

private theorem continuous_Bplus {f : Wave} (hc : Continuous f) (hi : Integrable f) :
    Continuous (Bplus f) := by
  have hcis : Continuous cis := by
    unfold cis
    fun_prop
  have hnorm (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_I_mul_ofReal x
  unfold Bplus
  refine Continuous.div_const (continuous_of_dominated
    (bound := fun p => ‖f p‖) ?_ ?_ hi.norm ?_) _
  · intro x
    exact ((hcis.comp (by fun_prop)).mul hc).aestronglyMeasurable
  · intro x
    exact ae_of_all _ fun p => by simp only [norm_mul, hnorm, one_mul, le_rfl]
  · exact ae_of_all _ fun p => (hcis.comp (by fun_prop)).mul continuous_const

theorem guide_support {E : Type} [Zero E] {f : ℝ → E}
    {W q : ℝ} (hW : 0 < W) (hg : ∀ p, L.g (W * (p - q)) = 0 → f p = 0) :
    HasCompactSupport f := by
  have hsupport : tsupport f ⊆ Set.Icc (q - 1 / W) (q + 1 / W) := by
    apply closure_minimal _ isClosed_Icc
    intro p hp
    have hg_ne : L.g (W * (p - q)) ≠ 0 := fun hz => hp (hg p hz)
    obtain ⟨hl, hu⟩ := L.guide.2.2.2 (subset_closure hg_ne)
    have hleft : -(1 / W) < p - q := by
      rw [← neg_div, div_lt_iff₀ hW]
      simpa only [mul_comm] using hl
    have hright : p - q < 1 / W := by
      rw [lt_div_iff₀ hW]
      simpa only [mul_comm] using hu
    exact ⟨by linarith, by linarith⟩
  exact isCompact_Icc.of_isClosed_subset isClosed_closure hsupport

/-- The compactly supported guide amplitude has a continuous Fourier integral. -/
theorem continuous_guideKernel (L : Route t) (l : t.Port) (hR : 0 < R) :
    Continuous (guideKernel L l) := by
  let W := guideWidth d R
  let f : Wave := fun p => ((Real.sqrt (p / price t l) * Real.sqrt W * L.g (W * (p - price t l))) : ℂ)
  have hW : 0 < W := Real.rpow_pos_of_pos hR _
  have hg : Continuous L.g := (L.guide.1 0).continuous
  have hf : Continuous f := by
    unfold f
    fun_prop
  have hcompact : HasCompactSupport f :=
    guide_support (L := L) (q := price t l) hW (fun p hz => by simp [f,hz])
  change Continuous (fun v => ‖Bplus f (-v)‖ ^ 2)
  exact ((continuous_Bplus hf (hf.integrable_of_hasCompactSupport hcompact)).comp
    continuous_neg).norm.pow 2

/-- The unnormalized guide kernel after applying the time window. -/
def windowedGuide (a : Smooth L) (l : t.Port) (v : ℝ) : ℝ :=
  guideKernel L l v * a.χ (v / Lw d R)

theorem windowedGuide_continuous (a : Smooth L) (l : t.Port) (hR : 0 < R) :
    Continuous (windowedGuide a l) :=
  (continuous_guideKernel L l hR).mul ((a.edges.2.1 0).continuous.comp
    (continuous_id.div_const _))

theorem windowedGuide_tsupport (a : Smooth L) (l : t.Port) (hR : 0 < R) :
    tsupport (windowedGuide a l) ⊆ Set.Icc (-Lw d R) (Lw d R) := by
  have hwidth : 0 < Lw d R := Real.rpow_pos_of_pos hR _
  have hscaled : Continuous (fun v : ℝ => v / Lw d R) := continuous_id.div_const _
  intro v hv
  have hvχ : v / Lw d R ∈ tsupport a.χ :=
    tsupport_comp_subset_preimage (f := fun v : ℝ => v / Lw d R) a.χ hscaled
      (tsupport_mul_subset_right hv)
  obtain ⟨hl, hu⟩ := a.edges.2.2.2.2 hvχ
  exact ⟨by simpa only [neg_one_mul] using (le_div_iff₀ hwidth).mp hl,
    by simpa only [one_mul] using (div_le_iff₀ hwidth).mp hu⟩

theorem windowedGuide_integrable (a : Smooth L) (l : t.Port) (hR : 0 < R) :
    Integrable (windowedGuide a l) :=
  (windowedGuide_continuous a l hR).integrable_of_hasCompactSupport
    (isCompact_Icc.of_isClosed_subset isClosed_closure (windowedGuide_tsupport a l hR))

private theorem hasDerivAt_integral_Iic {f : ℝ → ℝ} (hf : Integrable f)
    (hc : Continuous f) (x : ℝ) :
    HasDerivAt (fun u => ∫ s in Set.Iic u, f s) (f x) x := by
  have heq : (fun u => ∫ s in Set.Iic u, f s) =
      fun u => (∫ s in Set.Iic (0 : ℝ), f s) + ∫ s in (0 : ℝ)..u, f s := by
    funext u
    rw [← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]
    ring
  rw [heq]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add _

/-- Differentiate the normalized windowed guide integral at the retarded time. -/
theorem windowedGuide_hasDerivAt_cumulative (a : Smooth L) (l : t.Port) (hR : 0 < R)
    (u : ℝ) :
    HasDerivAt
      (fun v => (∫ s in Set.Iic (v - retTime t l), windowedGuide a l s) /
        (∫ s, windowedGuide a l s))
      (windowedGuide a l (u - retTime t l) / (∫ s, windowedGuide a l s)) u := by
  have hshift : HasDerivAt (fun v : ℝ => v - retTime t l) 1 u :=
    (hasDerivAt_id u).sub_const _
  have hcumulative := hasDerivAt_integral_Iic (windowedGuide_integrable a l hR)
    (windowedGuide_continuous a l hR) (u - retTime t l)
  simpa only [Function.comp_def, mul_one] using
    ((hcumulative.comp u hshift).div_const (∫ s, windowedGuide a l s))

end QG.Scalar.Records
