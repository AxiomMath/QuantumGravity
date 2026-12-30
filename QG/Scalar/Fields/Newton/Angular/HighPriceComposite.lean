import QG.Scalar.Fields.Newton.Readings.HighPhaseComposite
import QG.Scalar.Fields.Newton.Readings.HighPhasePrice

/-! Fixed-scale phase prices pass through finite smooth scalar compositions. -/

noncomputable section

open Set
open scoped BigOperators ContDiff

namespace QG.Scalar.Fields

open QG.Scalar.Laboratory Scattering Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- Bounded input scalars put the outer derivatives in a fixed compact ball.
The strong gradient price is estimated term by term, while the low slope
uses the operator norm for the supremum norm on the scalar coordinates. -/
theorem HighPhasePrice.comp {Z : Set E} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) {f : ι → E → ℝ}
    (hf : ∀ i, HighPhasePrice Z (f i)) :
    HighPhasePrice Z (fun z => g (fun i => f i z)) := by
  have hp (i : ι) : NewtonKernelPair (f i) := (hf i).1
  have hs (i : ι) : ContDiff ℝ ∞ (newtonGradient (f i)) := (hf i).2.1
  have hSmooth (i : ι) : ContDiff ℝ ∞ (f i) := by
    apply contDiff_infty_iff_fderiv.mpr
    refine ⟨fun z => (hp i z).differentiableAt, ?_⟩
    rw [show fderiv ℝ (f i) = fun z => trialWeakPhasePair (newtonGradient (f i) z) from
      funext fun z => (hp i z).fderiv]
    exact trialWeakPhasePair.contDiff.comp (hs i)
  have hgDiff := hg.differentiable (by simp)
  have hComposite := high_phase_composite hp hgDiff
  choose c hc hBound hLow using (fun i => (hf i).2.2)
  let C := ∑ i, c i
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => hc i
  have hLeC (i : ι) : c i ≤ C := Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ i)
  let X (z : E) : ι → ℝ := fun i => f i z
  have hXBound (z : E) (hz : z ∈ Z) : ‖X z‖ ≤ C :=
    (pi_norm_le_iff_of_nonneg hC).mpr fun i => by
      rw [Real.norm_eq_abs]
      exact (hBound i z hz).1.trans (hLeC i)
  let dg := fderiv ℝ g
  let ddg := fderiv ℝ dg
  have hdg : ContDiff ℝ ∞ dg := hg.fderiv_right (by simp)
  have hddg : ContDiff ℝ ∞ ddg := hdg.fderiv_right (by simp)
  have hCompact : IsCompact (Metric.closedBall (0 : ι → ℝ) C) := isCompact_closedBall _ _
  have hOuterNorm : Continuous (fun x : ι → ℝ => ‖g x‖ + ‖dg x‖ + ‖ddg x‖) :=
    (hg.continuous.norm.add hdg.continuous.norm).add (Continuous.norm (f := ddg) hddg.continuous)
  obtain ⟨K₀, hK₀⟩ := hCompact.bddAbove_image hOuterNorm.continuousOn
  let K := max 0 K₀
  have hK : 0 ≤ K := le_max_left _ _
  have hOuter (x : ι → ℝ) (hx : ‖x‖ ≤ C) : ‖g x‖ ≤ K ∧ ‖dg x‖ ≤ K ∧ ‖ddg x‖ ≤ K := by
    have hTotal : ‖g x‖ + ‖dg x‖ + ‖ddg x‖ ≤ K :=
      (hK₀ (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hx))).trans (le_max_right _ _)
    exact ⟨by linarith [norm_nonneg (dg x), norm_nonneg (ddg x)],
      by linarith [norm_nonneg (g x), norm_nonneg (ddg x)],
      by linarith [norm_nonneg (g x), norm_nonneg (dg x)]⟩
  let D (z : E) : E →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun i => trialWeakPhasePair (newtonGradient (f i) z)
  have hD (z : E) : HasFDerivAt X (D z) z := hasFDerivAt_pi.mpr (fun i => hp i z)
  let J := ‖trialWeakPhasePair‖ * C
  have hJ : 0 ≤ J := mul_nonneg (norm_nonneg trialWeakPhasePair) hC
  have hDBound (z : E) (hz : z ∈ Z) : ‖D z‖ ≤ J :=
    ContinuousLinearMap.norm_pi_le_of_le (fun i =>
      trialWeakPhasePair.le_of_opNorm_le_of_le le_rfl ((hBound i z hz).2.1.trans (hLeC i))) hJ
  let e (i : ι) : ι → ℝ := Pi.single i 1
  have he (i : ι) : ‖e i‖ = 1 := by simp [e, Pi.norm_single]
  let a (i : ι) (z : E) : ℝ := dg (X z) (e i)
  have ha (i : ι) (z : E) :
      HasFDerivAt (a i) (((ddg (X z)).comp (D z)).flip (e i)) z := by
    have h := ((hdg.differentiable (by simp) (X z)).hasFDerivAt.comp z (hD z)).clm_apply
      (hasFDerivAt_const (e i) z)
    simpa only [a, ddg, Function.comp_apply, ContinuousLinearMap.comp_zero, zero_add] using! h
  have haBound (i : ι) (z : E) (hz : z ∈ Z) : ‖a i z‖ ≤ K := by
    have h := (dg (X z)).le_opNorm (e i)
    rw [he, mul_one] at h
    exact h.trans (hOuter (X z) (hXBound z hz)).2.1
  let term (i : ι) (z : E) : E := a i z • newtonGradient (f i) z
  have hTerm (i : ι) (z : E) :
      HasFDerivAt (term i) (a i z • fderiv ℝ (newtonGradient (f i)) z +
        (((ddg (X z)).comp (D z)).flip (e i)).smulRight (newtonGradient (f i) z)) z :=
    (ha i z).smul (((hs i).differentiable (by simp) z).hasFDerivAt)
  let P := K * C
  let Q := P + K * J * C
  have hP : 0 ≤ P := mul_nonneg hK hC
  have hQ : 0 ≤ Q := add_nonneg hP (mul_nonneg (mul_nonneg hK hJ) hC)
  have hTermBound (i : ι) (z : E) (hz : z ∈ Z) : ‖term i z‖ ≤ P := by
    change ‖a i z • newtonGradient (f i) z‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul (haBound i z hz) ((hBound i z hz).2.1.trans (hLeC i)) (norm_nonneg _) hK
  have hTermDerivativeBound (i : ι) (z : E) (hz : z ∈ Z) : ‖fderiv ℝ (term i) z‖ ≤ Q := by
    apply ContinuousLinearMap.opNorm_le_bound _ hQ
    intro v
    rw [(hTerm i z).fderiv, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply]
    have hFirst : ‖a i z • fderiv ℝ (newtonGradient (f i)) z v‖ ≤ P * ‖v‖ := by
      rw [norm_smul, mul_assoc]
      exact mul_le_mul (haBound i z hz)
        ((fderiv ℝ (newtonGradient (f i)) z).le_of_opNorm_le ((hBound i z hz).2.2.trans (hLeC i)) v)
        (norm_nonneg _) hK
    have hSecond : ‖ddg (X z) (D z v) (e i)‖ ≤ K * (J * ‖v‖) := by
      calc
        _ ≤ ‖ddg (X z) (D z v)‖ * ‖e i‖ := (ddg (X z) (D z v)).le_opNorm _
        _ = ‖ddg (X z) (D z v)‖ := by rw [he, mul_one]
        _ ≤ ‖ddg (X z)‖ * ‖D z v‖ := (ddg (X z)).le_opNorm _
        _ ≤ _ := mul_le_mul (hOuter (X z) (hXBound z hz)).2.2
          ((D z).le_of_opNorm_le (hDBound z hz) v) (norm_nonneg _) hK
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul] at hFirst ⊢
    refine (add_le_add hFirst
      (mul_le_mul hSecond ((hBound i z hz).2.1.trans (hLeC i)) (norm_nonneg _)
        (mul_nonneg hK (mul_nonneg hJ (norm_nonneg _))))).trans_eq ?_
    dsimp only [Q]
    ring
  let M := max K (max P ((Fintype.card ι : ℝ) * (P + Q)))
  have hMK : K ≤ M := le_max_left _ _
  have hMP : P ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMSum : (Fintype.card ι : ℝ) * (P + Q) ≤ M :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hSumBound {F : Type} [SeminormedAddCommGroup F] (t : ι → F) (ht : ∀ i, ‖t i‖ ≤ P + Q) :
      ‖∑ i, t i‖ ≤ M := (norm_sum_le _ _).trans
    ((Finset.sum_le_sum fun i _ => ht i).trans
      (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hMSum))
  have hGradEq : newtonGradient (fun z => g (X z)) = fun z => ∑ i, term i z :=
    funext hComposite.2
  refine ⟨hComposite.1, high_phase_composite_gradient_smooth hp hg hSmooth hs, M, hK.trans hMK, ?_, ?_⟩
  · intro z hz
    change |g (X z)| ≤ M ∧ ‖newtonGradient (fun z => g (X z)) z‖ ≤ M ∧
      ‖fderiv ℝ (newtonGradient (fun z => g (X z))) z‖ ≤ M
    rw [← Real.norm_eq_abs, hGradEq]
    refine ⟨(hOuter (X z) (hXBound z hz)).1.trans hMK, ?_, ?_⟩
    · exact hSumBound (fun i => term i z) fun i =>
        (hTermBound i z hz).trans (le_add_of_nonneg_right hQ)
    · rw [fderiv_fun_sum fun i _ => (hTerm i z).differentiableAt]
      exact hSumBound (fun i => fderiv ℝ (term i) z) fun i =>
        (hTermDerivativeBound i z hz).trans (le_add_of_nonneg_left hP)
  · intro u hu y v hy hyW hv hSupport hz
    have hPrice := newton_low_price_nonneg u y v
    have hCommon (i : ι) :=
      (hLow i hu hy hyW hv hSupport hz).mono (mul_le_mul_of_nonneg_right (hLeC i) hPrice)
    have h := high_phase_low_comp (mul_nonneg hC hPrice) hCommon (hgDiff (X (newtonPoint y)))
    refine h.mono ?_
    have hDg := (hOuter (X (newtonPoint y)) (hXBound (newtonPoint y) hz)).2.1
    calc
      _ ≤ K * (C * newtonLowPrice u y v) := mul_le_mul_of_nonneg_right hDg (mul_nonneg hC hPrice)
      _ = P * newtonLowPrice u y v := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hMP hPrice

end QG.Scalar.Fields
