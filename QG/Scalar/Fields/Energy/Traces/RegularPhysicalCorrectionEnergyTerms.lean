import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceCutoff
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The two cutoff terms of the local energy correction. -/

noncomputable section

open ContinuousLinearMap
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Fields

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem second_deriv_eq (f : ℝ → ℝ) : iteratedDeriv 2 f = deriv (deriv f) :=
  (iteratedDeriv_succ (n := 1)).trans (congrArg deriv (iteratedDeriv_one (f := f)))

/-- The signed correction retains the two energy cutoff terms after
contracting the translated fitted Hessian against the shear covariance. -/
def regularPhysicalCorrectionEnergyTerms (χ : ℝ → ℝ) (F e : E → ℝ)
    (W : E →L[ℝ] E) (v : E) : ℝ :=
  ((deriv χ (e v))^2 + χ (e v) * iteratedDeriv 2 χ (e v)) *
      F v * ‖W v‖^2 +
    (χ (e v) * deriv χ (e v)) * fderiv ℝ F v (W v)

/-- Both cutoff terms in the correction use derivatives of the same
half-square of the active-energy cutoff. -/
theorem regularPhysicalCorrectionEnergyTerms_eq_halfSquare
    (χ : ℝ → ℝ) (F e : E → ℝ) (W : E →L[ℝ] E) (v : E)
    (hχ : ContDiff ℝ 2 χ) :
    let a (t : ℝ) := χ t ^ 2 / 2
    regularPhysicalCorrectionEnergyTerms χ F e W v =
      iteratedDeriv 2 a (e v) * F v * ‖W v‖^2 +
        deriv a (e v) * fderiv ℝ F v (W v) := by
  intro a
  have h' (t : ℝ) : HasDerivAt χ (deriv χ t) t :=
    (hχ.differentiable (by decide) t).hasDerivAt
  have hA (t : ℝ) : deriv a t = χ t * deriv χ t := by
    have h := (((h' t).mul (h' t)).div_const 2).deriv
    change deriv (fun x => χ x * χ x / 2) t = _ at h
    simpa only [a, pow_two] using h.trans (by ring)
  have hDχ : Differentiable ℝ (deriv χ) := by
    rw [← iteratedDeriv_one (f := χ)]
    exact hχ.differentiable_iteratedDeriv 1 (by decide)
  have hA₂ (t : ℝ) : iteratedDeriv 2 a t = (deriv χ t)^2 + χ t * iteratedDeriv 2 χ t := by
    rw [second_deriv_eq a, second_deriv_eq χ, show deriv a = (fun u => χ u * deriv χ u) from funext hA]
    have hd := ((h' t).mul (hDχ t).hasDerivAt).deriv
    change deriv (fun u => χ u * deriv χ u) t = _ at hd
    rw [hd]
    ring
  rw [regularPhysicalCorrectionEnergyTerms, hA₂, hA]

/-- The same physical cutoff, energy and multiplier give a twice
differentiable correction on the high-band energy chart. -/
theorem regularPhysicalCorrectionEnergyTerms_contDiff
    (χ : ℝ → ℝ) (F e : E → ℝ) (W : E →L[ℝ] E)
    (hχ : ContDiff ℝ 4 χ) (hF : ContDiff ℝ 3 F) (he : ContDiff ℝ 2 e) :
    ContDiff ℝ 2 (regularPhysicalCorrectionEnergyTerms χ F e W) := by
  have hχ₀ : ContDiff ℝ 2 (χ ∘ e) := (hχ.of_le (by decide)).comp he
  have hχd : ContDiff ℝ 3 (deriv χ) := ContDiff.deriv' hχ
  have hχ₁ : ContDiff ℝ 2 (deriv χ ∘ e) := (hχd.of_le (by decide)).comp he
  have hχ₂ : ContDiff ℝ 2 (iteratedDeriv 2 χ ∘ e) := by
    rw [second_deriv_eq χ]
    exact (ContDiff.deriv' (n := 2) hχd).comp he
  have hF₂ : ContDiff ℝ 2 F := hF.of_le (by decide)
  have hD : ContDiff ℝ 2 (fderiv ℝ F) := hF.fderiv_right (by decide)
  have hW : ContDiff ℝ 2 W := W.contDiff
  exact (((hχ₁.pow 2).add (hχ₀.mul hχ₂)).mul hF₂ |>.mul (hW.norm_sq ℝ)).add
    ((hχ₀.mul hχ₁).mul (hD.clm_apply hW))

/-- The undifferentiated cutoff contribution has a polynomial price in
the same energy ball. The two spectral multiplier factors are retained
on their respective terms. -/
theorem regularPhysicalCorrectionEnergyTerms_abs_le
    (χ : ℝ → ℝ) (F e : E → ℝ) (W : E →L[ℝ] E) (v : E) :
    |regularPhysicalCorrectionEnergyTerms χ F e W v| ≤
      ((|deriv χ (e v)|)^2 + |χ (e v)| * |iteratedDeriv 2 χ (e v)|) *
        |F v| * (‖W‖ * ‖v‖)^2 +
      (|χ (e v)| * |deriv χ (e v)|) * (‖fderiv ℝ F v‖ * (‖W‖ * ‖v‖)) := by
  unfold regularPhysicalCorrectionEnergyTerms
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul, abs_pow, abs_norm]
  refine add_le_add ?_ ?_
  · apply mul_le_mul
    · apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact (abs_add_le _ _).trans_eq (by rw [abs_pow, abs_mul])
    · exact pow_le_pow_left₀ (norm_nonneg _) (W.le_opNorm v) 2
    · positivity
    · positivity
  · rw [← Real.norm_eq_abs (fderiv ℝ F v (W v))]
    exact mul_le_mul_of_nonneg_left (((fderiv ℝ F v).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (W.le_opNorm v) (norm_nonneg _))) (by positivity)


private theorem correction_fderiv_mul_bound {f g : E → ℝ} (v : E)
    (hf : DifferentiableAt ℝ f v) (hg : DifferentiableAt ℝ g v) :
    ‖fderiv ℝ (fun z => f z * g z) v‖ ≤
      |f v| * ‖fderiv ℝ g v‖ + |g v| * ‖fderiv ℝ f v‖ := by
  change ‖fderiv ℝ (f * g) v‖ ≤ _
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simpa only [norm_smul, Real.norm_eq_abs, add_comm] using
    norm_add_le (f v • fderiv ℝ g v) (g v • fderiv ℝ f v)

/-- The amplitude derivative of the two energy cutoff terms retains the
same two multiplier legs, with at most one differentiated leg per term. -/
theorem regularPhysicalCorrectionEnergyTerms_fderiv_le
    (χ : ℝ → ℝ) (F e : E → ℝ) (W : E →L[ℝ] E) (v : E)
    (hχ : ContDiff ℝ 3 χ) (hF : ContDiff ℝ 2 F) (he : DifferentiableAt ℝ e v) :
    let a := fun t : ℝ => χ t ^ 2 / 2
    let a₁ := deriv a ∘ e
    let a₂ := iteratedDeriv 2 a ∘ e
    let D := fderiv ℝ F v
    let H := fderiv ℝ (fderiv ℝ F) v
    let w := ‖W v‖
    ‖fderiv ℝ (regularPhysicalCorrectionEnergyTerms χ F e W) v‖ ≤
      |a₂ v| * (|F v| * (2 * w * ‖W‖) + w ^ 2 * ‖D‖) +
        (|F v| * w ^ 2) * ‖fderiv ℝ a₂ v‖ +
        (|a₁ v| * (‖D‖ * ‖W‖ + ‖H‖ * w) + (‖D‖ * w) * ‖fderiv ℝ a₁ v‖) := by
  intro a a₁ a₂ D H w
  have ha : ContDiff ℝ 3 a := (hχ.pow 2).div_const 2
  have ha' : ContDiff ℝ 2 (deriv a) := ContDiff.deriv' ha
  have ha'' : ContDiff ℝ 1 (iteratedDeriv 2 a) := by
    rw [second_deriv_eq]
    exact ContDiff.deriv' ha'
  have h₁ : DifferentiableAt ℝ a₁ v :=
    ((ha'.differentiable (by decide)) (e v)).comp v he
  have h₂ : DifferentiableAt ℝ a₂ v :=
    ((ha''.differentiable (by decide)) (e v)).comp v he
  have hF' := (hF.differentiable (by decide)) v
  have hH : DifferentiableAt ℝ (fderiv ℝ F) v :=
    ((hF.fderiv_right (m := 1) (by decide)).differentiable (by decide)) v
  let G (u : E) := ‖W u‖ ^ 2
  let K (u : E) := fderiv ℝ F u (W u)
  have hG : HasFDerivAt G ((2 : ℝ) • (innerSL ℝ (W v)).comp W) v := by
    simpa only [ContinuousLinearMap.smul_comp, two_smul] using W.hasFDerivAt.norm_sq (x := v)
  have hK : HasFDerivAt K (D.comp W + H.flip (W v)) v :=
    hH.hasFDerivAt.clm_apply W.hasFDerivAt
  have hGp : ‖fderiv ℝ G v‖ ≤ 2 * w * ‖W‖ := by
    rw [hG.fderiv, norm_smul, Real.norm_ofNat, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((opNorm_comp_le _ _).trans_eq (by rw [innerSL_apply_norm]))
      (by norm_num)
  have hKp : ‖fderiv ℝ K v‖ ≤ ‖D‖ * ‖W‖ + ‖H‖ * w := by
    rw [hK.fderiv]
    exact (norm_add_le _ _).trans (add_le_add (opNorm_comp_le _ _)
      (by simpa only [opNorm_flip] using (H.flip.le_opNorm (W v))))
  have hK₀ : |K v| ≤ ‖D‖ * w := by
    rw [← Real.norm_eq_abs]
    exact D.le_opNorm (W v)
  have heq : regularPhysicalCorrectionEnergyTerms χ F e W =
      fun u => a₂ u * (F u * G u) + a₁ u * K u := by
    funext u
    exact (regularPhysicalCorrectionEnergyTerms_eq_halfSquare χ F e W u
      (hχ.of_le (by decide))).trans (by dsimp only [a₁, a₂, Function.comp_apply, G, K]; ring)
  have hL := (h₂.mul (hF'.mul hG.differentiableAt)).hasFDerivAt
  have hR := (h₁.mul hK.differentiableAt).hasFDerivAt
  rw [heq]
  change ‖fderiv ℝ (a₂ * (F * G) + a₁ * K) v‖ ≤ _
  rw [(hL.add hR).fderiv]
  refine (norm_add_le _ _).trans (add_le_add
    ((correction_fderiv_mul_bound v h₂ (hF'.mul hG.differentiableAt)).trans ?_)
    ((correction_fderiv_mul_bound v h₁ hK.differentiableAt).trans ?_))
  · change |a₂ v| * ‖fderiv ℝ (F * G) v‖ + |F v * w ^ 2| * ‖fderiv ℝ a₂ v‖ ≤ _
    rw [abs_mul, abs_of_nonneg (sq_nonneg w)]
    refine add_le_add_left (mul_le_mul_of_nonneg_left
      ((correction_fderiv_mul_bound v hF' hG.differentiableAt).trans ?_) (abs_nonneg _)) _
    change |F v| * ‖fderiv ℝ G v‖ + |w ^ 2| * ‖D‖ ≤ _
    rw [abs_of_nonneg (sq_nonneg w)]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hGp (abs_nonneg _)) _
  · exact add_le_add (mul_le_mul_of_nonneg_left hKp (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hK₀ (norm_nonneg _))

end QG.Scalar.Fields
