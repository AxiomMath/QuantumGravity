import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornCosineLaw
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Disintegrate the two incident cosines on the rest sphere. Averaging
the second axis over its orbit around the first one gives the azimuth
without a coordinate seam. -/

noncomputable section
open MeasureTheory Set Function
open scoped InnerProductSpace ENNReal RealInnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel
open private poleCosine poleCosine_push poleCosine_measurable cosineDensity from
  QG.Scalar.Scattering.Trees.Recoil.MixedRestBornCosineLaw

private local instance : IsFiniteMeasure phaseTwo := ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩

private def polarAxis (X θ : ℝ) : Space3 :=
  WithLp.toLp 2 ![Real.sqrt (1-X^2)*Real.cos θ, Real.sqrt (1-X^2)*Real.sin θ, X]

private theorem polarAxis_norm {X : ℝ} (hX : |X| ≤ 1) (θ : ℝ) : ‖polarAxis X θ‖ = 1 := by
  have hx : 0 ≤ 1-X^2 := by nlinarith only [sq_abs X, abs_nonneg X, hX]
  rw [EuclideanSpace.norm_eq]
  simp only [polarAxis, Fin.sum_univ_three, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs]
  rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sq_sqrt hx,
    sub_add_cancel, Real.sqrt_one]

private theorem polarAxis_dot (v : Space3) : ⟪axis 2, v⟫_ℝ = v 2 := by
  simp [axis, EuclideanSpace.inner_single_left]

private theorem isometry_of_cosines (a b u v : Space3)
    (ha : ‖a‖ = ‖u‖) (hb : ‖b‖ = ‖v‖) (hc : ⟪a,b⟫_ℝ = ⟪u,v⟫_ℝ) :
    ∃ R : Space3 ≃ₗᵢ[ℝ] Space3, R a = u ∧ R b = v := by
  let U : Space3 ≃ₗᵢ[ℝ] Space3 := Submodule.reflection (ℝ ∙ (a-u))ᗮ
  let V : Space3 ≃ₗᵢ[ℝ] Space3 := Submodule.reflection (ℝ ∙ (U b-v))ᗮ
  have hU : U a = u := Submodule.reflection_sub ha
  have hV : V (U b) = v := Submodule.reflection_sub ((U.norm_map b).trans hb)
  have hfix : V u = u := by
    have hm : u ∈ (ℝ ∙ (U b-v))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right,
        ← hU, U.inner_map_map, hU, hc, sub_self]
    exact Submodule.reflection_mem_subspace_eq_self hm
  refine ⟨U.trans V, ?_, ?_⟩
  · rw [LinearIsometryEquiv.trans_apply, hU, hfix]
  · rw [LinearIsometryEquiv.trans_apply, hV]

private theorem polarAxis_pair (a b : Angle) (θ : ℝ) :
    let X := ⟪a.val,b.val⟫_ℝ
    ∃ R : Space3 ≃ₗᵢ[ℝ] Space3, R (axis 2) = a.val ∧ R (polarAxis X θ) = b.val := by
  intro X
  have hX : |X| ≤ 1 := by simpa [X] using abs_real_inner_le_norm a.val b.val
  apply isometry_of_cosines
  · simp [axis]
  · rw [polarAxis_norm hX]
    simp
  · rw [polarAxis_dot]
    rfl

private theorem polarAxis_projection (l : Angle) (X : ℝ) (hX : |X| ≤ 1) :
    ∃ φ : ℝ, ∀ θ : ℝ, ⟪polarAxis X θ, l.val⟫_ℝ =
      X * l.val 2 + Real.sqrt ((1-X^2)*(1-l.val 2^2)) * Real.cos (θ-φ) := by
  let w : ℂ := ⟨l.val 0,l.val 1⟩
  have hsum : (l.val 0)^2 + (l.val 1)^2 + (l.val 2)^2 = 1 := by
    have hn : ‖l.val‖^2 = 1 := by simp
    simpa only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using hn
  have hw : Real.sqrt (1-l.val 2^2) = ‖w‖ := by
    rw [← Real.sqrt_sq (norm_nonneg w), Complex.sq_norm, Complex.normSq_apply]
    exact congrArg Real.sqrt (by dsimp only [w]; nlinarith only [hsum])
  have hx : 0 ≤ 1-X^2 := by nlinarith only [sq_abs X, abs_nonneg X, hX]
  refine ⟨w.arg, fun θ => ?_⟩
  rw [Real.sqrt_mul hx, hw, Real.cos_sub]
  have h1 : ‖w‖ * Real.cos w.arg = l.val 0 := Complex.norm_mul_cos_arg w
  have h2 : ‖w‖ * Real.sin w.arg = l.val 1 := Complex.norm_mul_sin_arg w
  simp only [polarAxis, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  linear_combination -(Real.sqrt (1-X^2)*Real.cos θ)*h1 - (Real.sqrt (1-X^2)*Real.sin θ)*h2

private theorem polarAxis_mean (l : Angle) (X : ℝ) (hX : |X| ≤ 1) (f : ℝ → ℝ) :
    (∫ θ in (0:ℝ)..2*Real.pi, f ⟪polarAxis X θ, l.val⟫_ℝ) =
      ∫ θ in (0:ℝ)..2*Real.pi, f (X*l.val 2 +
        Real.sqrt ((1-X^2)*(1-l.val 2^2))*Real.cos θ) := by
  obtain ⟨φ,hφ⟩ := polarAxis_projection l X hX
  let g (θ : ℝ) := f (X*l.val 2 + Real.sqrt ((1-X^2)*(1-l.val 2^2))*Real.cos θ)
  have hg : Periodic g (2*Real.pi) := fun θ => by simp only [g, Real.cos_add_two_pi]
  simp_rw [hφ]
  change (∫ θ in (0:ℝ)..2*Real.pi, g (θ-φ)) = ∫ θ in (0:ℝ)..2*Real.pi, g θ
  rw [intervalIntegral.integral_comp_sub_right, show 2*Real.pi-φ = (0-φ)+2*Real.pi by ring,
    hg.intervalIntegral_add_eq _ 0, zero_add]

/-- Two-axis disintegration with the phase-space normalization in the
canonical pair kernel. A bound is needed only on actual directions. -/
theorem subleadingPolar (a b : Angle) (f : ℝ → ℝ → ℝ) (hf : Measurable (uncurry f))
    {C : ℝ} (hC : ∀ l : Angle, |f ⟪a.val,l.val⟫_ℝ ⟪b.val,l.val⟫_ℝ| ≤ C) :
    let X := ⟪a.val,b.val⟫_ℝ
    8 * Real.pi * (∫ l : Angle, f ⟪a.val,l.val⟫_ℝ ⟪b.val,l.val⟫_ℝ ∂phaseTwo) =
      (∫ z in (-1:ℝ)..1, (∫ θ in (0:ℝ)..2*Real.pi, f z
        (X*z+Real.sqrt ((1-X^2)*(1-z^2))*Real.cos θ))/(2*Real.pi))/2 := by
  intro X
  let g (l : Angle) := f ⟪a.val,l.val⟫_ℝ ⟪b.val,l.val⟫_ℝ
  let G (l : Angle) (θ : ℝ) := f (l.val 2) ⟪polarAxis X θ,l.val⟫_ℝ
  let A (z : ℝ) := (∫ θ in (0:ℝ)..2*Real.pi, f z
    (X*z+Real.sqrt ((1-X^2)*(1-z^2))*Real.cos θ))/(2*Real.pi)
  let μ := (volume : Measure ℝ).restrict (Ioc 0 (2*Real.pi))
  have hp : 0 < 2*Real.pi := by positivity
  have hX : |X| ≤ 1 := by simpa [X] using abs_real_inner_le_norm a.val b.val
  have he (θ : ℝ) : ∃ R : Space3 ≃ₗᵢ[ℝ] Space3, ∀ l : Angle,
      G l θ = g (angleIsometry R l) := by
    obtain ⟨R,h₁,h₂⟩ := polarAxis_pair a b θ
    refine ⟨R,fun l => ?_⟩
    change f (l.val 2) ⟪polarAxis X θ,l.val⟫_ℝ =
      f ⟪a.val,R l.val⟫_ℝ ⟪b.val,R l.val⟫_ℝ
    rw [← h₁, ← h₂, R.inner_map_map, R.inner_map_map, polarAxis_dot]
  have hg : Measurable g := hf.comp (show Measurable
      (fun l : Angle => (⟪a.val,l.val⟫_ℝ,⟪b.val,l.val⟫_ℝ)) by fun_prop)
  have hmean (θ : ℝ) : (∫ l, G l θ ∂phaseTwo) = ∫ l, g l ∂phaseTwo := by
    obtain ⟨R,hR⟩ := he θ
    have hpres := angleIsometry_measurePreserving R
    simp_rw [hR]
    rw [← integral_map hpres.measurable.aemeasurable hg.aestronglyMeasurable, hpres.map_eq]
  have hG : Measurable (uncurry G) := by
    have hcont : Continuous (polarAxis X) := by
      unfold polarAxis
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop
    exact hf.comp (show Measurable
      (fun v : Angle × ℝ => (v.1.val 2, ⟪polarAxis X v.2,v.1.val⟫_ℝ)) by fun_prop)
  have hInt : Integrable (uncurry G) (phaseTwo.prod μ) := by
    refine Integrable.of_bound hG.aestronglyMeasurable C (.of_forall fun v => ?_)
    obtain ⟨R,hR⟩ := he v.2
    rw [Real.norm_eq_abs, uncurry_apply_pair, hR]
    exact hC _
  have ha (l : Angle) : (∫ θ, G l θ ∂μ)/(2*Real.pi) = A (l.val 2) := by
    unfold A
    rw [← polarAxis_mean l X hX (f (l.val 2)), intervalIntegral.integral_of_le hp.le]
  have havg : (∫ l, A (l.val 2) ∂phaseTwo) = ∫ l, g l ∂phaseTwo := by
    simp_rw [← ha]
    rw [integral_div, integral_integral_swap hInt]
    simp_rw [hmean]
    rw [integral_const, smul_eq_mul, show μ.real univ = 2*Real.pi by
      simp [μ, Measure.real, Real.volume_Ioc, Real.pi_pos.le]]
    field_simp
  have hA : Measurable A := by
    let H (v : ℝ × ℝ) := f v.1 (X*v.1+Real.sqrt ((1-X^2)*(1-v.1^2))*Real.cos v.2)
    have hm : Measurable H := hf.comp (show Measurable (fun v : ℝ × ℝ =>
        (v.1,X*v.1+Real.sqrt ((1-X^2)*(1-v.1^2))*Real.cos v.2)) by fun_prop)
    simp only [A, intervalIntegral.integral_of_le hp.le]
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.div_const _
  let z : Angle := ⟨axis 2, by simp [axis]⟩
  have hmap := integral_map (μ := phaseTwo) (poleCosine_measurable z).aemeasurable
    (f := A) hA.aestronglyMeasurable
  rw [poleCosine_push, cosineDensity, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)] at hmap
  have hz (l : Angle) : poleCosine z l = l.val 2 := polarAxis_dot l.val
  simp_rw [hz] at hmap
  change 8 * Real.pi * (∫ l, g l ∂phaseTwo) = (∫ t in (-1:ℝ)..1, A t)/2
  rw [← hmap.trans havg]
  field_simp
  ring

end QG.Scalar.Scattering
