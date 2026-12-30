import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornCosineLaw
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The Feynman parameter identity for two shifted angular poles. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Interval

namespace QG.Scalar.Scattering

open ScalarModel
open private poleCosine poleCosine_measurable cosineDensity poleCosine_push
  from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornCosineLaw

private local instance : IsFiniteMeasure phaseTwo :=
  ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩

private theorem subleadingFeynman_affine {c d a b : ℝ}
    (h : ∀ t ∈ uIcc a b, c + d*t ≠ 0) :
    (∫ t in a..b, ((c + d*t)^2)⁻¹) = (b-a) / ((c+d*a)*(c+d*b)) := by
  -- This primitive also works when the affine function is constant.
  let P (t : ℝ) := (t-a) / ((c+d*a)*(c+d*t))
  have ha := h a left_mem_uIcc
  have hd : ∀ t ∈ uIcc a b, HasDerivAt P (((c+d*t)^2)⁻¹) t := by
    intro t ht
    have hId : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    have hD : HasDerivAt (fun x => c+d*x) d t := by
      simpa only [mul_one] using (hId.const_mul d).const_add c
    have hVal :
        (1*((c+d*a)*(c+d*t)) - (t-a)*((c+d*a)*d)) / ((c+d*a)*(c+d*t))^2 =
          ((c+d*t)^2)⁻¹ := by
      field_simp [ha, h t ht]
      ring
    have hRaw := (hId.sub_const a).div (hD.const_mul (c+d*a)) (mul_ne_zero ha (h t ht))
    rwa [hVal] at hRaw
  have hc : Continuous (fun t => c + d*t) := by fun_prop
  have hi : ContinuousOn (fun t => ((c + d*t)^2)⁻¹) (uIcc a b) :=
    (hc.continuousOn.pow 2).inv₀ (fun t ht => pow_ne_zero _ (h t ht))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi.intervalIntegrable]
  simp only [P, sub_self, zero_div, sub_zero]

private theorem subleadingFeynman_norm (a : Angle) : ‖a.val‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using a.property

private theorem subleadingFeynman_interpolation_ge {E : ℝ} {A B u : ℝ}
    (hA : E ≤ A) (hB : E ≤ B) (hu : u ∈ Icc (0 : ℝ) 1) :
    E ≤ u*A + (1-u)*B := calc
  E = u*E + (1-u)*E := by ring
  _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hA hu.1)
    (mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hu.2))

private theorem subleadingFeynman_interpolation {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (A*B)⁻¹ = ∫ u in (0 : ℝ)..1, ((u*A + (1-u)*B)^2)⁻¹ := by
  have hEq (u : ℝ) : u*A + (1-u)*B = B + (A-B)*u := by ring
  have h : ∀ u ∈ uIcc (0 : ℝ) 1, B+(A-B)*u ≠ 0 := by
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    rw [← hEq]
    exact ((lt_min hA hB).trans_le
      (subleadingFeynman_interpolation_ge (min_le_left A B) (min_le_right A B) hu)).ne'
  simp_rw [hEq]
  rw [subleadingFeynman_affine h, show (B+(A-B)*0)*(B+(A-B)*1) = A*B by ring]
  simp only [sub_zero, one_div]

private theorem subleadingFeynman_sphere {ε : ℝ} (hε : 0 < ε) (w : Space3) (hw : ‖w‖ ≤ 1) :
    8 * Real.pi * (∫ l : Angle, (((1 - ⟪w,l.val⟫_ℝ)/2+ε)^2)⁻¹ ∂phaseTwo) =
      (((1/2+ε)^2) - ‖w‖^2/4)⁻¹ := by
  by_cases hw₀ : w = 0
  · subst w
    simp only [inner_zero_left, sub_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_div, integral_const, smul_eq_mul, phaseTwo_real_univ_eq]
    field_simp [Real.pi_ne_zero, show (1/2+ε : ℝ) ≠ 0 by positivity]
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw₀
  let a : Angle := ⟨‖w‖⁻¹ • w, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)), inv_mul_cancel₀ hn]⟩
  have ha : ‖w‖ • a.val = w := by
    change ‖w‖ • (‖w‖⁻¹ • w) = w
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  let G (t : ℝ) := (((1-‖w‖*t)/2+ε)^2)⁻¹
  have hGm : Measurable G := by
    unfold G
    fun_prop
  have hMap := integral_map (μ := phaseTwo) (poleCosine_measurable a).aemeasurable
    (f := G) hGm.aestronglyMeasurable
  rw [poleCosine_push, cosineDensity, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (16 * Real.pi))] at hMap
  have hPull :
      (∫ l : Angle, (((1 - ⟪w,l.val⟫_ℝ)/2+ε)^2)⁻¹ ∂phaseTwo) =
        (1 / (16 * Real.pi)) * ∫ t in Ioo (-1 : ℝ) 1, G t := by
    refine (integral_congr_ae (.of_forall fun l => ?_)).trans hMap.symm
    have he : ⟪w,l.val⟫_ℝ = ‖w‖ * poleCosine a l := by
      exact (congrArg (fun v : Space3 => ⟪v,l.val⟫_ℝ) ha.symm).trans
        (real_inner_smul_left _ _ _)
    simp only [G, he]
  have hEq (t : ℝ) : G t = (((1/2+ε)+(-‖w‖/2)*t)^2)⁻¹ := by
    dsimp only [G]
    congr 2
    ring
  have hDen : ∀ t ∈ uIcc (-1 : ℝ) 1, (1/2+ε)+(-‖w‖/2)*t ≠ 0 := by
    intro t ht
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have hh := mul_le_of_le_one_right (norm_nonneg w) ht.2
    linarith
  have hSphere :
      (∫ t in Ioo (-1 : ℝ) 1, G t) =
        2 / (((1/2+ε)^2) - ‖w‖^2/4) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
      (by norm_num : (-1 : ℝ) ≤ 1)]
    simp_rw [hEq]
    rw [subleadingFeynman_affine hDen]
    congr 1 <;> ring
  rw [hPull, hSphere]
  have hπ : 8 * Real.pi * (1 / (16 * Real.pi)) = 1/2 := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [← mul_assoc, hπ, div_eq_mul_inv (2 : ℝ), ← mul_assoc]
  norm_num

/-- The product of the two regularized angular poles equals the integral over
their affine interpolation after normalizing the sphere by its total mass. -/
theorem subleadingFeynman (a b : Angle) {ε : ℝ} (hε : 0 < ε) :
    let r := (1 - ⟪a.val,b.val⟫_ℝ)/2
    8 * Real.pi * (∫ l : Angle,
      (((1-⟪a.val,l.val⟫_ℝ)/2+ε) * ((1-⟪b.val,l.val⟫_ℝ)/2+ε))⁻¹ ∂phaseTwo) =
    ∫ u in (0 : ℝ)..1, (ε*(1+ε)+u*(1-u)*r)⁻¹ := by
  intro r
  let A (l : Angle) := (1-⟪a.val,l.val⟫_ℝ)/2+ε
  let B (l : Angle) := (1-⟪b.val,l.val⟫_ℝ)/2+ε
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  let F (l : Angle) (u : ℝ) := ((u*A l + (1-u)*B l)^2)⁻¹
  let w (u : ℝ) := u • a.val + (1-u) • b.val
  have hDot (p q : Angle) : ⟪p.val,q.val⟫_ℝ ≤ 1 := by
    simpa only [subleadingFeynman_norm, mul_one] using real_inner_le_norm p.val q.val
  have hA (l : Angle) : ε ≤ A l := by
    dsimp only [A]
    linarith [hDot a l]
  have hB (l : Angle) : ε ≤ B l := by
    dsimp only [B]
    linarith [hDot b l]
  have hI : Integrable (Function.uncurry F) (phaseTwo.prod ν) := by
    let : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Ioc _ _
    have hMeas : Measurable (Function.uncurry F) := by
      unfold Function.uncurry F A B
      fun_prop
    apply Integrable.of_bound hMeas.aestronglyMeasurable (ε^2)⁻¹
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 1) measurableSet_Ioc)] with z hz
    have hεle := subleadingFeynman_interpolation_ge (hA z.1) (hB z.1) (Ioc_subset_Icc_self hz)
    change ‖((z.2*A z.1 + (1-z.2)*B z.1)^2)⁻¹‖ ≤ (ε^2)⁻¹
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    exact inv_anti₀ (pow_pos hε 2) (pow_le_pow_left₀ hε.le hεle 2)
  have hAxis (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : ‖w u‖ ≤ 1 := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1,
      abs_of_nonneg (sub_nonneg.mpr hu.2), subleadingFeynman_norm, mul_one, add_sub_cancel, le_refl]
  have hSq (u : ℝ) : ‖w u‖^2 = 1-4*u*(1-u)*r := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [w, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, subleadingFeynman_norm, mul_one, sq_abs]
    rw [real_inner_comm a.val b.val]
    dsimp only [r]
    ring
  have hEq (l : Angle) (u : ℝ) :
      F l u = (((1-⟪w u,l.val⟫_ℝ)/2+ε)^2)⁻¹ := by
    simp only [F, A, B, w, inner_add_left, real_inner_smul_left]
    congr 2
    ring
  have hEval (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      8 * Real.pi * (∫ l, F l u ∂phaseTwo) = (ε*(1+ε)+u*(1-u)*r)⁻¹ := by
    simp_rw [hEq]
    rw [subleadingFeynman_sphere hε (w u) (hAxis u hu), hSq]
    congr 1
    ring
  change 8 * Real.pi * (∫ l, (A l * B l)⁻¹ ∂phaseTwo) = _
  calc
    _ = 8 * Real.pi * (∫ l, ∫ u, F l u ∂ν ∂phaseTwo) := by
      congr 1
      apply integral_congr_ae
      refine .of_forall fun l => (subleadingFeynman_interpolation
        (hε.trans_le (hA l)) (hε.trans_le (hB l))).trans ?_
      exact intervalIntegral.integral_of_le zero_le_one
    _ = 8 * Real.pi * (∫ u, ∫ l, F l u ∂phaseTwo ∂ν) := by
      rw [integral_integral_swap hI]
    _ = ∫ u, (ε*(1+ε)+u*(1-u)*r)⁻¹ ∂ν := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with u hu
      exact hEval u (Ioc_subset_Icc_self hu)
    _ = _ := (intervalIntegral.integral_of_le zero_le_one).symm

end QG.Scalar.Scattering
