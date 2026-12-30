import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornPhase

/-! The subtracted one-leg replacement for the scalar square. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel

/-- The affine cosine coordinate between two unit directions. -/
def subleadingAngle (a b : Angle) : ℝ := (1-⟪a.val,b.val⟫_ℝ)/2

private def replacementD (r : ℝ) : ℝ := r*(1-r)

private def replacementP (r : ℝ) : ℝ := (replacementD r)⁻¹ - 2 + replacementD r

private theorem replacement_norm (a : Angle) : ‖a.val‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using a.property

private theorem replacement_inner_abs (a b : Angle) : |⟪a.val,b.val⟫_ℝ| ≤ 1 := by
  simpa only [Real.norm_eq_abs, replacement_norm, mul_one] using
    norm_inner_le_norm (𝕜 := ℝ) a.val b.val

private theorem replacement_angle_mem (a b : Angle) : subleadingAngle a b ∈ Icc (0 : ℝ) 1 := by
  have ⟨h₁, h₂⟩ := abs_le.mp (replacement_inner_abs a b)
  unfold subleadingAngle
  exact ⟨by linarith, by linarith⟩

private theorem replacement_angle_open {a b : Angle}
    (h : 0 < replacementD (subleadingAngle a b)) : subleadingAngle a b ∈ Ioo (0 : ℝ) 1 := by
  have hr := replacement_angle_mem a b
  unfold replacementD at h
  obtain ⟨h₀, h₁⟩ := (mul_pos_iff.mp h).resolve_right (fun hn => hn.1.not_ge hr.1)
  exact ⟨h₀, sub_pos.mp h₁⟩

private theorem replacement_d_inner (a b : Angle) :
    replacementD (subleadingAngle a b) = (1-⟪a.val,b.val⟫_ℝ ^ 2)/4 := by
  unfold replacementD subleadingAngle
  ring

private theorem replacement_d_near (a b l : Angle) {t : ℝ} (ht : 0 < t)
    (hNear : replacementD (subleadingAngle a l) < t^2) :
    |replacementD (subleadingAngle b l) - replacementD (subleadingAngle a b)| ≤ 2*t := by
  let r := subleadingAngle a l
  let x := ⟪b.val,a.val⟫_ℝ
  let y := ⟪b.val,l.val⟫_ℝ
  have hr := replacement_angle_mem a l
  have hx : |x| ≤ 1 := replacement_inner_abs b a
  have hy : |y| ≤ 1 := replacement_inner_abs b l
  have hm : |y-x| ≤ ‖l.val-a.val‖ := by
    simpa only [inner_sub_right, Real.norm_eq_abs, replacement_norm, one_mul, x, y] using
      norm_inner_le_norm (𝕜 := ℝ) b.val (l.val-a.val)
  have hp : |y+x| ≤ ‖l.val+a.val‖ := by
    simpa only [inner_add_right, Real.norm_eq_abs, replacement_norm, one_mul, x, y] using
      norm_inner_le_norm (𝕜 := ℝ) b.val (l.val+a.val)
  have hm₂ : |y-x| ≤ 2 := (abs_sub _ _).trans (by linarith)
  have hp₂ : |y+x| ≤ 2 := (abs_add_le _ _).trans (by linarith)
  have hProd : |y-x| * |y+x| ≤ 8*t := by
    rcases le_or_gt r (1/2) with hSmall | hLarge
    · have hD : r ≤ 2 * replacementD r := by
        unfold replacementD
        nlinarith only [mul_nonneg hr.1 (show 0 ≤ 1-2*r by linarith)]
      have hSq : ‖l.val-a.val‖^2 = 4*r := by
        rw [norm_sub_sq_real, replacement_norm, replacement_norm, real_inner_comm a.val l.val]
        unfold r subleadingAngle
        ring
      have hNorm : ‖l.val-a.val‖ ≤ 4*t := by
        apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
        rw [hSq]
        nlinarith only [hD, hNear, sq_nonneg t]
      exact (mul_le_mul (hm.trans hNorm) hp₂ (abs_nonneg _) (by positivity)).trans_eq (by ring)
    · have hD : 1-r ≤ 2 * replacementD r := by
        unfold replacementD
        nlinarith only [mul_nonneg (sub_nonneg.mpr hr.2) (show 0 ≤ 2*r-1 by linarith)]
      have hSq : ‖l.val+a.val‖^2 = 4*(1-r) := by
        rw [norm_add_sq_real, replacement_norm, replacement_norm, real_inner_comm a.val l.val]
        unfold r subleadingAngle
        ring
      have hNorm : ‖l.val+a.val‖ ≤ 4*t := by
        apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
        rw [hSq]
        nlinarith only [hD, hNear, sq_nonneg t]
      exact (mul_le_mul hm₂ (hp.trans hNorm) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hEq : replacementD (subleadingAngle b l) - replacementD (subleadingAngle a b) =
      -(y-x)*(y+x)/4 := by
    rw [replacement_d_inner, replacement_d_inner, real_inner_comm b.val a.val]
    dsimp only [x, y]
    ring
  rw [hEq, abs_div, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  linarith

private theorem replacement_p_lipschitz {e r s : ℝ} (he : 0 < e)
    (hr : e ≤ replacementD r) (hs : e ≤ replacementD s) :
    |replacementP r - replacementP s| ≤ (e⁻¹ ^ 2 + 1) * |replacementD r - replacementD s| := by
  let x := replacementD r
  let y := replacementD s
  have hx : 0 < x := he.trans_le hr
  have hy : 0 < y := he.trans_le hs
  have hInv : |x⁻¹-y⁻¹| ≤ e⁻¹ ^ 2 * |x-y| := by
    have heq : x⁻¹-y⁻¹ = (y-x) * (x⁻¹*y⁻¹) := by
      field_simp [hx.ne', hy.ne']
    rw [heq, abs_mul, abs_sub_comm y x, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hx.le)
      (inv_nonneg.mpr hy.le)), mul_comm |x-y|, pow_two]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (inv_anti₀ he hr) (inv_anti₀ he hs) (inv_nonneg.mpr hy.le)
        (inv_nonneg.mpr he.le)) (abs_nonneg _)
  have hEq : replacementP r - replacementP s = (x⁻¹-y⁻¹)+(x-y) := by
    dsimp only [replacementP, x, y]
    ring
  rw [hEq]
  calc
    _ ≤ |x⁻¹-y⁻¹| + |x-y| := abs_add_le _ _
    _ ≤ e⁻¹ ^ 2 * |x-y| + |x-y| := add_le_add hInv le_rfl
    _ = _ := by
      change _ = (e⁻¹ ^ 2+1) * |x-y|
      ring

private theorem replacement_p_bound {δ r : ℝ} (hδ : 0 < δ) (hr : r ∈ Icc (0 : ℝ) 1)
    (h : δ ≤ replacementD r) : |replacementP r| ≤ δ⁻¹ + 3 := by
  have hD := hδ.trans_le h
  have hD₁ : replacementD r ≤ 1 := by
    exact (mul_le_of_le_one_right hr.1 (sub_le_self _ hr.1)).trans hr.2
  unfold replacementP
  calc
    _ ≤ |(replacementD r)⁻¹ - 2| + |replacementD r| := abs_add_le _ _
    _ ≤ |(replacementD r)⁻¹| + |(2 : ℝ)| + |replacementD r| := add_le_add (abs_sub _ _) le_rfl
    _ ≤ δ⁻¹ + 3 := by
      rw [abs_of_nonneg (inv_nonneg.mpr hD.le), abs_of_nonneg hD.le, abs_of_nonneg (by norm_num)]
      linarith [inv_anti₀ hδ h]

private local instance : IsFiniteMeasure phaseTwo :=
  ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩

/-- Subtracting the reference value at the second axis gives a bound
in terms of the three individual absolute integrals. -/
theorem subleadingReplacement {δ : ℝ} (hδ : 0 < δ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a b : Angle,
      δ ≤ (subleadingAngle a b)*(1-subleadingAngle a b) →
      ∀ H F G : ℝ → ℝ,
      let d (r : ℝ) := r*(1-r)
      let p (r : ℝ) := (d r)⁻¹ - 2 + d r
      let U (l : Angle) := H (subleadingAngle a l)
      let V (l : Angle) := F (subleadingAngle a l)
      let W (l : Angle) := G (subleadingAngle b l)
      (∀ r ∈ Ioo (0 : ℝ) 1, t^2 ≤ d r →
        |H r - p r| ≤ 2*t ∧ |F r - p r| ≤ 2*t ∧ |G r - p r| ≤ 2*t) →
      Integrable U phaseTwo → Integrable V phaseTwo → Integrable W phaseTwo →
      |∫ l, (U l - V l)*(W l - p (subleadingAngle a b)) ∂phaseTwo| ≤
        C*t*(1 + (∫ l, |U l| ∂phaseTwo) + (∫ l, |V l| ∂phaseTwo) + (∫ l, |W l| ∂phaseTwo)) := by
  let L := (δ/2)⁻¹ ^ 2 + 1
  let Q := 2 + 2*L + 4
  let P := δ⁻¹ + 3
  let M := phaseTwo.real univ
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  refine ⟨Q*(1+P*M), by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show 0 < min 1 (δ/4) by positivity)] with t ht
  intro a b hab H F G d p U V W hApprox hU hV hW
  have ht₁ : t < 1 := ht.2.trans_le (min_le_left _ _)
  have htδ : t < δ/4 := ht.2.trans_le (min_le_right _ _)
  have htSq : t^2 ≤ δ/2 := by nlinarith [mul_nonneg ht.1.le (sub_nonneg.mpr ht₁.le)]
  let r := subleadingAngle a b
  have hrD : δ ≤ replacementD r := hab
  have hr : |p r| ≤ P := replacement_p_bound hδ (replacement_angle_mem a b) hrD
  have hQNear : 2+2*L ≤ Q := le_add_of_nonneg_right (by norm_num)
  have hQFar : 4 ≤ Q := by
    dsimp only [Q]
    linarith
  let J (l : Angle) := (Q*t) * (|U l| + (|V l| + (|W l|+P)))
  have hJ : Integrable J phaseTwo :=
    (hU.abs.add (hV.abs.add (hW.abs.add (integrable_const P)))).const_mul _
  have hPoint (l : Angle) : |(U l - V l)*(W l - p r)| ≤ J l := by
    rw [abs_mul]
    -- At either endpoint of the first axis, the subtracted second factor is small.
    by_cases hNear : d (subleadingAngle a l) < t^2
    · have hClose := replacement_d_near a b l ht.1 hNear
      have hD : δ/2 ≤ d (subleadingAngle b l) := by
        change δ/2 ≤ replacementD (subleadingAngle b l)
        have h := (abs_le.mp hClose).1
        change δ ≤ replacementD (subleadingAngle a b) at hrD
        linarith
      have hPos : 0 < d (subleadingAngle b l) := (half_pos hδ).trans_le hD
      have hWsub : |W l - p r| ≤ (2+2*L)*t := calc
        _ ≤ |W l-p (subleadingAngle b l)| + |p (subleadingAngle b l)-p r| := by
          simpa only [sub_add_sub_cancel] using
            abs_add_le (W l-p (subleadingAngle b l)) (p (subleadingAngle b l)-p r)
        _ ≤ 2*t + L*(2*t) := by
          refine add_le_add (hApprox _ (replacement_angle_open hPos) (htSq.trans hD)).2.2 ?_
          exact (replacement_p_lipschitz (half_pos hδ) hD ((show δ/2 ≤ δ by linarith).trans hrD)).trans
            (mul_le_mul_of_nonneg_left hClose hL)
        _ = _ := by ring
      have hParts : |U l-V l| ≤ |U l| + (|V l|+(|W l|+P)) := by
        linarith [abs_sub (U l) (V l), abs_nonneg (W l)]
      calc
        _ ≤ (|U l| + (|V l| + (|W l|+P))) * (Q*t) :=
          mul_le_mul hParts (hWsub.trans (mul_le_mul_of_nonneg_right hQNear ht.1.le))
            (abs_nonneg _) (by positivity)
        _ = J l := mul_comm _ _
    · have hAway : t^2 ≤ d (subleadingAngle a l) := le_of_not_gt hNear
      have hPos : 0 < d (subleadingAngle a l) := (pow_pos ht.1 2).trans_le hAway
      obtain ⟨hu, hv, _⟩ := hApprox _ (replacement_angle_open hPos) hAway
      have hUV : |U l-V l| ≤ 4*t := calc
        _ ≤ |U l-p (subleadingAngle a l)| + |V l-p (subleadingAngle a l)| := by
          simpa only [sub_sub_sub_cancel_right] using
            abs_sub (U l-p (subleadingAngle a l)) (V l-p (subleadingAngle a l))
        _ ≤ _ := by
          change |H (subleadingAngle a l)-p (subleadingAngle a l)| +
            |F (subleadingAngle a l)-p (subleadingAngle a l)| ≤ _
          linarith
      have hParts : |W l-p r| ≤ |U l| + (|V l|+(|W l|+P)) := by
        linarith [abs_sub (W l) (p r), abs_nonneg (U l), abs_nonneg (V l)]
      exact mul_le_mul
        (hUV.trans (mul_le_mul_of_nonneg_right hQFar ht.1.le))
        hParts (abs_nonneg _) (mul_nonneg hQ ht.1.le)
  have hAbsU : 0 ≤ ∫ l, |U l| ∂phaseTwo := integral_nonneg fun _ => abs_nonneg _
  have hAbsV : 0 ≤ ∫ l, |V l| ∂phaseTwo := integral_nonneg fun _ => abs_nonneg _
  have hAbsW : 0 ≤ ∫ l, |W l| ∂phaseTwo := integral_nonneg fun _ => abs_nonneg _
  change |∫ l, (U l-V l)*(W l-p r) ∂phaseTwo| ≤ _
  calc
    _ ≤ ∫ l, J l ∂phaseTwo := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le hJ (.of_forall fun l => by
        rw [Real.norm_eq_abs]
        exact hPoint l)
    _ = (Q*t)*((∫ l, |U l| ∂phaseTwo) + ((∫ l, |V l| ∂phaseTwo) +
        ((∫ l, |W l| ∂phaseTwo) + P*M))) := by
      have h₁ := integral_add hU.abs (hV.abs.add (hW.abs.add (integrable_const P)))
      have h₂ := integral_add hV.abs (hW.abs.add (integrable_const P))
      simp only [Pi.add_apply] at h₁ h₂
      rw [show (∫ l, J l ∂phaseTwo) =
        Q*t * ∫ l, (|U l|+(|V l|+(|W l|+P))) ∂phaseTwo from integral_const_mul _ _,
        h₁, h₂, integral_add hW.abs (integrable_const P), integral_const, smul_eq_mul]
      exact congrArg (fun x => Q*t*((∫ l, |U l| ∂phaseTwo) + ((∫ l, |V l| ∂phaseTwo) +
        ((∫ l, |W l| ∂phaseTwo) + x)))) (mul_comm M P)
    _ ≤ (Q*t)*((1+P*M)*(1 + (∫ l, |U l| ∂phaseTwo) +
        (∫ l, |V l| ∂phaseTwo) + (∫ l, |W l| ∂phaseTwo))) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hQ ht.1.le)
      nlinarith only [mul_nonneg (mul_nonneg hP hM) (add_nonneg (add_nonneg hAbsU hAbsV) hAbsW)]
    _ = _ := by ring

end QG.Scalar.Scattering
