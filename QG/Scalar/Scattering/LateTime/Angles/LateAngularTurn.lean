import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame
import QG.Scalar.Scattering.PhaseSpace.PairFibreLorentz

/-! A near-identity rotation with a uniform quadratic error in its angular increment. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace Matrix

namespace QG.Scalar.Scattering
open ScalarModel

open private vacancyFrameCross vacancyFrameCross_continuous vacancyFrame_inner_eq_dot
  from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame

private theorem lateTurn_cross_coord (u v : Space3) (i : Fin 3) :
    vacancyFrameCross u v i =
      ![u 1*v 2-u 2*v 1, u 2*v 0-u 0*v 2, u 0*v 1-u 1*v 0] i := by
  fin_cases i <;> rfl

private theorem lateTurn_inner (u v : Space3) :
    ⟪u,v⟫_ℝ = u 0*v 0 + u 1*v 1 + u 2*v 2 := by
  rw [vacancyFrame_inner_eq_dot, dotProduct, Fin.sum_univ_three]

private theorem lateTurn_cross_sq (u v : Space3) :
    ‖vacancyFrameCross u v‖^2 = ‖u‖^2 * ‖v‖^2 - ⟪u,v⟫_ℝ^2 := by
  simp only [← real_inner_self_eq_norm_sq, lateTurn_inner, lateTurn_cross_coord, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  ring

private theorem lateTurn_cyclic (g a x : Space3) :
    ⟪g,vacancyFrameCross a x⟫_ℝ = ⟪vacancyFrameCross x g,a⟫_ℝ := by
  simp only [lateTurn_inner, lateTurn_cross_coord, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  ring

private theorem lateTurn_perp (a x : Space3) :
    ⟪a,vacancyFrameCross a x⟫_ℝ = 0 ∧ ⟪x,vacancyFrameCross a x⟫_ℝ = 0 := by
  constructor <;> simp only [lateTurn_inner, lateTurn_cross_coord, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;> ring

private theorem lateTurn_skew (a x y : Space3) :
    ⟪x,vacancyFrameCross a y⟫_ℝ = -⟪vacancyFrameCross a x,y⟫_ℝ := by
  simp only [lateTurn_inner, lateTurn_cross_coord, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  ring

private def lateTurn_rotate (s t : ℝ) (a x : Space3) : Space3 :=
  x + s • vacancyFrameCross a x + t • vacancyFrameCross a (vacancyFrameCross a x)

private theorem lateTurn_norm (s t : ℝ) (a x : Space3) (ha : ‖a‖ = 1)
    (hst : s^2 + t^2 = 2*t) : ‖lateTurn_rotate s t a x‖ = ‖x‖ := by
  let u := vacancyFrameCross a x
  let v := vacancyFrameCross a u
  have hxu : ⟪x,u⟫_ℝ = 0 := (lateTurn_perp a x).2
  have hux := (real_inner_comm x u).trans hxu
  have huv : ⟪u,v⟫_ℝ = 0 := (lateTurn_perp a u).2
  have hvu := (real_inner_comm u v).trans huv
  have hxv : ⟪x,v⟫_ℝ = -‖u‖^2 := (lateTurn_skew a x u).trans
    (congrArg Neg.neg (real_inner_self_eq_norm_sq u))
  have hvx := (real_inner_comm x v).trans hxv
  have hv : ‖v‖^2 = ‖u‖^2 := by
    change ‖vacancyFrameCross a u‖^2 = _
    simp only [lateTurn_cross_sq, ha, one_pow, one_mul, (lateTurn_perp a x).1,
      zero_pow (by decide : 2 ≠ 0), sub_zero, u]
  change ‖x + s • u + t • v‖ = ‖x‖
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq x]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hxu, hux, huv, hvu, hxv, hvx, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv,
    mul_zero, add_zero, zero_add]
  linear_combination (‖u‖^2) * hst

private def lateTurn_isometry (s t : ℝ) (a : Space3) (ha : ‖a‖ = 1)
    (hst : s^2 + t^2 = 2*t) : Space3 ≃ₗᵢ[ℝ] Space3 := by
  let L : Space3 →ₗᵢ[ℝ] Space3 :=
    { toFun := lateTurn_rotate s t a
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [lateTurn_rotate, lateTurn_cross_coord] <;> ring
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp [lateTurn_rotate, lateTurn_cross_coord] <;> ring
      norm_map' := fun x => lateTurn_norm s t a x ha hst }
  exact LinearIsometryEquiv.ofSurjective L
    (LinearMap.surjective_of_injective (f := L.toLinearMap) L.injective)

private theorem lateTurn_continuous (s t : ℝ) :
    Continuous (fun p : Space3 × Space3 => lateTurn_rotate s t p.1 p.2) := by
  have hu := vacancyFrameCross_continuous
  have hv := vacancyFrameCross_continuous.comp (continuous_fst.prodMk hu)
  have hs : Continuous (fun p : Space3 × Space3 => s • vacancyFrameCross p.1 p.2) :=
    hu.const_smul s
  have ht : Continuous (fun p : Space3 × Space3 => t • vacancyFrameCross p.1
      (vacancyFrameCross p.1 p.2)) := hv.const_smul t
  exact (continuous_snd.add hs).add ht

private theorem lateTurn_cross_le (a x : Space3) (ha : ‖a‖ = 1) :
    ‖vacancyFrameCross a x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [lateTurn_cross_sq, ha, one_pow, one_mul]
  exact sub_le_self _ (sq_nonneg _)

private theorem lateTurn_combo_le (s t : ℝ) (a x : Angle) :
    ‖s • vacancyFrameCross a.val x.val + t • vacancyFrameCross a.val
      (vacancyFrameCross a.val x.val)‖ ≤ |s|+|t| := by
  have ha := mem_sphere_zero_iff_norm.mp a.property
  have hx := mem_sphere_zero_iff_norm.mp x.property
  have hu := (lateTurn_cross_le a.val x.val ha).trans_eq hx
  have hv := (lateTurn_cross_le a.val (vacancyFrameCross a.val x.val) ha).trans hu
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hu)
    (mul_le_of_le_one_right (abs_nonneg _) hv)

theorem late_angular_turn {δ : ℝ} (hδ : δ ∈ Ioc (0:ℝ) 1) :
    ∃ S : Angle → Angle → Angle, Measurable (fun z : Angle × Angle => S z.1 z.2) ∧
      (∀ a, MeasurePreserving (S a) phaseTwo phaseTwo) ∧
      (∀ a x, ‖(S a x).val - x.val‖ ≤ 4 * δ) ∧
      ∀ (x : Angle) (g : Space3), ∃ w : Space3,
        ‖w‖^2 = ‖g‖^2 - ⟪g,x.val⟫_ℝ^2 ∧
        ∀ a : Angle, |⟪g,(S a x).val - x.val⟫_ℝ - δ * ⟪w,a.val⟫_ℝ| ≤ 4 * δ^2 * ‖g‖ := by
  let d := 1 + δ^2/4
  let s := δ/d
  let t := (δ^2/2)/d
  have hd₁ : 1 ≤ d := le_add_of_nonneg_right (by positivity)
  have hd : 0 < d := zero_lt_one.trans_le hd₁
  have hs : 0 ≤ s := div_nonneg hδ.1.le hd.le
  have ht : 0 ≤ t := div_nonneg (by positivity) hd.le
  have hsLe : s ≤ δ := div_le_self hδ.1.le hd₁
  have htLe : t ≤ δ^2 := (div_le_self (by positivity) hd₁).trans (by linarith [sq_nonneg δ])
  have hst : s^2 + t^2 = 2*t := by
    dsimp only [s,t]
    field_simp [hd.ne']
    dsimp only [d]
    ring
  have hcoeff : |s-δ| ≤ δ^2 := by
    have he : -(s-δ) = (δ^3/4)/d := by
      dsimp only [s]
      field_simp [hd.ne']
      dsimp only [d]
      ring
    rw [abs_of_nonpos (sub_nonpos.mpr hsLe), he]
    exact (div_le_self (div_nonneg (pow_nonneg hδ.1.le _) (by norm_num)) hd₁).trans
      (by linarith [pow_le_pow_of_le_one hδ.1.le hδ.2 (by decide : 2 ≤ 3), sq_nonneg δ])
  let R (a : Angle) := lateTurn_isometry s t a.val (mem_sphere_zero_iff_norm.mp a.property) hst
  let S (a x : Angle) := angleIsometry (R a) x
  have hval (a x : Angle) : (S a x).val = lateTurn_rotate s t a.val x.val := rfl
  have hmeas : Measurable (fun z : Angle × Angle => (S z.1 z.2).val) := by
    let p (z : Angle × Angle) : Space3 × Space3 := (z.1.val,z.2.val)
    have hp : Continuous p := (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
    change Measurable ((fun q : Space3 × Space3 => lateTurn_rotate s t q.1 q.2) ∘ p)
    exact ((lateTurn_continuous s t).comp hp).measurable
  have hstep (a x : Angle) : (S a x).val - x.val =
      s • vacancyFrameCross a.val x.val + t • vacancyFrameCross a.val
        (vacancyFrameCross a.val x.val) := by
    rw [hval, lateTurn_rotate]
    abel
  refine ⟨S, hmeas.subtype_mk, fun a => angleIsometry_measurePreserving (R a), ?_, ?_⟩
  · intro a x
    rw [hstep]
    refine (lateTurn_combo_le s t a x).trans ?_
    rw [abs_of_nonneg hs, abs_of_nonneg ht]
    linarith only [hsLe, htLe, pow_le_of_le_one hδ.1.le hδ.2 (by decide : 2 ≠ 0), hδ.1]
  intro x g
  let w := vacancyFrameCross x.val g
  have hx := mem_sphere_zero_iff_norm.mp x.property
  refine ⟨w, ?_, ?_⟩
  · rw [lateTurn_cross_sq, hx, one_pow, one_mul, real_inner_comm x.val g]
  intro a
  have hremainder : ‖(S a x).val - x.val - δ • vacancyFrameCross a.val x.val‖ ≤ 4*δ^2 := by
    rw [hstep, show s • vacancyFrameCross a.val x.val + t • vacancyFrameCross a.val
      (vacancyFrameCross a.val x.val) - δ • vacancyFrameCross a.val x.val =
      (s-δ) • vacancyFrameCross a.val x.val + t • vacancyFrameCross a.val
        (vacancyFrameCross a.val x.val) by rw [sub_smul]; abel]
    refine (lateTurn_combo_le (s-δ) t a x).trans ?_
    rw [abs_of_nonneg ht]
    linarith only [hcoeff, htLe, sq_nonneg δ]
  rw [show ⟪g,(S a x).val - x.val⟫_ℝ - δ*⟪w,a.val⟫_ℝ =
    ⟪g,(S a x).val - x.val - δ • vacancyFrameCross a.val x.val⟫_ℝ by
      simp only [inner_sub_right, real_inner_smul_right, lateTurn_cyclic, w]]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left hremainder (norm_nonneg g)).trans_eq (mul_comm _ _))

end QG.Scalar.Scattering
