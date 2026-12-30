import QG.Scalar.Scattering.Collision.Angular.SubleadingPolar
import QG.Scalar.Scattering.Collision.Angular.SubleadingTensorMean

/-! The full tensor angular square in the original rest-sphere measure.
The Gram determinant kills both apparent poles before inversion. -/

noncomputable section
open MeasureTheory Set Function
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel

private local instance : IsFiniteMeasure phaseTwo := ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩

/-- Four times the two-screen angle occurs in the trace of the two
spin reflections. Here X, z, w are the three pairwise cosines. -/
def subleadingTensorContraction (X z w : ℝ) : ℝ :=
  let D := 1-X^2-z^2-w^2+2*X*z*w
  (1-z^2)*(1-w^2)/8 - D + D^2 / ((1-z^2)*(1-w^2))

theorem subleadingGram (a b l : Angle) :
    let X := ⟪a.val,b.val⟫_ℝ
    let z := ⟪a.val,l.val⟫_ℝ
    let w := ⟪b.val,l.val⟫_ℝ
    let D := 1-X^2-z^2-w^2+2*X*z*w
    0 ≤ D ∧ D ≤ (1-z^2)*(1-w^2) := by
  intro X z w D
  let u := a.val-z • l.val
  let v := b.val-w • l.val
  have hu : ‖u‖^2 = 1-z^2 := by
    dsimp only [u]
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp [z]
    ring
  have hv : ‖v‖^2 = 1-w^2 := by
    dsimp only [v]
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp [w]
    ring
  have hi : ⟪u,v⟫_ℝ = X-z*w := by
    simp only [u, v, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm b.val l.val]
    simp [X,z,w]
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u v) 2
  rw [sq_abs, mul_pow, hu, hv, hi] at h
  dsimp only [D]
  constructor <;> nlinarith only [h,sq_nonneg (X-z*w)]

private theorem tensorReduced_bound {X z w : ℝ} (hz : |z| ≤ 1) (hw : |w| ≤ 1)
    (h : let D := 1-X^2-z^2-w^2+2*X*z*w
         0 ≤ D ∧ D ≤ (1-z^2)*(1-w^2)) :
    |subleadingTensorReduced X z w| ≤ 4 := by
  let D := 1-X^2-z^2-w^2+2*X*z*w
  let B := (1-z^2)*(1-w)
  have hz' : 0 ≤ 1-z^2 := by nlinarith [sq_abs z,abs_nonneg z]
  have hw' : 0 ≤ 1-w^2 := by nlinarith [sq_abs w,abs_nonneg w]
  have hB : 0 ≤ B := mul_nonneg hz' (sub_nonneg.mpr (abs_le.mp hw).2)
  have h₀ : 0 ≤ D := h.1
  have h₁ : (1-z^2)*(1-w^2) ≤ 1 :=
    (mul_le_of_le_one_right hz' (sub_le_self _ (sq_nonneg _))).trans (sub_le_self _ (sq_nonneg _))
  have hD : D ≤ 1 := h.2.trans h₁
  have hDB : D ≤ 2 * B := h.2.trans (by
    dsimp only [B]
    nlinarith only [mul_nonneg hz' (sq_nonneg (1-w))])
  have hQ : D^2/B ≤ 2 := by
    rcases hB.eq_or_lt with he|hlt
    · rw [← he, div_zero]
      norm_num
    exact (div_le_iff₀ hlt).mpr ((show D^2 ≤ D by nlinarith only [h₀,hD]).trans hDB)
  change |(1-z^2)*(1-w^2)/8-D+D^2/B| ≤ 4
  exact abs_le.mpr (by constructor <;>
    linarith only [mul_nonneg hz' hw', h₀, hD, h₁, div_nonneg (sq_nonneg D) hB, hQ])

private theorem tensorReduced_average {X z w : ℝ}
    (h : let D := 1-X^2-z^2-w^2+2*X*z*w
         0 ≤ D ∧ D ≤ (1-z^2)*(1-w^2)) :
    subleadingTensorContraction X z w =
      (subleadingTensorReduced X z w + subleadingTensorReduced X (-z) (-w))/2 := by
  let D := 1-X^2-z^2-w^2+2*X*z*w
  have he : 1-X^2-(-z)^2-(-w)^2+2*X*(-z)*(-w) = D := by dsimp [D]; ring
  unfold subleadingTensorContraction subleadingTensorReduced
  dsimp only
  rw [he, neg_sq, neg_sq]
  change _ - D + D^2 / _ = (_ - D + D^2 / _ + (_ - D + D^2 / _))/2
  by_cases hp : (1-z^2)*(1-w^2) = 0
  · have hD : D = 0 := le_antisymm (h.2.trans_eq hp) h.1
    rw [hD]
    ring
  have hz := left_ne_zero_of_mul hp
  have hw := right_ne_zero_of_mul hp
  have hm : 1-w ≠ 0 := fun he => hw (by rw [← sub_eq_zero.mp he]; norm_num)
  have ha : 1- -w ≠ 0 := fun he => hw (by rw [show w = -1 by linarith]; norm_num)
  field_simp
  ring

private theorem tensorReduced_measurable (X : ℝ) :
    Measurable (uncurry (subleadingTensorReduced X)) := by
  unfold uncurry subleadingTensorReduced
  fun_prop

private theorem tensorReduced_direction (a b l : Angle) :
    |subleadingTensorReduced ⟪a.val,b.val⟫_ℝ ⟪a.val,l.val⟫_ℝ ⟪b.val,l.val⟫_ℝ| ≤ 4 := by
  apply tensorReduced_bound
  · simpa using abs_real_inner_le_norm a.val l.val
  · simpa using abs_real_inner_le_norm b.val l.val
  · exact subleadingGram a b l

private theorem tensorInversion (g f : Angle → ℝ) (hf : Measurable f) (hb : ∀ l, |f l| ≤ 4)
    (he : ∀ l, g l = (f l + f (angleIsometry (LinearIsometryEquiv.neg ℝ) l))/2) :
    (∫ l, g l ∂phaseTwo) = ∫ l, f l ∂phaseTwo := by
  let R := LinearIsometryEquiv.neg ℝ (E := Space3)
  have ht := angleIsometry_measurePreserving R
  have hi : Integrable f phaseTwo :=
    Integrable.of_bound hf.aestronglyMeasurable 4 (.of_forall fun l => by rw [Real.norm_eq_abs]; exact hb l)
  have hneg : (∫ l, f (angleIsometry R l) ∂phaseTwo) = ∫ l, f l ∂phaseTwo := by
    rw [← integral_map ht.measurable.aemeasurable hf.aestronglyMeasurable, ht.map_eq]
  have hi' : Integrable (fun l => f (angleIsometry R l)) phaseTwo :=
    Integrable.of_bound (hf.comp ht.measurable).aestronglyMeasurable 4
      (.of_forall fun l => by rw [Real.norm_eq_abs]; exact hb _)
  simp_rw [he]
  rw [integral_div, integral_add hi hi', hneg, add_self_div_two]

private theorem tensorReduced_integral (a b : Angle) :
    let X := ⟪a.val,b.val⟫_ℝ
    (∫ l : Angle, subleadingTensorContraction X ⟪a.val,l.val⟫_ℝ ⟪b.val,l.val⟫_ℝ ∂phaseTwo) =
    ∫ l : Angle, subleadingTensorReduced X ⟪a.val,l.val⟫_ℝ ⟪b.val,l.val⟫_ℝ ∂phaseTwo := by
  intro X
  apply tensorInversion
  · unfold subleadingTensorReduced
    fun_prop
  · exact tensorReduced_direction a b
  · intro l
    change subleadingTensorContraction X ⟪a.val,l.val⟫_ℝ ⟪b.val,l.val⟫_ℝ =
      (subleadingTensorReduced X ⟪a.val,l.val⟫_ℝ ⟪b.val,l.val⟫_ℝ +
        subleadingTensorReduced X ⟪a.val,-l.val⟫_ℝ ⟪b.val,-l.val⟫_ℝ)/2
    rw [inner_neg_right, inner_neg_right]
    exact tensorReduced_average (X := X) (z := ⟪a.val,l.val⟫_ℝ) (w := ⟪b.val,l.val⟫_ℝ)
      (subleadingGram a b l)

/-- The tensor contribution in units of the imaginary coefficient
πξ². Inversion trades the even denominator for one affine pole. -/
theorem subleadingTensorSquare_phase (a b : Angle)
    (hr : (1-⟪a.val,b.val⟫_ℝ)/2 ∈ Ioo (0:ℝ) 1) :
    let X := ⟪a.val,b.val⟫_ℝ
    8*Real.pi*(∫ l : Angle, subleadingTensorContraction X ⟪a.val,l.val⟫_ℝ
      ⟪b.val,l.val⟫_ℝ ∂phaseTwo) = subleadingTensorSquare ((1-X)/2) := by
  intro X
  rw [tensorReduced_integral a b,
    subleadingPolar a b (subleadingTensorReduced X) (tensorReduced_measurable X)
      (tensorReduced_direction a b)]
  have hs := subleadingTensorMean hr
  dsimp only at hs
  rw [show 1 - 2*((1-⟪a.val,b.val⟫_ℝ)/2) = X by dsimp [X]; ring] at hs
  exact hs

end QG.Scalar.Scattering
