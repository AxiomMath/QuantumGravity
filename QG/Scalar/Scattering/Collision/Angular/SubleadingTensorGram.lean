import QG.Scalar.Scattering.Collision.Angular.SubleadingScreenGram
import QG.Scalar.Scattering.Collision.Angular.SubleadingTensorBorn
import QG.Scalar.Scattering.Collision.Angular.SubleadingTensorSquare
import QG.Scalar.Scattering.Collision.Angular.SubleadingMollifier

/-! The scalar square of the physical tensor Born column. The factor
from both ordered spin slots is computed before angular integration. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel
open private ae_regular_transfer from QG.Scalar.Scattering.Collision.Angular.SubleadingMollifier
open private screen_edges from QG.Scalar.Scattering.Collision.Angular.SubleadingScreenGram

private theorem transverse_cosine (a b l x y u v : Space3) (z w : ℝ)
    (hz : 0 < 1-z^2) (hw : 0 < 1-w^2)
    (hx : Orthonormal ℝ ![x,y,l]) (hu : Orthonormal ℝ ![u,v,l])
    (ha : a = Real.sqrt (1-z^2) • x + z • l)
    (hb : b = Real.sqrt (1-w^2) • u + w • l) :
    (⟪a,b⟫_ℝ - z*w)^2 = (1-z^2)*(1-w^2)*⟪x,u⟫_ℝ^2 := by
  have hxl := (screen_edges x y l hx).2.2.2.1
  have hlu := (real_inner_comm u l).trans (screen_edges u v l hu).2.2.2.1
  have hll : ⟪l,l⟫_ℝ = 1 := by simpa using orthonormal_iff_ite.mp hx (2 : Fin 3) 2
  rw [ha,hb]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    hxl,hlu,hll,mul_zero,mul_one,add_zero,zero_add]
  calc
    _ = (Real.sqrt (1-z^2) * Real.sqrt (1-w^2) * ⟪x,u⟫_ℝ)^2 := by ring
    _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hz.le, Real.sq_sqrt hw.le]

private theorem transverse_trace (X z w p : ℝ) (hz : 0 < 1-z^2) (hw : 0 < 1-w^2)
    (hp : (X - z*w)^2 = (1-z^2)*(1-w^2)*p^2) :
    Real.pi*(1-z^2)*(Real.pi*(1-w^2)) * (2*(1-8*p^2*(1-p^2))) =
      (4*Real.pi)^2 * subleadingTensorContraction X z w := by
  let B := (1-z^2)*(1-w^2)
  have h : 1-X^2-z^2-w^2+2*X*z*w = B*(1-p^2) := by
    dsimp only [B]
    nlinarith only [hp]
  dsimp only [subleadingTensorContraction]
  rw [h]
  change _ = (4*Real.pi)^2 * (B/8 - B*(1-p^2) + (B*(1-p^2))^2/B)
  rw [mul_pow B, sq B, mul_assoc B B, mul_div_cancel_left₀ _ (mul_pos hz hw).ne']
  dsimp only [B]
  ring

private theorem gram_real (F G : Hel → Hel → ℝ) (s t : ℝ) :
    (∑ i, ∑ j, conj (Complex.ofReal (s * F i j)) * Complex.ofReal (t * G i j)) =
      Complex.ofReal (s*t * (∑ i, ∑ j, F i j * G i j)) := by
  simp only [Complex.conj_ofReal, Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.ofReal_mul]
  congr 1
  ring

private theorem regular_cosine {a l : Angle} (ha : subleadingAngle a l ∈ Ioo (0 : ℝ) 1) :
    -1 < ⟪a.val,l.val⟫_ℝ ∧ ⟪a.val,l.val⟫_ℝ < 1 ∧ 0 < 1-⟪a.val,l.val⟫_ℝ^2 := by
  have h₁ := ha.1
  have h₂ := ha.2
  unfold subleadingAngle at h₁ h₂
  refine ⟨by linarith,by linarith,?_⟩
  nlinarith only [mul_pos h₁ (sub_pos.mpr h₂)]

theorem subleadingTensorBorn_gram (c : Constants) (a b l : Angle)
    (ha : subleadingAngle a l ∈ Ioo (0 : ℝ) 1)
    (hb : subleadingAngle b l ∈ Ioo (0 : ℝ) 1) :
    (∑ i, ∑ j, conj (subleadingTensorBorn c l a i j) * subleadingTensorBorn c l b i j) =
      Complex.ofReal ((4*Real.pi)^2 * subleadingTensorContraction
        ⟪a.val,b.val⟫_ℝ ⟪a.val,l.val⟫_ℝ ⟪b.val,l.val⟫_ℝ) := by
  obtain ⟨h₁,h₂,hz⟩ := regular_cosine ha
  obtain ⟨h₃,h₄,hw⟩ := regular_cosine hb
  obtain ⟨x,y,hx,hax,hX⟩ := subleadingTensorBorn_common_plane c l a h₁ h₂
  obtain ⟨u,v,hu,hbu,hU⟩ := subleadingTensorBorn_common_plane c l b h₃ h₄
  have hp := transverse_cosine _ _ _ _ _ _ _ _ _ hz hw hx hu hax hbu
  simp only [hX,hU]
  let f (p q : Space3) (i j : Hel) :=
    mixedRestSpinMatrix true p q i.1 i.2 * mixedRestSpinMatrix true p q j.1 j.2 -
      mixedRestSpinMatrix false p q i.1 i.2 * mixedRestSpinMatrix false p q j.1 j.2
  refine (gram_real (f x y) (f u v) _ _).trans ?_
  dsimp only [f]
  rw [subleadingScreenGram x y u v l.val hx hu, transverse_trace _ _ _ _ hz hw hp]

theorem subleadingTensorBorn_square (c : Constants) (a b : Angle)
    (hr : subleadingAngle a b ∈ Ioo (0 : ℝ) 1) :
    (∫ l, ∑ i, ∑ j, conj (subleadingTensorBorn c l a i j) * subleadingTensorBorn c l b i j
      ∂phaseTwo) = Complex.ofReal (2*Real.pi*subleadingTensorSquare (subleadingAngle a b)) := by
  let f (l : Angle) :=
    subleadingTensorContraction ⟪a.val,b.val⟫_ℝ ⟪a.val,l.val⟫_ℝ ⟪b.val,l.val⟫_ℝ
  have h : 8*Real.pi*(∫ l, f l ∂phaseTwo) = subleadingTensorSquare (subleadingAngle a b) :=
    subleadingTensorSquare_phase a b hr
  calc
    _ = ∫ l, Complex.ofReal ((4*Real.pi)^2 * f l) ∂phaseTwo := by
      apply integral_congr_ae
      filter_upwards [ae_regular_transfer a,ae_regular_transfer b] with l ha hb
      exact subleadingTensorBorn_gram c a b l ha hb
    _ = _ := by
      rw [integral_complex_ofReal,integral_const_mul,← h]
      congr 1
      ring

end QG.Scalar.Scattering
