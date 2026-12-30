import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornScreens

/-! Contraction of the two normalized spin reflections. The answer
depends only on the first vectors of the two transverse frames. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel
open private outer_contract from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornScreens

private theorem screen_resolve (x y l a b : Space3) (h : Orthonormal ℝ ![x,y,l])
    (ha : ⟪a,l⟫_ℝ = 0) :
    ⟪a,x⟫_ℝ * ⟪b,x⟫_ℝ + ⟪a,y⟫_ℝ * ⟪b,y⟫_ℝ = ⟪a,b⟫_ℝ := by
  let B := (basisOfOrthonormalOfCardEqFinrank h (by simp [Space3])).toOrthonormalBasis
    (by simpa only [coe_basisOfOrthonormalOfCardEqFinrank] using h)
  have hb : (B : Axis → Space3) = ![x,y,l] := by
    simp [B, coe_basisOfOrthonormalOfCardEqFinrank]
  have hs := B.sum_inner_mul_inner a b
  rw [Fin.sum_univ_three, hb] at hs
  change ⟪a,x⟫_ℝ * ⟪x,b⟫_ℝ + ⟪a,y⟫_ℝ * ⟪y,b⟫_ℝ + ⟪a,l⟫_ℝ * ⟪l,b⟫_ℝ = _ at hs
  rw [ha,zero_mul,add_zero] at hs
  rw [real_inner_comm x b, real_inner_comm y b]
  exact hs

private theorem screen_edges (x y l : Space3) (h : Orthonormal ℝ ![x,y,l]) :
    ⟪x,x⟫_ℝ = 1 ∧ ⟪y,y⟫_ℝ = 1 ∧ ⟪x,y⟫_ℝ = 0 ∧ ⟪x,l⟫_ℝ = 0 ∧ ⟪y,l⟫_ℝ = 0 := by
  have hg := orthonormal_iff_ite.mp h
  exact ⟨by simpa using hg (0 : Fin 3) 0,by simpa using hg (1 : Fin 3) 1,
    by simpa using hg (0 : Fin 3) 1,by simpa using hg (0 : Fin 3) 2,
    by simpa using hg (1 : Fin 3) 2⟩

private def spin (x y : Space3) (p : Bool) (i : Hel) : ℝ :=
  mixedRestSpinMatrix p x y i.1 i.2

private def reflection (x y : Space3) (i j : Hel) : ℝ :=
  spin x y true i * spin x y true j - spin x y false i * spin x y false j

private def dot (a b : Hel → ℝ) : ℝ := ∑ i, a i * b i

private theorem spin_contract (x y u v : Space3) :
    let p := ⟪x,u⟫_ℝ
    let q := ⟪x,v⟫_ℝ
    let r := ⟪y,u⟫_ℝ
    let s := ⟪y,v⟫_ℝ
    dot (spin x y true) (spin u v true) = (p^2-q^2-r^2+s^2)/2 ∧
    dot (spin x y true) (spin u v false) = p*q-r*s ∧
    dot (spin x y false) (spin u v true) = p*r-q*s ∧
    dot (spin x y false) (spin u v false) = p*s+q*r := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) := by
    rw [← pow_two, Real.sq_sqrt (by norm_num)]
  simp only [dot, spin, Hel, Fintype.sum_prod_type, mixedRestSpinMatrix, Matrix.of_apply,
    ite_true, Bool.false_eq_true, ite_false, div_mul_div_comm, hs,
    sub_mul, add_mul, mul_add, mul_sub, ← Finset.sum_div,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, outer_contract]
  exact ⟨by ring,by ring,by ring,by ring⟩

private theorem reflection_dot (x y u v : Space3) :
    (∑ i, ∑ j, reflection x y i j * reflection u v i j) =
      dot (spin x y true) (spin u v true)^2 - dot (spin x y true) (spin u v false)^2 -
      dot (spin x y false) (spin u v true)^2 + dot (spin x y false) (spin u v false)^2 := by
  have h (a b : Hel → ℝ) :
      (∑ i, ∑ j, a i * a j * (b i * b j)) = dot a b ^ 2 := by
    simp_rw [show ∀ i j, a i * a j * (b i * b j) = a i * b i * (a j * b j) by
      intro i j; ring, ← Finset.mul_sum, ← Finset.sum_mul]
    exact (pow_two _).symm
  simp only [reflection, sub_mul, mul_sub, Finset.sum_sub_distrib,h]
  ring

private theorem reflection_polynomial (p q r s : ℝ)
    (h₁ : p*p+q*q = 1) (h₂ : p*p+r*r = 1) (h₃ : q*q+s*s = 1)
    (h₄ : p*r+q*s = 0) (h₅ : p*q+r*s = 0) :
    ((p^2-q^2-r^2+s^2)/2)^2 - (p*q-r*s)^2 - (p*r-q*s)^2 + (p*s+q*r)^2 =
      2*(1-8*p^2*(1-p^2)) := by
  have hq : q^2 = 1-p^2 := by nlinarith only [h₁]
  have hr : r^2 = 1-p^2 := by nlinarith only [h₂]
  have hs : s^2 = p^2 := by nlinarith only [h₁,h₃]
  have hps : (p*s+q*r)^2 = (2*p^2-1)^2 := by
    calc
      _ = p^2*s^2 + q^2*r^2 + 2*(p*q)*(r*s) := by ring
      _ = p^2*s^2 + q^2*r^2 - 2*p^2*q^2 := by
        rw [show r*s = -(p*q) by linarith only [h₅]]
        ring
      _ = _ := by rw [hs,hq,hr]; ring
  rw [hps, show p*q-r*s = 2*(p*q) by linarith only [h₅],
    show p*r-q*s = 2*(p*r) by linarith only [h₄]]
  simp only [mul_pow, hq, hr, hs]
  ring

/-- Both helicity slots are summed in the ordered Cartesian basis. -/
theorem subleadingScreenGram (x y u v l : Space3) (h : Orthonormal ℝ ![x,y,l])
    (k : Orthonormal ℝ ![u,v,l]) :
    (∑ i : Hel, ∑ j : Hel,
      (mixedRestSpinMatrix true x y i.1 i.2 * mixedRestSpinMatrix true x y j.1 j.2 -
        mixedRestSpinMatrix false x y i.1 i.2 * mixedRestSpinMatrix false x y j.1 j.2) *
      (mixedRestSpinMatrix true u v i.1 i.2 * mixedRestSpinMatrix true u v j.1 j.2 -
        mixedRestSpinMatrix false u v i.1 i.2 * mixedRestSpinMatrix false u v j.1 j.2)) =
      2*(1-8*⟪x,u⟫_ℝ^2*(1-⟪x,u⟫_ℝ^2)) := by
  change (∑ i, ∑ j, reflection x y i j * reflection u v i j) = _
  obtain ⟨h₁,h₂,h₃,h₄⟩ := spin_contract x y u v
  rw [reflection_dot, h₁,h₂,h₃,h₄]
  obtain ⟨hxx,_,hxy,hxl,_⟩ := screen_edges x y l h
  obtain ⟨huu,hvv,huv,hul,hvl⟩ := screen_edges u v l k
  apply reflection_polynomial
  · exact (screen_resolve u v l x x k hxl).trans hxx
  · simpa only [real_inner_comm u x, real_inner_comm u y] using
      (screen_resolve x y l u u h hul).trans huu
  · simpa only [real_inner_comm v x, real_inner_comm v y] using
      (screen_resolve x y l v v h hvl).trans hvv
  · exact (screen_resolve u v l x y k hxl).trans hxy
  · simpa only [real_inner_comm u x, real_inner_comm u y,
      real_inner_comm v x, real_inner_comm v y] using
      (screen_resolve x y l u v h hul).trans huv

end QG.Scalar.Scattering
