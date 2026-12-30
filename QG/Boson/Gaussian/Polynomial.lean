import QG.Boson.Gaussian.Polynomial.Moments

/-! The affine quadratic Wick polynomial and its Gaussian norm and character. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace QG.Boson
open GaussianPolynomial

variable {n : ℕ}

def wickLinear (u x : Fin n → ℝ) : ℝ := ∑ i, u i * x i

def wickPoly (B : Fin n → Fin n → ℝ) (u : Fin n → ℝ) (r : ℝ) (x : Fin n → ℝ) : ℝ :=
  wickQuad B x + wickLinear u x + r

private theorem coordinate_mem (i : Fin n) :
    MemLp (fun x : Fin n → ℝ => x i) 2 (gaussLaw 0) :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving
    (measurePreserving_eval (μ := fun _ : Fin n => gaussianReal 0 1) i)

private theorem coordinate_int (i : Fin n) :
    Integrable (fun x : Fin n → ℝ => x i) (gaussLaw 0) :=
  (coordinate_mem i).integrable (by norm_num)

private theorem coordinate_mul_int (i j : Fin n) :
    Integrable (fun x : Fin n → ℝ => x i * x j) (gaussLaw 0) :=
  (coordinate_mem i).integrable_mul (coordinate_mem j)

theorem wickLinear_mem (u : Fin n → ℝ) : MemLp (wickLinear u) 2 (gaussLaw 0) :=
  memLp_finsetSum _ fun i _ => (coordinate_mem i).const_mul (u i)

theorem wickPoly_mem (B : Fin n → Fin n → ℝ) (u : Fin n → ℝ) (r : ℝ) :
    MemLp (wickPoly B u r) 2 (gaussLaw 0) :=
  ((wickQuad_mem B).add (wickLinear_mem u)).add (memLp_const r)

private def weightedIntegral (a : Fin n → ℝ) (F : (Fin n → ℝ) → ℝ) : ℂ :=
  ∫ x, gaussChar a x * (F x : ℂ) ∂gaussLaw 0

private theorem weighted_integrable (a : Fin n → ℝ) {F : (Fin n → ℝ) → ℝ}
    (hF : Integrable F (gaussLaw 0)) :
    Integrable (fun x => gaussChar a x * (F x : ℂ)) (gaussLaw 0) := by
  have hm : ∀ x, ‖gaussChar a x‖ = 1 := by
    intro x
    have he : -Complex.I * (↑(∑ i, a i * x i : ℝ) : ℂ) =
        (↑(-(∑ i, a i * x i : ℝ)) : ℂ) * Complex.I := by push_cast; ring
    rw [gaussChar, he, Complex.norm_exp_ofReal_mul_I]
  have hC : Integrable (fun x => (F x : ℂ)) (gaussLaw 0) := hF.ofReal
  apply hF.norm.mono' ((gaussBB a).1.aestronglyMeasurable.mul hC.aestronglyMeasurable)
  exact ae_of_all _ fun x => by simp [hm, Complex.norm_real]

private theorem weighted_add (a : Fin n → ℝ) {F G : (Fin n → ℝ) → ℝ}
    (hF : Integrable F (gaussLaw 0)) (hG : Integrable G (gaussLaw 0)) :
    weightedIntegral a (fun x => F x + G x) = weightedIntegral a F + weightedIntegral a G := by
  simp only [weightedIntegral, Complex.ofReal_add, mul_add]
  exact integral_add (weighted_integrable a hF) (weighted_integrable a hG)

private theorem weighted_sub (a : Fin n → ℝ) {F G : (Fin n → ℝ) → ℝ}
    (hF : Integrable F (gaussLaw 0)) (hG : Integrable G (gaussLaw 0)) :
    weightedIntegral a (fun x => F x - G x) = weightedIntegral a F - weightedIntegral a G := by
  simp only [weightedIntegral, Complex.ofReal_sub, mul_sub]
  exact integral_sub (weighted_integrable a hF) (weighted_integrable a hG)

private theorem weighted_sum {ι : Type*} (a : Fin n → ℝ) (s : Finset ι)
    (F : ι → (Fin n → ℝ) → ℝ) (hF : ∀ i ∈ s, Integrable (F i) (gaussLaw 0)) :
    weightedIntegral a (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, weightedIntegral a (F i) := by
  simp only [weightedIntegral, Complex.ofReal_sum, Finset.mul_sum]
  exact integral_finsetSum _ fun i hi => weighted_integrable a (hF i hi)

private theorem weighted_mul (a : Fin n → ℝ) (c : ℝ) (F : (Fin n → ℝ) → ℝ) :
    weightedIntegral a (fun x => c * F x) = (c : ℂ) * weightedIntegral a F := by
  simp only [weightedIntegral, Complex.ofReal_mul, mul_left_comm (gaussChar a _), integral_const_mul]

private theorem weighted_const (a : Fin n → ℝ) (r : ℝ) :
    weightedIntegral a (fun _ => r) = envelope a * r := by
  rw [weightedIntegral, integral_mul_const, char_zero_mean]

private def centered (i j : Fin n) (x : Fin n → ℝ) : ℝ :=
  x i * x j - if i = j then 1 else 0

private theorem centered_int (i j : Fin n) : Integrable (centered i j) (gaussLaw 0) :=
  (coordinate_mul_int i j).sub (integrable_const _)

private theorem weighted_centered (a : Fin n → ℝ) (i j : Fin n) :
    weightedIntegral a (centered i j) = envelope a * (- (↑(a i * a j : ℝ) : ℂ)) := by
  unfold centered
  rw [weighted_sub a (coordinate_mul_int i j) (integrable_const _), weighted_const]
  change (∫ x, gaussChar a x * ((x i * x j : ℝ) : ℂ) ∂gaussLaw 0) - _ = _
  rw [char_coord_mul]
  by_cases hij : i = j <;> simp [hij]
  ring

private theorem weighted_linear (a u : Fin n → ℝ) :
    weightedIntegral a (wickLinear u) = envelope a * (-Complex.I * ↑(wickLinear u a)) := by
  change weightedIntegral a (fun x => ∑ i, u i * x i) = _
  rw [weighted_sum a _ _ (fun i _ => (coordinate_int i).const_mul (u i))]
  simp_rw [weighted_mul, show ∀ i : Fin n,
    weightedIntegral a (fun x => x i) = envelope a * (-Complex.I * a i) from char_coord a]
  simp only [wickLinear, Complex.ofReal_sum, Finset.mul_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem weighted_quad (a : Fin n → ℝ) (B : Fin n → Fin n → ℝ) :
    weightedIntegral a (wickQuad B) = envelope a * (- ↑(∑ i, ∑ j, B i j * (a i * a j) : ℝ)) := by
  change weightedIntegral a (fun x => ∑ i, ∑ j, B i j * centered i j x) = _
  rw [weighted_sum a _ _ (fun i _ => integrable_finsetSum _ fun j _ =>
    (centered_int i j).const_mul (B i j))]
  simp_rw [weighted_sum a _ _ (fun j _ => (centered_int _ j).const_mul _),
    weighted_mul, weighted_centered]
  simp only [Complex.ofReal_sum, ← Finset.sum_neg_distrib, Finset.mul_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem wickPoly_char (B : Fin n → Fin n → ℝ) (u : Fin n → ℝ) (r : ℝ) (a : Fin n → ℝ) :
    (∫ x, gaussChar a x * (wickPoly B u r x : ℂ) ∂gaussLaw 0) =
      Complex.exp (-(↑(∑ i, a i ^ 2 : ℝ) : ℂ) / 2) *
        ((r : ℂ) - Complex.I * ↑(wickLinear u a) - ↑(∑ i, ∑ j, B i j * (a i * a j))) := by
  let hQ := (wickQuad_mem B).integrable (by norm_num)
  let hL := (wickLinear_mem u).integrable (by norm_num)
  have hQL : Integrable (fun x => wickQuad B x + wickLinear u x) (gaussLaw 0) := hQ.add hL
  change weightedIntegral a (wickPoly B u r) = _
  unfold wickPoly
  rw [weighted_add a hQL (integrable_const _), weighted_add a hQ hL,
    weighted_quad, weighted_linear, weighted_const, envelope]
  ring

private theorem coordinate_integral_mul (i j : Fin n) :
    (∫ x : Fin n → ℝ, x i * x j ∂gaussLaw 0) = if i = j then 1 else 0 := by
  have hc : (∫ x : Fin n → ℝ, ((x i * x j : ℝ) : ℂ) ∂gaussLaw 0) =
      if i = j then 1 else 0 := by
    simpa only [gaussZero, Pi.one_apply, one_mul, Pi.zero_apply, mul_zero, Complex.ofReal_zero,
      sub_zero, envelope, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero,
      neg_zero, zero_div, Complex.exp_zero] using char_coord_mul (0 : Fin n → ℝ) i j
  rw [integral_complex_ofReal] at hc
  apply Complex.ofReal_injective
  exact hc.trans (by split <;> simp)

private theorem wickLinear_sq (u : Fin n → ℝ) :
    (∫ x, wickLinear u x ^ 2 ∂gaussLaw 0) = ∑ i, u i ^ 2 := by
  have he (x : Fin n → ℝ) : wickLinear u x ^ 2 =
      ∑ i, ∑ j, (u i * u j) * (x i * x j) := by
    simp only [wickLinear, pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hi (i j : Fin n) : Integrable (fun x => (u i * u j) * (x i * x j)) (gaussLaw 0) :=
    (coordinate_mul_int i j).const_mul _
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j), integral_const_mul, coordinate_integral_mul]
  simp [mul_ite, pow_two]

private theorem gaussian_neg_preserving :
    MeasurePreserving (fun x : Fin n → ℝ => -x) (gaussLaw 0) (gaussLaw 0) := by
  refine measurePreserving_pi (fun _ : Fin n => gaussianReal 0 1) _
    (f := fun _ x => -x) (fun _ => ⟨measurable_neg, ?_⟩)
  simpa only [neg_zero, Pi.zero_apply] using gaussianReal_map_neg (μ := 0) (v := 1)

private theorem gaussian_odd_zero {F : (Fin n → ℝ) → ℝ}
    (hF : AEStronglyMeasurable F (gaussLaw 0)) (ho : ∀ x, F (-x) = -F x) :
    (∫ x, F x ∂gaussLaw 0) = 0 := by
  have hN := gaussian_neg_preserving (n := n)
  have hi := integral_map hN.measurable.aemeasurable (hN.map_eq.symm ▸ hF)
  rw [hN.map_eq] at hi
  simp_rw [ho, integral_neg] at hi
  linarith

private theorem wick_mean_zero (B : Fin n → Fin n → ℝ) (u : Fin n → ℝ) :
    (∫ x, wickQuad B x + wickLinear u x ∂gaussLaw 0) = 0 := by
  have h := wickPoly_char B u 0 (0 : Fin n → ℝ)
  simp only [gaussZero, Pi.one_apply, one_mul, wickPoly, add_zero, integral_complex_ofReal] at h
  apply Complex.ofReal_eq_zero.mp
  simpa [wickLinear] using h

theorem wickPoly_sq (B : Fin n → Fin n → ℝ) (u : Fin n → ℝ) (r : ℝ)
    (hs : ∀ i j, B i j = B j i) :
    (∫ x, wickPoly B u r x ^ 2 ∂gaussLaw 0) =
      2 * (∑ i, ∑ j, B i j ^ 2) + (∑ i, u i ^ 2) + r ^ 2 := by
  let F := wickQuad B
  let G := wickLinear u
  have hF : MemLp F 2 (gaussLaw 0) := wickQuad_mem B
  have hG : MemLp G 2 (gaussLaw 0) := wickLinear_mem u
  have hc : (∫ x, F x * G x ∂gaussLaw 0) = 0 := by
    apply gaussian_odd_zero (hF.aestronglyMeasurable.mul hG.aestronglyMeasurable)
    intro x
    have he : F (-x) = F x := by simp [F, wickQuad]
    have ho : G (-x) = -G x := by simp [G, wickLinear, Finset.sum_neg_distrib]
    change F (-x) * G (-x) = -(F x * G x)
    rw [he, ho, mul_neg]
  have he (x : Fin n → ℝ) : wickPoly B u r x ^ 2 =
      (F x ^ 2 + G x ^ 2 + r^2 + 2 * (F x * G x)) + (2*r) * (F x + G x) := by
    unfold wickPoly
    dsimp [F, G]
    ring
  have hFG : Integrable (fun x => F x + G x) (gaussLaw 0) := (hF.add hG).integrable (by norm_num)
  have hm : Integrable (fun x => F x ^ 2 + G x ^ 2) (gaussLaw 0) :=
    hF.integrable_sq.add hG.integrable_sq
  have hp : Integrable (fun x => F x ^ 2 + G x ^ 2 + r^2) (gaussLaw 0) :=
    hm.add (integrable_const _)
  have hcross : Integrable (fun x => 2 * (F x * G x)) (gaussLaw 0) :=
    (hF.integrable_mul hG).const_mul (2 : ℝ)
  have hy : Integrable (fun x => (2*r) * (F x + G x)) (gaussLaw 0) := hFG.const_mul (2*r)
  have hleft : Integrable (fun x => F x ^ 2 + G x ^ 2 + r^2 + 2 * (F x * G x)) (gaussLaw 0) :=
    hp.add hcross
  simp_rw [he]
  rw [integral_add hleft hy, integral_add hp hcross,
    integral_add hm (integrable_const _), integral_add hF.integrable_sq hG.integrable_sq,
    integral_const_mul, integral_const_mul, hc,
    show (∫ x, F x + G x ∂gaussLaw 0) = 0 from wick_mean_zero B u,
    show (∫ x, F x ^ 2 ∂gaussLaw 0) = _ from wickQuad_sq B hs,
    show (∫ x, G x ^ 2 ∂gaussLaw 0) = _ from wickLinear_sq u]
  simp

end QG.Boson
