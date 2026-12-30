import QG.ScalarModel.CollisionInput
import QG.Scalar.Scattering.LateTime.Angles.LateLocalFactors

/-! Local two-point bounds for the real part of the exact loop input. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

private def lateLoopSlots (ξ r : ℝ) : Fin 3 → ℝ := ![ξ, -ξ*r, -ξ*(1-r)]

private def lateLoopLog (a : Fin 3 → ℝ) (μ : ℝ) (i : Fin 3) : ℝ :=
  Real.log (|a i| / μ^2)

private def lateLoopBranch (i : Fin 3) : ℝ := if i = 0 then -Real.pi else 0

private def lateLoopQuadraticCoeff (a : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  (a i ^ 4 + a j ^ 4) / (8 * a i * a j)

private def lateLoopLinearCoeff (a : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (163 * (a (i+1)^2 + a (i+2)^2) + 43 * a (i+1) * a (i+2)) / 960

private def lateLoopReal (ξ r μ C : ℝ) : ℝ :=
  let a := lateLoopSlots ξ r
  let L := lateLoopLog a μ
  (-16 : ℝ) * (∑ i, ∑ j, if i < j then lateLoopQuadraticCoeff a i j *
    ((L i - L j)^2 - (lateLoopBranch i - lateLoopBranch j)^2) else 0) -
    32 * (∑ i, lateLoopLinearCoeff a i * L i) + C * (∑ i, a i ^ 2)

private theorem lateLoopReal_eq {ξ r μ C : ℝ} (hξ : 0 < ξ) (hr : 0 < r) (hu : 0 < 1-r) :
    (loopInput ξ r μ C).re = lateLoopReal ξ r μ C := by
  let a := lateLoopSlots ξ r
  let L (i : Fin 3) : ℂ :=
    (lateLoopLog a μ i : ℂ) - if 0 < a i then Complex.I * Real.pi else 0
  have hn₁ : -ξ*r < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hξ) hr
  have hn₂ : -ξ*(1-r) < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hξ) hu
  have hs (i : Fin 3) : 0 < a i ↔ i = 0 := by
    fin_cases i <;> norm_num [a, lateLoopSlots, hξ, hr.le, (sub_pos.mp hu).le]
  have hLre (i) : (L i).re = lateLoopLog a μ i := by
    simp only [L, Complex.sub_re, Complex.ofReal_re, apply_ite Complex.re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, Complex.zero_re, ite_self]
  have hLim (i) : (L i).im = lateLoopBranch i := by
    simp only [L, Complex.sub_im, Complex.ofReal_im, apply_ite Complex.im, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, one_mul, zero_add, Complex.zero_im,
      hs, lateLoopBranch]
    split_ifs <;> simp
  have hTerm (i j : Fin 3) :
      (if i < j then (lateLoopQuadraticCoeff a i j : ℂ) * (L i - L j)^2 else 0).re =
        if i < j then lateLoopQuadraticCoeff a i j *
          ((lateLoopLog a μ i - lateLoopLog a μ j)^2 -
            (lateLoopBranch i - lateLoopBranch j)^2) else 0 := by
    split_ifs
    · simp only [pow_two, Complex.mul_re, Complex.sub_re, Complex.sub_im, hLre, hLim,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    · exact Complex.zero_re
  change ((-16 : ℂ) *
    (∑ i, ∑ j, if i < j then (lateLoopQuadraticCoeff a i j : ℂ) * (L i - L j)^2 else 0) -
    (32 : ℂ) * (∑ i, (lateLoopLinearCoeff a i : ℂ) * L i) +
    (C : ℂ) * ((∑ i, a i ^ 2 : ℝ) : ℂ)).re = _
  rw [show (-16 : ℂ) = ((-16 : ℝ) : ℂ) by norm_num,
    show (32 : ℂ) = ((32 : ℝ) : ℂ) by norm_num]
  simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum,
    hTerm, hLre, Complex.ofReal_re, lateLoopReal, a]

private theorem lateLoopPositiveNear {X : Type} [NormedAddCommGroup X]
    {S : ℝ → Set X} {f : ℝ → X → ℝ} (h : LateLocal S f) (hf : LateFloor S f) :
    ∃ n : ℕ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ S ε, ∀ y, ‖x-y‖ ≤ ε^n → 0 < f ε y := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨k, hk⟩ := hf
  refine ⟨m+k+1, ?_⟩
  filter_upwards [hm, hk, Ioo_mem_nhdsGT one_pos] with ε hl hf hε x hx y hy
  have hclose := hy.trans (pow_le_pow_of_le_one hε.1.le hε.2.le (by omega : m ≤ m+k+1))
  have hdiff : ‖f ε x - f ε y‖ < ε^k := calc
    _ ≤ (ε^m)⁻¹ * ‖x-y‖ := (hl x hx y hclose).diff
    _ ≤ (ε^m)⁻¹ * ε^(m+k+1) := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr (pow_nonneg hε.1.le _))
    _ = ε^k * ε := by
      rw [pow_succ, pow_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_pos hε.1 _).ne', one_mul]
    _ < ε^k := mul_lt_of_lt_one_right (pow_pos hε.1 _) hε.2
  have hside := (le_abs_self (f ε x - f ε y)).trans_lt
    (by simpa only [Real.norm_eq_abs] using hdiff)
  linarith only [hside, hf x hx]

theorem LateLocal.loop_re {X : Type} [NormedAddCommGroup X] {S : ℝ → Set X}
    {ξ r : ℝ → X → ℝ} (A : CollisionData)
    (hξ : LateLocal S ξ) (hr : LateLocal S r)
    (hf : LateFloor S ξ) (hg : LateFloor S r) (hu : LateFloor S (fun ε x => 1-r ε x)) :
    LateLocal S (fun ε x => (loopInput (ξ ε x) (r ε x) A.μ A.contact).re) := by
  let a (i : Fin 3) (ε : ℝ) (x : X) := lateLoopSlots (ξ ε x) (r ε x) i
  let L (i : Fin 3) (ε : ℝ) (x : X) := lateLoopLog (lateLoopSlots (ξ ε x) (r ε x)) A.μ i
  have hv : LateLocal S (fun ε x => 1-r ε x) := (LateLocal.const 1).sub hr
  have ha (i : Fin 3) : LateLocal S (a i) := by
    fin_cases i
    · simpa [a, lateLoopSlots] using hξ
    · simpa [a, lateLoopSlots] using hξ.neg.mul hr
    · simpa [a, lateLoopSlots] using hξ.neg.mul hv
  have haInv (i : Fin 3) : LateLocal S (fun ε x => (a i ε x)⁻¹) := by
    fin_cases i
    · simpa [a, lateLoopSlots] using hξ.inv hf
    · simpa [a, lateLoopSlots, neg_mul, inv_neg] using ((hξ.mul hr).inv (hf.mul hg)).neg
    · simpa [a, lateLoopSlots, neg_mul, inv_neg] using ((hξ.mul hv).inv (hf.mul hu)).neg
  have haFloor (i : Fin 3) : LateFloor S (fun ε x => |a i ε x|) := by
    fin_cases i
    · exact hf.mono (fun _ _ _ => le_abs_self _)
    · simpa [a, lateLoopSlots, neg_mul, abs_neg] using
        (hf.mul hg).mono (fun _ _ _ => le_abs_self _)
    · simpa [a, lateLoopSlots, neg_mul, abs_neg] using
        (hf.mul hu).mono (fun _ _ _ => le_abs_self _)
  have hL (i : Fin 3) : LateLocal S (L i) :=
    ((ha i).abs.div_const (A.μ^2)).log ((haFloor i).div_const (pow_pos A.small.1 2))
  have hQuadratic (i j : Fin 3) :
      LateLocal S (fun ε x => lateLoopQuadraticCoeff (lateLoopSlots (ξ ε x) (r ε x)) i j) := by
    simpa only [lateLoopQuadraticCoeff, a, div_eq_mul_inv, mul_inv] using
      (((ha i).pow 4).add ((ha j).pow 4)).mul
        (((LateLocal.const ((8 : ℝ)⁻¹)).mul (haInv i)).mul (haInv j))
  have hLinear (i : Fin 3) :
      LateLocal S (fun ε x => lateLoopLinearCoeff (lateLoopSlots (ξ ε x) (r ε x)) i) :=
    (((LateLocal.const 163).mul (((ha (i+1)).pow 2).add ((ha (i+2)).pow 2))).add
      (((LateLocal.const 43).mul (ha (i+1))).mul (ha (i+2)))).div_const 960
  have hFirst (i j : Fin 3) :
      LateLocal S (fun ε x => if i < j then
        lateLoopQuadraticCoeff (lateLoopSlots (ξ ε x) (r ε x)) i j *
          ((L i ε x - L j ε x)^2 - (lateLoopBranch i - lateLoopBranch j)^2) else 0) := by
    by_cases hij : i < j
    · simpa only [ite_eq_left hij] using (hQuadratic i j).mul
        ((((hL i).sub (hL j)).pow 2).sub (LateLocal.const ((lateLoopBranch i - lateLoopBranch j)^2)))
    · simpa only [ite_eq_right hij] using (LateLocal.const (S := S) (0 : ℝ))
  have hReal : LateLocal S (fun ε x => lateLoopReal (ξ ε x) (r ε x) A.μ A.contact) :=
    (((LateLocal.const (-16)).mul (LateLocal.sum Finset.univ fun i =>
      LateLocal.sum Finset.univ (hFirst i))).sub
      ((LateLocal.const 32).mul (LateLocal.sum Finset.univ fun i =>
        (hLinear i).mul (hL i)))).add
      ((LateLocal.const A.contact).mul (LateLocal.sum Finset.univ fun i => (ha i).pow 2))
  obtain ⟨a₀, ha₀⟩ := hReal.grow
  obtain ⟨b, hb⟩ := lateLoopPositiveNear hξ hf
  obtain ⟨d, hd⟩ := lateLoopPositiveNear hr hg
  obtain ⟨e, he⟩ := lateLoopPositiveNear hv hu
  let n := a₀+b+d+e
  refine ⟨n, ?_⟩
  filter_upwards [ha₀ n (by dsimp [n]; omega), hb, hd, he, Ioc_mem_nhdsGT one_pos]
    with ε hsec hb hd he hε x hx y hy
  have hEq (z : X) (hz : ‖x-z‖ ≤ ε^n) :
      (loopInput (ξ ε z) (r ε z) A.μ A.contact).re = lateLoopReal (ξ ε z) (r ε z) A.μ A.contact := by
    have hnear {k : ℕ} (hk : k ≤ n) : ‖x-z‖ ≤ ε^k :=
      hz.trans (pow_le_pow_of_le_one hε.1.le hε.2 hk)
    exact lateLoopReal_eq (hb x hx z (hnear (by dsimp [n]; omega)))
      (hd x hx z (hnear (by dsimp [n]; omega))) (he x hx z (hnear (by dsimp [n]; omega)))
  rw [hEq x (by rw [sub_self, norm_zero]; exact pow_nonneg hε.1.le _), hEq y hy]
  exact hsec x hx y hy

end QG.Scalar.Scattering
