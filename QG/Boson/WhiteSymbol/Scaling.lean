import QG.Boson.Symbol
import QG.Boson.DyadicBound
import QG.Boson.PlaneSquare

/-! Whitening the component-resolved Fourier cubic. -/

noncomputable section
open MeasureTheory

namespace QG.Boson.WhiteSymbol
open ScalarModel

private def legScale (c : Constants) (k : Shell 3) : ℝ :=
  ∏ j, Real.sqrt (c.hbar * ‖k j‖ / 2)

private def constantScale (c : Constants) : ℝ := Real.sqrt (c.hbar / 2) ^ 3

private theorem constantScale_pos (c : Constants) : 0 < constantScale c := by
  have h := c.quantum
  unfold constantScale
  positivity

private theorem legScale_eq (c : Constants) (k : Shell 3) :
    legScale c k = constantScale c * Real.sqrt (∏ j, ‖k j‖) := by
  have h : 0 ≤ c.hbar / 2 := by have := c.quantum; positivity
  have hleg (j : Fin 3) : Real.sqrt (c.hbar * ‖k j‖ / 2) =
      Real.sqrt (c.hbar / 2) * Real.sqrt ‖k j‖ := by
    rw [show c.hbar * ‖k j‖ / 2 = (c.hbar / 2) * ‖k j‖ by ring, Real.sqrt_mul h]
  unfold legScale constantScale
  simp_rw [hleg]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.sqrt_prod _ (fun _ _ => norm_nonneg _)]

def scaledSymbol (c : Constants) (cut : ShearCut) (T : Shell 3 → Spins 3 → ℂ)
    (k : Shell 3) (a : Spins 3) : ℂ :=
  (↑(cut.weight k * legScale c k) : ℂ) * T k a

theorem measurable_scaledSymbol (c : Constants) (cut : ShearCut)
    {T : Shell 3 → Spins 3 → ℂ} (hT : ∀ a, Measurable (fun k => T k a)) (a : Spins 3) :
    Measurable (fun k => scaledSymbol c cut T k a) := by
  have hm : Measurable (legScale c) := Finset.measurable_fun_prod _ fun j _ =>
    Measurable.sqrt ((measurable_const.mul (measurable_norm.comp (measurable_pi_apply j))).div_const 2)
  exact ((measurable_weight cut).mul hm).complex_ofReal.mul (hT a)

private theorem sqrt_mul_radius_div (R P : ℝ) (hP : 0 < P) :
    Real.sqrt P * (R / P) = R / Real.sqrt P := by
  rw [← mul_div_assoc, mul_comm (Real.sqrt P) R]
  apply (div_eq_div_iff hP.ne' (Real.sqrt_pos.2 hP).ne').2
  rw [mul_assoc, Real.mul_self_sqrt hP.le]

theorem scaledSymbol_bound (c : Constants) {T : Shell 3 → Spins 3 → ℂ} {C D : ℝ}
    (hC : 0 < C) (hD : 0 < D)
    (hT : ∀ k, (∀ j, k j ≠ 0) → ∀ a, ‖T k a‖ ≤ C * (∑ j, ‖k j‖) / ∏ j, ‖k j‖)
    (hdyadic : ∀ (cut : ShearCut) (k : Shell 3) (i : Fin 3),
      cut.weight k * (∑ j, ‖k j‖) / Real.sqrt (∏ j, ‖k j‖) ≤
        D * shellMajorant cut.first (k i)) :
    ∃ B : ℝ, 0 < B ∧ ∀ (cut : ShearCut) (k : Shell 3) (a : Spins 3) (i : Fin 3),
      ‖scaledSymbol c cut T k a‖ ≤ B * shellMajorant cut.first (k i) := by
  let H := constantScale c
  have hH : 0 < H := constantScale_pos c
  refine ⟨H * C * D, by positivity, fun cut k a i => ?_⟩
  by_cases hw : cut.weight k = 0
  · simp only [scaledSymbol, hw, zero_mul, Complex.ofReal_zero, norm_zero]
    exact mul_nonneg (by positivity) (shellMajorant_nonneg cut.first (k i))
  let P := ∏ j, ‖k j‖
  let R := ∑ j, ‖k j‖
  have hk := (weight_small cut k hw).2
  have hP : 0 < P := Finset.prod_pos fun j _ => norm_pos_iff.mpr (hk j)
  have hw₀ : 0 ≤ cut.weight k := (weight_bounds cut k).1
  have he : 0 ≤ cut.weight k * (H * Real.sqrt P) :=
    mul_nonneg hw₀ (mul_nonneg hH.le (Real.sqrt_nonneg _))
  have h := hT k hk a
  change ‖T k a‖ ≤ C * R / P at h
  rw [scaledSymbol, norm_mul, Complex.norm_real, legScale_eq, Real.norm_of_nonneg he]
  calc
    _ ≤ cut.weight k * (H * Real.sqrt P) * (C * R / P) :=
      mul_le_mul_of_nonneg_left h he
    _ = (H * C) * (cut.weight k * R / Real.sqrt P) := by
      calc
        _ = (H * C) * (cut.weight k * (Real.sqrt P * (R / P))) := by ring
        _ = _ := by rw [sqrt_mul_radius_div R P hP, mul_div_assoc]
    _ ≤ (H * C) * (D * shellMajorant cut.first (k i)) :=
      mul_le_mul_of_nonneg_left (hdyadic cut k i) (by positivity)
    _ = _ := by ring

def spinProduct (f : Amp) (k : Shell 3) (a : Spins 3) : ℂ :=
  ∏ j, f (k j) (a j)

theorem spinTriple_diagonal (K : Shell 3 → Spins 3 → ℂ) (f : Amp)
    (a : Spins 3) (p : Space3 × Space3) :
    spinTriple (a 0) (a 1) (a 2) (fun k => K k a) f f f p =
      K (planeTriple p) a * spinProduct f (planeTriple p) a := by
  simp only [spinTriple, spinProduct, Fin.prod_univ_three, mul_assoc]
  rfl

private theorem spinProduct_white (c : Constants) (f : Amp) (k : Shell 3) (a : Spins 3) :
    spinProduct (white c.hbar f) k a = (legScale c k : ℂ) * spinProduct f k a := by
  simp only [spinProduct, white, legScale, Finset.prod_mul_distrib, Complex.ofReal_prod]

theorem cutDensity_scaledSymbol (c : Constants) (cut : ShearCut)
    {T : Shell 3 → Spins 3 → ℂ}
    (hT : ∀ k, (∀ j, k j ≠ 0) → ∀ v : Amp, cubicKernel c v k = ∑ a, T k a * spinProduct v k a)
    (f : Amp) (p : Space3 × Space3) :
    cutDensity c cut (white c.hbar f) p =
      ∑ a : Spins 3, spinTriple (a 0) (a 1) (a 2) (fun k => scaledSymbol c cut T k a) f f f p := by
  let k := planeTriple p
  simp_rw [spinTriple_diagonal (scaledSymbol c cut T) f]
  change (cut.weight k : ℂ) * cubicKernel c (white c.hbar f) k =
    ∑ a : Spins 3, scaledSymbol c cut T k a * spinProduct f k a
  by_cases hw : cut.weight k = 0
  · simp [scaledSymbol, hw]
  rw [hT k (weight_small cut k hw).2, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [spinProduct_white]
  simp only [scaledSymbol, Complex.ofReal_mul]
  ring

end QG.Boson.WhiteSymbol
