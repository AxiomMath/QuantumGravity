import QG.Spectral.MatrixForms

/-! Finite coercive systems and their weighted solution estimate. -/

noncomputable section
open scoped BigOperators ComplexConjugate

namespace QG.Spectral

variable {ι : Type}

theorem finiteMatrixForm_of_solution {s : Finset ι} {T : ι → ι → ℂ}
    {u f : ι → ℂ} (h : ∀ i ∈ s, ∑ j ∈ s, T i j * u j = f i) (v : ι → ℂ) :
    finiteMatrixForm s T v u = ∑ i ∈ s, conj (v i) * f i := by
  simp only [finiteMatrixForm, mul_assoc, ← Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [h i hi]

private theorem finiteCoerciveSolve (s : Finset ι) (T : ι → ι → ℂ) (d : ι → ℝ)
    (hd : ∀ i, 0 < d i) {c : ℝ} (hc : 0 < c)
    (hcoerce : ∀ u : ι → ℂ, c * (∑ i ∈ s, d i * ‖u i‖ ^ 2) ≤ (finiteMatrixForm s T u u).re)
    (f : ι → ℂ) : ∃ u : ι → ℂ, ∀ i ∈ s, ∑ j ∈ s, T i j * u j = f i := by
  classical
  let extend (x : s → ℂ) (i : ι) := if hi : i ∈ s then x ⟨i, hi⟩ else 0
  let M : (s → ℂ) →ₗ[ℂ] (s → ℂ) :=
    { toFun := fun x i => ∑ j ∈ s, T i j * extend x j
      map_add' := fun x y => by
        funext i
        change (∑ j ∈ s, T i j * extend (x + y) j) =
          (∑ j ∈ s, T i j * extend x j) + ∑ j ∈ s, T i j * extend y j
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j hj => by simp [extend, hj, mul_add]
      map_smul' := fun a x => by
        funext i
        change (∑ j ∈ s, T i j * extend (a • x) j) = a * ∑ j ∈ s, T i j * extend x j
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj => by simp [extend, hj, mul_left_comm] }
  have hinj : Function.Injective M := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    have hx0 : M x = 0 := hx
    have hsol (i : ι) (hi : i ∈ s) : ∑ j ∈ s, T i j * extend x j = 0 :=
      congrFun hx0 ⟨i, hi⟩
    have hform : finiteMatrixForm s T (extend x) (extend x) = 0 := by
      simp [finiteMatrixForm_of_solution (f := 0) hsol (extend x)]
    have hsum : ∑ i ∈ s, d i * ‖extend x i‖ ^ 2 ≤ 0 := by
      have h := hcoerce (extend x)
      rw [hform, Complex.zero_re] at h
      apply le_of_mul_le_mul_left _ hc
      simpa only [mul_zero] using h
    funext i
    have hi : d i * ‖extend x i‖ ^ 2 ≤ 0 :=
      (Finset.single_le_sum (f := fun j => d j * ‖extend x j‖ ^ 2)
        (fun j _ => mul_nonneg (hd j).le (sq_nonneg _)) i.property).trans hsum
    have hnorm : ‖extend x i‖ ^ 2 ≤ 0 := by
      apply le_of_mul_le_mul_left _ (hd i)
      simpa only [mul_zero] using hi
    have hz : extend x i = 0 :=
      norm_eq_zero.mp (eq_zero_of_pow_eq_zero (le_antisymm hnorm (sq_nonneg _)))
    simpa [extend, i.property] using hz
  obtain ⟨x, hx⟩ := (LinearMap.surjective_of_injective hinj) (fun (i : s) => f i)
  exact ⟨extend x, fun i hi => congrFun hx ⟨i, hi⟩⟩

private theorem scaledYoung {c : ℝ} (hc : 0 < c) (x y : ℝ) :
    x * y ≤ (c / 4) * x ^ 2 + (1 / c) * y ^ 2 := by
  apply le_of_mul_le_mul_left _ hc
  calc
    c * (x * y) ≤ (c * x) ^ 2 / 4 + y ^ 2 := by nlinarith [sq_nonneg (c * x - 2 * y)]
    _ = c * ((c / 4) * x ^ 2 + (1 / c) * y ^ 2) := by field_simp [hc.ne']

private theorem realPair_le (x y : ℂ) : (conj x * y).re ≤ ‖x‖ * ‖y‖ := by
  exact (le_abs_self _).trans (by simpa only [norm_mul, Complex.norm_conj] using
    (Complex.abs_re_le_norm (conj x * y)))

/-- The squared weighted solution bound has this constant for every finite restriction. -/
def finitePowerSolveConstant (c C : ℝ) : ℝ := 2 / c ^ 2 + 2 * C / c ^ 3

theorem finitePowerSolveConstant_nonneg {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    0 ≤ finitePowerSolveConstant c C := by
  unfold finitePowerSolveConstant
  positivity

/-- A finite coercive Hermitian system is solvable with a weighted estimate
whose constant is independent of the finite restriction and the power. -/
theorem finitePowerSolve (s E : Finset ι) (T : ι → ι → ℂ)
    (hT : ∀ m n, conj (T m n) = T n m) (d a : ι → ℝ)
    (ha : ∀ i, 1 ≤ a i) (had : ∀ i, a i ≤ d i)
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (p : ℕ) (hp : 1 ≤ p)
    (hregular : ∀ n ∈ s, n ∉ E →
      ∑ m ∈ s, ‖T m n‖ / d n * ((a m / a n) ^ ((p : ℝ) - 1 / 2) - 1) ^ 2 ≤ c / 2)
    (hexceptional : ∀ n ∈ s, n ∈ E →
      ∑ m ∈ s, ‖T m n‖ * (a m ^ ((p : ℝ) - 1 / 2) - a n ^ ((p : ℝ) - 1 / 2)) ^ 2 ≤ 2 * C)
    (hcoerce : ∀ u : ι → ℂ, c * (∑ i ∈ s, d i * ‖u i‖ ^ 2) ≤ (finiteMatrixForm s T u u).re)
    (f : ι → ℂ) :
    ∃ u : ι → ℂ, (∀ i ∈ s, ∑ j ∈ s, T i j * u j = f i) ∧
      (∑ i ∈ s, ‖(↑(a i ^ p) : ℂ) * u i‖ ^ 2) ≤ finitePowerSolveConstant c C *
        ∑ i ∈ s, ‖(↑(a i ^ (p - 1)) : ℂ) * f i‖ ^ 2 := by
  have hapos (i : ι) : 0 < a i := zero_lt_one.trans_le (ha i)
  have hdpos (i : ι) : 0 < d i := (hapos i).trans_le (had i)
  obtain ⟨u, hu⟩ := finiteCoerciveSolve s T d hdpos hc hcoerce f
  refine ⟨u, hu, ?_⟩
  let U (i : ι) := a i ^ p * ‖u i‖
  let F (i : ι) := a i ^ (p - 1) * ‖f i‖
  have hnorm (i : ι) (k : ℕ) (v : ℂ) : ‖(↑(a i ^ k) : ℂ) * v‖ = a i ^ k * ‖v‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hapos i).le _)]
  simp only [hnorm]
  change (∑ i ∈ s, U i ^ 2) ≤ finitePowerSolveConstant c C * ∑ i ∈ s, F i ^ 2
  set A : ℝ := ∑ i ∈ s, U i ^ 2
  set B : ℝ := ∑ i ∈ s, F i ^ 2
  set V : ℝ := ∑ i ∈ s, ‖u i‖ ^ 2
  set G : ℝ := ∑ i ∈ s, ‖f i‖ ^ 2
  have hbase : c * V ≤ (finiteMatrixForm s T u u).re := by
    apply le_trans _ (hcoerce u)
    apply mul_le_mul_of_nonneg_left _ hc.le
    exact Finset.sum_le_sum fun i _ => le_mul_of_one_le_left (sq_nonneg _) ((ha i).trans (had i))
  have hunweighted : (finiteMatrixForm s T u u).re ≤ (c / 2) * V + (1 / (2 * c)) * G := by
    rw [finiteMatrixForm_of_solution hu, Complex.re_sum]
    dsimp only [V, G]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    calc
      _ ≤ ‖u i‖ * ‖f i‖ := realPair_le _ _
      _ ≤ ((2 * c) / 4) * ‖u i‖ ^ 2 + (1 / (2 * c)) * ‖f i‖ ^ 2 :=
        scaledYoung (by positivity) _ _
      _ = _ := by ring
  have hV : V ≤ (1 / c ^ 2) * G := by
    have h : V * (c / 2) ≤ (1 / (2 * c)) * G := by linarith only [hbase, hunweighted]
    calc
      V ≤ ((1 / (2 * c)) * G) / (c / 2) := (le_div_iff₀ (by positivity)).mpr h
      _ = (1 / c ^ 2) * G := by field_simp [hc.ne']
  have hG : G ≤ B := by
    apply Finset.sum_le_sum
    intro i _
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (ha i))
  have hVB : V ≤ (1 / c ^ 2) * B := hV.trans (mul_le_mul_of_nonneg_left hG (by positivity))
  let b (i : ι) := a i ^ ((p : ℝ) - 1 / 2)
  have hb (i : ι) : 0 < b i := Real.rpow_pos_of_pos (hapos i) _
  let R := 1 + ∑ i ∈ s, b i
  have hR : 0 < R := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ => (hb i).le)
  let w (i : ι) := min (b i) R
  have hw (i : ι) (hi : i ∈ s) : w i = b i := by
    refine min_eq_left ((Finset.single_le_sum (f := b) (fun j _ => (hb j).le) hi).trans ?_)
    exact le_add_of_nonneg_left zero_le_one
  have hwSq (i : ι) (hi : i ∈ s) : w i ^ 2 = a i ^ (p - 1) * a i ^ p := by
    rw [hw i hi]
    calc
      b i ^ 2 = a i ^ (((p : ℝ) - 1 / 2) * 2) := by
        symm
        rw [Real.rpow_mul (hapos i).le]
        exact Real.rpow_natCast _ 2
      _ = a i ^ (p - 1) * a i ^ p := by
        rw [show ((p : ℝ) - 1 / 2) * 2 = ((p - 1 : ℕ) : ℝ) + (p : ℝ) by
          rw [Nat.cast_sub hp, Nat.cast_one]
          ring, Real.rpow_add (hapos i), Real.rpow_natCast, Real.rpow_natCast]
  have hW (i : ι) (hi : i ∈ s) : a i * w i ^ 2 * ‖u i‖ ^ 2 = U i ^ 2 := by
    rw [hwSq i hi, show a i * (a i ^ (p - 1) * a i ^ p) = (a i ^ (p - 1) * a i) * a i ^ p by ring,
      ← pow_succ, Nat.sub_add_cancel hp]
    dsimp [U]
    ring
  have hA : ∑ i ∈ s, a i * w i ^ 2 * ‖u i‖ ^ 2 = A := Finset.sum_congr rfl hW
  let D := ∑ i ∈ s, d i * w i ^ 2 * ‖u i‖ ^ 2
  have hAD : A ≤ D := by
    rw [← hA]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (had i) (sq_nonneg _)) (sq_nonneg _)
  have hreg (n : ι) (hn : n ∈ s) (he : n ∉ E) :
      ∑ m ∈ s, ‖T m n‖ / d n * (b m / b n - 1) ^ 2 ≤ c / 2 := by
    simpa only [b, Real.div_rpow (hapos _).le (hapos n).le] using hregular n hn he
  have hcomm := finiteTruncatedDoubleCommutator s E T hT u b d hb hdpos hR hc hC
    hreg hexceptional
  change |finiteWeightedFormDifference s T u w| ≤ (c / 4) * D + C * V at hcomm
  let wu (i : ι) := (w i : ℂ) * u i
  let wwu (i : ι) := (↑(w i ^ 2) : ℂ) * u i
  have hCo : c * D ≤ (finiteMatrixForm s T wu wu).re := by
    have he (i : ι) : ‖wu i‖ ^ 2 = w i ^ 2 * ‖u i‖ ^ 2 := by
      simp only [wu, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have h := hcoerce wu
    simp_rw [he, ← mul_assoc] at h
    exact h
  have hdiff : (finiteMatrixForm s T wu wu).re - (finiteMatrixForm s T wwu u).re ≤
      (c / 4) * D + C * V := (le_abs_self _).trans hcomm
  have hPair : (finiteMatrixForm s T wwu u).re ≤ (c / 4) * A + (1 / c) * B := by
    rw [finiteMatrixForm_of_solution hu, Complex.re_sum]
    dsimp only [A, B]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    calc
      _ ≤ ‖wwu i‖ * ‖f i‖ := realPair_le _ _
      _ = U i * F i := by
        simp only [wwu, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (w i))]
        rw [hwSq i hi]
        dsimp [U, F]
        ring
      _ ≤ _ := scaledYoung hc _ _
  have hCV : C * V ≤ C * ((1 / c ^ 2) * B) := mul_le_mul_of_nonneg_left hVB hC
  have hfinal : A * (c / 2) ≤ (1 / c) * B + C * ((1 / c ^ 2) * B) := by
    have h := mul_le_mul_of_nonneg_left hAD (show 0 ≤ 3 * c / 4 by positivity)
    linarith only [hCo, hdiff, hPair, hCV, h]
  calc
    A ≤ ((1 / c) * B + C * ((1 / c ^ 2) * B)) / (c / 2) :=
      (le_div_iff₀ (by positivity)).mpr hfinal
    _ = finitePowerSolveConstant c C * B := by
      unfold finitePowerSolveConstant
      field_simp [hc.ne']

end QG.Spectral
