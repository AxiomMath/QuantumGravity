import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.BigOperators.Field

/-! Quantitative replacement of the projected martingale characteristic factors. -/

noncomputable section

open scoped BigOperators

namespace QG.Scalar.Records

private theorem phase_taylor_bound (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - (1 + x * Complex.I - (x : ℂ) ^ 2 / 2)‖ ≤
      4 * |x| ^ 3 := by
  let u : ℂ := x * Complex.I
  have hu : ‖u‖ = |x| := by simp [u, Real.norm_eq_abs]
  by_cases hx : |x| ≤ 1
  · have ht := Complex.norm_exp_sub_sum_le_norm_mul_exp u 3
    have hpoly : (∑ m ∈ Finset.range 3, u ^ m / (m.factorial : ℂ)) =
        1 + x * Complex.I - (x : ℂ) ^ 2 / 2 := by
      norm_num [Finset.sum_range_succ, u, mul_pow, Complex.I_sq]
      ring
    rw [hpoly, hu] at ht
    refine ht.trans ?_
    have he := (Real.exp_le_exp.mpr hx).trans Real.exp_one_lt_three.le
    nlinarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ |x| ^ 3),
      (by positivity : 0 ≤ |x| ^ 3)]
  · have hx₁ : 1 ≤ |x| := le_of_lt (lt_of_not_ge hx)
    have h2 : |x| ≤ |x| ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right hx₁ (abs_nonneg x)]
    have h3 : |x| ^ 2 ≤ |x| ^ 3 := by
      nlinarith only [mul_le_mul_of_nonneg_right hx₁ (sq_nonneg |x|)]
    have hh : ‖(1 : ℂ) + u - (x : ℂ) ^ 2 / 2‖ ≤ 1 + |x| + |x| ^ 2 / 2 := calc
      _ ≤ ‖(1 : ℂ) + u‖ + ‖(x : ℂ) ^ 2 / 2‖ := norm_sub_le _ _
      _ ≤ (‖(1 : ℂ)‖ + ‖u‖) + ‖(x : ℂ) ^ 2 / 2‖ :=
        add_le_add_left (norm_add_le _ _) _
      _ = _ := by simp [hu, norm_pow, Real.norm_eq_abs]
    change ‖Complex.exp u - (1 + u - (x : ℂ) ^ 2 / 2)‖ ≤ _
    calc
      _ ≤ ‖Complex.exp u‖ + ‖(1 : ℂ) + u - (x : ℂ) ^ 2 / 2‖ := norm_sub_le _ _
      _ ≤ 1 + (1 + |x| + |x| ^ 2 / 2) := by
        rw [show ‖Complex.exp u‖ = 1 from Complex.norm_exp_ofReal_mul_I x]
        exact add_le_add_right hh _
      _ ≤ _ := by linarith only [hx₁, h2, h3]

private theorem gaussian_taylor_bound {v : ℝ} (hv : 0 ≤ v) :
    |Real.exp (-v / 2) - (1 - v / 2)| ≤ v ^ 2 := by
  by_cases h : v / 2 ≤ 1
  · have h' : |(-v / 2)| ≤ 1 := by rwa [abs_of_nonpos (by linarith), neg_div, neg_neg]
    have hh := Real.abs_exp_sub_one_sub_id_le h'
    have he : Real.exp (-v / 2) - (1 - v / 2) = Real.exp (-v / 2) - 1 - (-v / 2) := by ring
    rw [he]
    exact hh.trans (by nlinarith only [sq_nonneg v])
  · have hv' : 1 ≤ v / 2 := (lt_of_not_ge h).le
    have hneg : -v / 2 ≤ 0 := by linarith
    have hE := Real.exp_le_one_iff.mpr hneg
    have hpos := Real.exp_nonneg (-v / 2)
    rw [abs_of_nonneg (by linarith only [hpos, hv'])]
    nlinarith only [hE, hv', mul_le_mul_of_nonneg_right hv' hv]

/-- One conditional characteristic factor can be replaced by the prescribed
Gaussian factor, charging the conditional third moment, the variance mismatch,
and the deterministic quadratic Taylor remainder. -/
theorem centeredCharacteristic_gaussian_error {Ω : Type*} [Fintype Ω]
    (p x : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1)
    (hc : ∑ ω, p ω * x ω = 0) {v : ℝ} (hv : 0 ≤ v) :
    ‖(∑ ω, (p ω : ℂ) * Complex.exp ((x ω : ℂ) * Complex.I)) -
        (Real.exp (-v / 2) : ℂ)‖ ≤
      4 * (∑ ω, p ω * |x ω| ^ 3) +
        |(∑ ω, p ω * x ω ^ 2) - v| / 2 + v ^ 2 := by
  let w := ∑ ω, p ω * x ω ^ 2
  let P : ℂ := ∑ ω, (p ω : ℂ) * Complex.exp ((x ω : ℂ) * Complex.I)
  let Q : ℂ := 1 - (w : ℂ) / 2
  let V : ℂ := 1 - (v : ℂ) / 2
  let G : ℂ := Real.exp (-v / 2)
  have hQ : Q = ∑ ω, (p ω : ℂ) *
      (1 + x ω * Complex.I - (x ω : ℂ) ^ 2 / 2) := by
    have hs' : (∑ ω, (p ω : ℂ)) = 1 := by exact_mod_cast hs
    have hc' : (∑ ω, (p ω : ℂ) * x ω) = 0 := by exact_mod_cast hc
    dsimp [Q, w]
    push_cast
    simp only [mul_sub, mul_add, mul_one, ← mul_assoc, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← mul_div_assoc, ← Finset.sum_div, ← Finset.sum_mul, hs', hc',
      zero_mul, add_zero]
  have hsum : ‖P - Q‖ ≤ 4 * ∑ ω, p ω * |x ω| ^ 3 := by
    rw [hQ]
    dsimp [P]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp ω)]
    exact (mul_le_mul_of_nonneg_left (phase_taylor_bound (x ω)) (hp ω)).trans_eq (by ring)
  have hvar : ‖Q - V‖ = |w - v| / 2 := by
    have heq : Q - V = ((-(w - v) / 2 : ℝ) : ℂ) := by
      dsimp [Q, V]
      push_cast
      ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg]
    norm_num
  have hgauss : ‖V - G‖ ≤ v ^ 2 := by
    have heq : V - G = ((1 - v / 2 - Real.exp (-v / 2) : ℝ) : ℂ) := by
      dsimp [V, G]
      push_cast
      ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact gaussian_taylor_bound hv
  change ‖P - G‖ ≤ _
  calc
    _ ≤ ‖P - Q‖ + ‖Q - G‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖P - Q‖ + (‖Q - V‖ + ‖V - G‖) :=
      add_le_add_right (norm_sub_le_norm_sub_add_norm_sub Q V G) ‖P - Q‖
    _ ≤ _ := by dsimp [w] at hvar; linarith only [hsum, hvar, hgauss]

/-- Finite martingale characteristic-function comparison using its conditional
increment laws. The laws may depend on the current history. The past phase
always has modulus one, so replacing a factor costs only its mean error. -/
theorem martingaleCharacteristic_gaussian_error {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1)
    (X : ℕ → Ω → ℝ) (κ Y : ℕ → Ω → Γ → ℝ) (v : ℕ → ℝ) (n : ℕ)
    (hv : ∀ j < n, 0 ≤ v j)
    (hκ : ∀ j < n, ∀ ω γ, 0 ≤ κ j ω γ)
    (hκs : ∀ j < n, ∀ ω, ∑ γ, κ j ω γ = 1)
    (hκm : ∀ j < n, ∀ ω, ∑ γ, κ j ω γ * Y j ω γ = 0)
    (hcond : ∀ j < n,
      (∑ ω, (p ω : ℂ) * Complex.exp
        (((∑ i ∈ Finset.range (j + 1), X i ω : ℝ) : ℂ) * Complex.I)) =
      ∑ ω, (p ω : ℂ) *
        Complex.exp (((∑ i ∈ Finset.range j, X i ω : ℝ) : ℂ) * Complex.I) *
        (∑ γ, (κ j ω γ : ℂ) * Complex.exp ((Y j ω γ : ℂ) * Complex.I))) :
    ‖(∑ ω, (p ω : ℂ) * Complex.exp
        (((∑ i ∈ Finset.range n, X i ω : ℝ) : ℂ) * Complex.I)) -
        (Real.exp (-(∑ j ∈ Finset.range n, v j) / 2) : ℂ)‖ ≤
      ∑ j ∈ Finset.range n,
        ((∑ ω, p ω * (4 * (∑ γ, κ j ω γ * |Y j ω γ| ^ 3) +
          |(∑ γ, κ j ω γ * Y j ω γ ^ 2) - v j| / 2 + v j ^ 2))) := by
  let phase (j : ℕ) (ω : Ω) : ℂ :=
    Complex.exp (((∑ i ∈ Finset.range j, X i ω : ℝ) : ℂ) * Complex.I)
  let A (j : ℕ) := ∑ ω, (p ω : ℂ) * phase j ω
  let G (j : ℕ) : ℂ := (Real.exp (-(∑ i ∈ Finset.range j, v i) / 2) : ℂ)
  let g (j : ℕ) : ℂ := (Real.exp (-v j / 2) : ℂ)
  let err (j : ℕ) (ω : Ω) :=
    4 * (∑ γ, κ j ω γ * |Y j ω γ| ^ 3) +
      |(∑ γ, κ j ω γ * Y j ω γ ^ 2) - v j| / 2 + v j ^ 2
  have hG (j : ℕ) : G (j + 1) = G j * g j := by
    dsimp [G, g]
    rw [Finset.sum_range_succ, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  have hlocal (j : ℕ) (hj : j < n) :
      ‖A (j + 1) - A j * g j‖ ≤ ∑ ω, p ω * err j ω := by
    dsimp only [A]
    rw [show (∑ ω, (p ω : ℂ) * phase (j + 1) ω) =
        ∑ ω, (p ω : ℂ) * phase j ω *
          (∑ γ, (κ j ω γ : ℂ) * Complex.exp ((Y j ω γ : ℂ) * Complex.I)) from hcond j hj]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
    rw [← mul_sub, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp ω)]
    exact mul_le_mul_of_nonneg_left
      (centeredCharacteristic_gaussian_error (κ j ω) (Y j ω) (hκ j hj ω)
        (hκs j hj ω) (hκm j hj ω) (hv j hj)) (hp ω)
  have hrec (j : ℕ) (hj : j < n) :
      ‖A (j + 1) - G (j + 1)‖ ≤ ‖A j - G j‖ + ∑ ω, p ω * err j ω := by
    have hg : ‖g j‖ ≤ 1 := by
      dsimp [g]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (by linarith only [hv j hj])
    rw [hG]
    calc
      _ ≤ ‖A (j + 1) - A j * g j‖ + ‖A j * g j - G j * g j‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by
        rw [← sub_mul, norm_mul]
        exact (add_le_add (hlocal j hj) (mul_le_of_le_one_right (norm_nonneg _) hg)).trans_eq
          (add_comm _ _)
  have hsum (j : ℕ) (hj : j ≤ n) :
      ‖A j - G j‖ ≤ ∑ i ∈ Finset.range j, ∑ ω, p ω * err i ω := by
    induction j with
    | zero =>
      have hs' : (∑ ω, (p ω : ℂ)) = 1 := by exact_mod_cast hs
      simp [A, phase, G, hs']
    | succ j ih =>
      rw [Finset.sum_range_succ]
      exact (hrec j (Nat.lt_of_succ_le hj)).trans (add_le_add (ih (Nat.le_of_succ_le hj)) le_rfl)
  exact hsum n le_rfl

end QG.Scalar.Records
