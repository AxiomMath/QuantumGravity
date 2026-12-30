import QG.Scalar.BlackHoles.Barriers.Apertures.ForbiddenMesh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Finite rational expressions for the forbidden mesh's transfer and length bounds. -/

noncomputable section
open Finset Set Matrix QG.ScalarModel.BH

namespace QG.Scalar.Barriers

/-- The first `N` terms of `cosh (√q * d)`, as a polynomial in `q` and `d`. -/
def transferCoshPolynomial (N : ℕ) (q d : ℝ) : ℝ :=
  ∑ n ∈ range N, q^n * d^(2*n) / ((2*n).factorial : ℝ)

/-- The first `N` terms of `sinh (√q * d) / √q`, without a square root. -/
def transferSinhPolynomial (N : ℕ) (q d : ℝ) : ℝ :=
  ∑ n ∈ range N, q^n * d^(2*n+1) / ((2*n+1).factorial : ℝ)

/-- All four entries use polynomial expressions in the squared rate and length. -/
def polynomialTransfer (N : ℕ) (q d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![transferCoshPolynomial N q d, transferSinhPolynomial N q d;
     q * transferSinhPolynomial N q d, transferCoshPolynomial N q d]

theorem polynomialTransfer_nonneg (N : ℕ) {q d : ℝ} (hq : 0 ≤ q) (hd : 0 ≤ d)
    (i j : Fin 2) : 0 ≤ polynomialTransfer N q d i j := by
  have hC : 0 ≤ transferCoshPolynomial N q d := sum_nonneg (fun _ _ => by positivity)
  have hS : 0 ≤ transferSinhPolynomial N q d := sum_nonneg (fun _ _ => by positivity)
  fin_cases i <;> fin_cases j
  · exact hC
  · exact hS
  · exact mul_nonneg hq hS
  · exact hC

theorem polynomialTransfer_le (N : ℕ) {κ d : ℝ} (hκ : 0 < κ) (hd : 0 ≤ d)
    (i j : Fin 2) : polynomialTransfer N (κ^2) d i j ≤ hyperbolicTransfer κ d i j := by
  have hCsum := Real.hasSum_cosh (κ*d)
  have hSsum := Real.hasSum_sinh (κ*d)
  have hC : transferCoshPolynomial N (κ^2) d ≤ Real.cosh (κ*d) := by
    rw [← hCsum.tsum_eq]
    calc
      _ = ∑ n ∈ range N, (κ*d)^(2*n)/((2*n).factorial : ℝ) := by
        apply sum_congr rfl
        intro n _
        rw [mul_pow, pow_mul κ 2 n]
      _ ≤ _ := hCsum.summable.sum_le_tsum _ (fun _ _ => by positivity)
  have hS : κ*transferSinhPolynomial N (κ^2) d ≤ Real.sinh (κ*d) := by
    rw [← hSsum.tsum_eq]
    calc
      _ = ∑ n ∈ range N, (κ*d)^(2*n+1)/((2*n+1).factorial : ℝ) := by
        rw [transferSinhPolynomial, mul_sum]
        apply sum_congr rfl
        intro n _
        rw [mul_pow, pow_succ' κ (2*n), pow_mul κ 2 n]
        ring
      _ ≤ _ := hSsum.summable.sum_le_tsum _ (fun _ _ => by positivity)
  fin_cases i <;> fin_cases j
  · exact hC
  · change transferSinhPolynomial N (κ^2) d ≤ Real.sinh (κ*d)/κ
    exact (le_div_iff₀ hκ).mpr (by simpa only [mul_comm] using hS)
  · change κ^2*transferSinhPolynomial N (κ^2) d ≤ κ*Real.sinh (κ*d)
    calc
      _ = κ*(κ*transferSinhPolynomial N (κ^2) d) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hS hκ.le
  · exact hC

/-- The square root appears in the proof-side rate, while the transfer is polynomial. -/
def ForbiddenInterval.taylor (N : ℕ) (a b q d : ℝ) : ForbiddenInterval :=
  ⟨a, b, Real.sqrt q, d, polynomialTransfer N q d⟩

theorem ForbiddenInterval.taylor_rate_sq (N : ℕ) (a b : ℝ) {q : ℝ} (hq : 0 ≤ q) (d : ℝ) :
    (ForbiddenInterval.taylor N a b q d).rate^2 = q := Real.sq_sqrt hq

/-- Each entry may be rounded down to a nonnegative value. -/
theorem ForbiddenInterval.transferBounds_of_polynomial {X : ℝ → ℝ}
    (N : ℕ) {a b q d : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hq : 0 < q) (hd : 0 ≤ d) (hab : d ≤ X b-X a)
    (hP₀ : ∀ i j, 0 ≤ P i j) (hP : ∀ i j, P i j ≤ polynomialTransfer N q d i j) :
    (⟨a, b, Real.sqrt q, d, P⟩ : ForbiddenInterval).TransferBounds X := by
  have hκ := Real.sqrt_pos.2 hq
  refine ⟨hκ, hd, hab, hP₀, fun i j => (hP i j).trans ?_⟩
  simpa only [Real.sq_sqrt hq.le] using polynomialTransfer_le N hκ hd i j

theorem ForbiddenInterval.taylor_bounds {X : ℝ → ℝ} (N : ℕ) {a b q d : ℝ}
    (hq : 0 < q) (hd : 0 ≤ d) (hab : d ≤ X b-X a) :
    (ForbiddenInterval.taylor N a b q d).TransferBounds X :=
  ForbiddenInterval.transferBounds_of_polynomial N hq hd hab
    (polynomialTransfer_nonneg N hq.le hd) (fun _ _ => le_rfl)

/-- A positive partial sum for `log ((1+t)/(1-t))` when `0 ≤ t < 1`. -/
def logRatioTaylorLower (N : ℕ) (t : ℝ) : ℝ :=
  2 * ∑ n ∈ range N, t^(2*n+1)/((2*n+1 : ℕ) : ℝ)

theorem logRatioTaylorLower_le (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    logRatioTaylorLower N t ≤ Real.log ((1+t)/(1-t)) := by
  let f : ℝ → ℝ := fun x => Real.log (1+x)-Real.log (1-x)-logRatioTaylorLower N x
  have hder (x : ℝ) (hx : x ∈ Icc 0 t) : HasDerivAt f
      (1/(1+x)+1/(1-x)-2*∑ n ∈ range N, x^(2*n)) x := by
    have hp (n : ℕ) : HasDerivAt
        (fun u : ℝ => u^(2*n+1)/((2*n+1 : ℕ) : ℝ)) (x^(2*n)) x := by
      have hn : ((2*n+1 : ℕ) : ℝ) ≠ 0 := by positivity
      convert ((hasDerivAt_id x).pow (2*n+1)).div_const ((2*n+1 : ℕ) : ℝ) using 1
      · rfl
      · simp only [id_eq, mul_one, Nat.add_sub_cancel]
        field_simp [hn]
    have hsum := (HasDerivAt.fun_sum (u := range N) (fun n _ => hp n)).const_mul 2
    have hplus := ((hasDerivAt_id x).const_add (1 : ℝ)).log
      (show 1 + x ≠ 0 by linarith [hx.1])
    have hminus := ((hasDerivAt_id x).const_sub (1 : ℝ)).log
      (show 1 - x ≠ 0 by linarith [hx.2])
    convert (hplus.sub hminus).sub hsum using 1
    · ext u
      simp [f, logRatioTaylorLower, add_comm]
    · simp only [id_eq]
      ring
  have hdiff : DifferentiableOn ℝ f (Icc 0 t) := fun x hx =>
    (hder x hx).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn f (Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (DifferentiableOn.continuousOn hdiff)
      (hdiff.mono interior_subset) (fun x hx => ?_)
    have hx' : x ∈ Icc 0 t := interior_subset hx
    have hx₀ : 0 ≤ x := hx'.1
    have hx₁ : x < 1 := hx'.2.trans_lt ht'
    have hsq : x^2 < 1 := by nlinarith
    have hgeom := hasSum_geometric_of_lt_one (sq_nonneg x) hsq
    have hsum := hgeom.summable.sum_le_tsum (range N) (fun n _ => pow_nonneg (sq_nonneg x) n)
    rw [hgeom.tsum_eq] at hsum
    have he : 1/(1+x)+1/(1-x) = 2*(1-x^2)⁻¹ := by
      have h₁ : 1+x ≠ 0 := by linarith
      have h₂ : 1-x ≠ 0 := by linarith
      have h₃ : 1-x^2 ≠ 0 := by linarith
      field_simp [h₁, h₂, h₃]
      ring
    rw [(hder x hx').deriv, he]
    simp only [pow_mul]
    linarith
  have h := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hf₀ : f 0 = 0 := by
    simp [f, logRatioTaylorLower, zero_pow (Nat.succ_ne_zero _)]
  rw [hf₀] at h
  rw [Real.log_div (by linarith) (by linarith)]
  exact sub_nonneg.mp h

/-- Rational lower bound on the tortoise distance for ordered exterior radii. -/
def tortoiseLengthLower (N : ℕ) (a b : ℝ) : ℝ :=
  b-a + 2*logRatioTaylorLower N ((b-a)/(a+b-4))

theorem tortoiseLengthLower_bounds (N : ℕ) {a b : ℝ} (ha : 2 < a) (hab : a ≤ b) :
    0 ≤ tortoiseLengthLower N a b ∧ tortoiseLengthLower N a b ≤ tortoise b-tortoise a := by
  let t := (b-a)/(a+b-4)
  have hden : 0 < a+b-4 := by linarith
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hab) hden.le
  have ht' : t < 1 := (div_lt_one hden).mpr (by linarith)
  have h := logRatioTaylorLower_le N ht ht'
  have hquot : (1+t)/(1-t) = (b/2-1)/(a/2-1) := by
    dsimp only [t]
    have hd' : 1-(b-a)/(a+b-4) ≠ 0 := sub_ne_zero.mpr ht'.ne'
    have ha' : a/2-1 ≠ 0 := by linarith
    apply (div_eq_div_iff hd' ha').2
    field_simp [hden.ne']
    ring
  rw [hquot, Real.log_div (by linarith) (by linarith)] at h
  have hpos : 0 ≤ logRatioTaylorLower N t := by
    unfold logRatioTaylorLower
    exact mul_nonneg (by norm_num) (sum_nonneg (fun _ _ => by positivity))
  unfold tortoiseLengthLower tortoise
  constructor <;> dsimp only [t] at hpos h <;> linarith

theorem ForbiddenInterval.taylor_tortoise_bounds (N M : ℕ) {a b q : ℝ}
    (ha : 2 < a) (hab : a ≤ b) (hq : 0 < q) :
    (ForbiddenInterval.taylor N a b q (tortoiseLengthLower M a b)).TransferBounds tortoise :=
  let ⟨hd, hlen⟩ := tortoiseLengthLower_bounds M ha hab
  ForbiddenInterval.taylor_bounds N hq hd hlen

end QG.Scalar.Barriers
