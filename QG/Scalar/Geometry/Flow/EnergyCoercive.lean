import QG.Scalar.Geometry.Flow.WordEnergy
import QG.Scalar.Geometry.Flow.WordNorm

/-! Uniform coercivity of the instantaneous Hessian and its ordered-word
Sobolev energy on one small phase ball. -/

noncomputable section

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical.BH.RegularFlow QG.Boson

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)

/-- The reduced-energy Hessian is uniformly comparable to the square of
the unweighted amplitude norm. -/
theorem hessian_coercive : ∃ r > 0, r ≤ G.radius ∧ ∀ y, inBall r y → ∀ v, X 2 v →
    normAmp v ^ 2 ≤ fderiv ℝ (fderiv ℝ B.e) (coordinates 2 y) (coordinates 2 v) (coordinates 2 v) ∧
    fderiv ℝ (fderiv ℝ B.e) (coordinates 2 y) (coordinates 2 v) (coordinates 2 v) ≤ 3 * normAmp v ^ 2 := by
  obtain ⟨r, hr, hrG, K, hK, hweak⟩ := G.weak_bound
  let R := min r ((1 / 2) / K)
  have hRr : R ≤ r := min_le_left _ _
  have hRG := hRr.trans hrG
  refine ⟨R, lt_min hr (div_pos (by norm_num) hK), hRG, ?_⟩
  intro y hy v hv
  have hyG : inBall G.radius y := ⟨hy.1, hy.2.trans_le hRG⟩
  have hsmall : K * xNorm 2 y ≤ 1 / 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp (hy.2.le.trans (min_le_right _ _))
  have hvA := (amplitude_norm_of_X hv).1
  have hsA := (amplitude_norm_of_X (G.linearization_X y v)).1
  have hnorm : 0 ≤ normAmp v := Real.sqrt_nonneg _
  have hb : |(pairAmp (G.linearization y v - v) v).re| ≤ (1 / 2) * normAmp v ^ 2 := calc
    _ ≤ normAmp (G.linearization y v - v) * normAmp v :=
      (Complex.abs_re_le_norm _).trans (pair_bound (amplitude_sub hsA hvA) hvA)
    _ ≤ ((1 / 2) * normAmp v) * normAmp v :=
      mul_le_mul_of_nonneg_right ((hweak y ⟨hy.1, hy.2.trans_le hRr⟩ v hv).trans
        (mul_le_mul_of_nonneg_right hsmall hnorm)) hnorm
    _ = _ := by ring
  rw [pair_sub_left hsA hvA hvA, Complex.sub_re, pair_norm_sq hvA, ← Complex.ofReal_pow, Complex.ofReal_re] at hb
  rw [G.hessian_eq hyG hv hv]
  obtain ⟨hl, hu⟩ := abs_le.mp hb
  constructor <;> linarith only [hl, hu]

/-- The ordered-word quadratic energy is uniformly equivalent to the
squared weighted Fourier norm. The ball is independent of the order. -/
theorem sobolev_coercive : ∃ r > 0, r ≤ G.radius ∧ ∀ m : ℕ, ∃ C ≥ (1 : ℝ),
    ∀ y, inBall r y → SmoothEnergy y →
      xNorm m y ^ 2 ≤ C * B.sobolevEnergy m y ∧ B.sobolevEnergy m y ≤ C * xNorm m y ^ 2 := by
  classical
  obtain ⟨r, hr, hrG, hquad⟩ := G.hessian_coercive
  refine ⟨r, hr, hrG, ?_⟩
  intro m
  let Count := ∑ n ∈ Finset.range (m + 1), ∑ _ : Fin n → Axis, (3 : ℝ)
  let C := max (1 : ℝ) (max (((4 : ℝ) ^ m) ^ 2) Count)
  refine ⟨C, le_max_left _ _, ?_⟩
  intro y hy hs
  have hw (n : ℕ) (a : Fin n → Axis) :
      normAmp (spatialWord a y) ^ 2 ≤ B.wordEnergy a y ∧
        B.wordEnergy a y ≤ 3 * normAmp (spatialWord a y) ^ 2 :=
    hquad y hy _ (spatialWord_bound 2 a (hs (2 + n))).1
  have hw₀ (n : ℕ) (a : Fin n → Axis) : 0 ≤ B.wordEnergy a y := (sq_nonneg _).trans (hw n a).1
  have hwX (n : ℕ) (a : Fin n → Axis) :
      X 0 (spatialWord a y) ∧ normAmp (spatialWord a y) ≤ xNorm n y := by
    simpa only [xNorm_zero_eq_normAmp, zero_add] using
      (spatialWord_bound (y := y) 0 a (by simpa only [zero_add] using hs n))
  have hE₀ : 0 ≤ B.sobolevEnergy m y :=
    Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun a _ => hw₀ n a
  have hwE (n : ℕ) (hn : n ≤ m) (a : Fin n → Axis) :
      B.wordEnergy a y ≤ B.sobolevEnergy m y := by
    have hfirst : B.wordEnergy a y ≤ ∑ b : Fin n → Axis, B.wordEnergy b y :=
      Finset.single_le_sum (fun b _ => hw₀ n b) (Finset.mem_univ a)
    rw [StationaryEnergy.sobolevEnergy]
    exact hfirst.trans (Finset.single_le_sum (f := fun k => ∑ b : Fin k → Axis, B.wordEnergy b y)
      (fun k _ => Finset.sum_nonneg fun b _ => hw₀ k b) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
  obtain ⟨_, hnorm⟩ := xNorm_bound_of_spatialWord m (M := Real.sqrt (B.sobolevEnergy m y))
    (fun n hn a => ⟨(hwX n a).1,
      Real.le_sqrt_of_sq_le ((hw n a).1.trans (hwE n hn a))⟩)
  have hC₁ : ((4 : ℝ) ^ m) ^ 2 ≤ C := le_max_of_le_right (le_max_left _ _)
  have hC₂ : Count ≤ C := le_max_of_le_right (le_max_right _ _)
  constructor
  · have hb := pow_le_pow_left₀ (xNorm_nonneg _ _) hnorm 2
    rw [mul_pow, Real.sq_sqrt hE₀] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right hC₁ hE₀)
  · have hterm (n : ℕ) (hn : n ∈ Finset.range (m + 1)) (a : Fin n → Axis) :
        B.wordEnergy a y ≤ 3 * xNorm m y ^ 2 := by
      have hle : n ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
      have hb := (hwX n a).2.trans (lower_X hle (hs m)).2
      exact (hw n a).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2) (by norm_num))
    have hb : B.sobolevEnergy m y ≤ Count * xNorm m y ^ 2 := by
      simp only [StationaryEnergy.sobolevEnergy, Count, Finset.sum_mul]
      exact Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun a _ => hterm n hn a
    exact hb.trans (mul_le_mul_of_nonneg_right hC₂ (sq_nonneg _))

end PhaseGradient

end QG.Scalar.Geometry.Dirichlet
