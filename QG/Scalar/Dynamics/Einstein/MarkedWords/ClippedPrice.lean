import QG.Scalar.Dynamics.Einstein.MarkedWords.ClippedSquare
import QG.Scalar.Fields.Returns.Closing.RareReturnSplittingWindowGraphs

/-! On the clipped square the transfer width of an averaged row is
twice C₂/r². The lower annular energy is ħ/(24rℓ). Use its square in
the shell price before the count overlap, including the overlap factor ℓ. -/

noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering
open private splitting_stagePrice_bound from QG.Scalar.Fields.Returns.Closing.RareReturnSplittingWindowGraphs

set_option autoImplicit false
set_option maxHeartbeats 1250000

variable {c : Constants} {N : ℕ}

theorem clipped_colour_price (w : SplittingWindows N c) (hd : 25 ≤ w.d)
    (hcap : ∀ n, w.cap n ≤ 2*⌊((2 : ℝ)^(w.d+n))^2*(w.J n)^(-1/8 : ℝ)⌋₊)
    {K : ℝ} (hK : 0 ≤ K) :
    let r (n : ℕ) := (2 : ℝ)^(w.d+n)
    let ℓ n := wickVertexDyadicStageLength (w.J n)
    let e n := c.hbar/(24*r n*ℓ n)
    ∃ Q ≥ (0 : ℝ), ∃ θ₀ > (0 : ℝ), ∀ n,
      1 ≤ ℓ n ∧ wickVertexDyadic_annulus (r n) (ℓ n) ⊆ {k | ‖k‖ ≤ 2} ∧
      ∀ θ ∈ Icc (0 : ℝ) θ₀,
        let δ := K*(ℓ n)^120*(r n)⁻¹*Real.sqrt ((w.cap n : ℝ)+1)
        6*δ*(Real.exp (2*θ*(2*(w.C₂/(r n)^2)))-1) ≤
          Q*θ*((e n)^2/ℓ n) := by
  intro r ℓ e
  have hħ := c.quantum
  have hC₂ : 0 < w.C₂ := (mul_pos (by norm_num) (sq_pos_of_pos hħ)).trans_le w.square
  obtain ⟨B,hB,hStage⟩ := splitting_stagePrice_bound 123
  let Q := 48 * K * w.C₂ * (24/c.hbar)^2 * B
  let θ₀ := 1/(4*w.C₂)
  refine ⟨Q,by dsimp only [Q]; positivity,θ₀,by dsimp only [θ₀]; positivity,?_⟩
  intro n
  have hr : 4 ≤ r n := (by norm_num : (4 : ℝ) ≤ 2^2).trans
    (pow_le_pow_right₀ (by norm_num) (show 2 ≤ w.d+n by omega))
  have hr₀ : 0 < r n := by linarith
  have hℓ : 1 ≤ ℓ n :=
    (wickVertexDyadic_stagePrice (one_le_pow₀ (by norm_num)) (w.stage n).1 (w.stage n).2).1
  have hl := zero_lt_one.trans_le hℓ
  refine ⟨hℓ,fun k hk => hk.2.trans ((div_le_iff₀ hr₀).mpr (by linarith)),?_⟩
  intro θ hθ δ
  have hθ₀ := hθ.1
  have hc := Nat.cast_le (α := ℝ).mpr (hcap n)
  push_cast at hc
  have hc' : (w.cap n : ℝ) ≤ 2*(r n)^2*(w.J n)^(-1/8 : ℝ) := by
    refine hc.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le
      (mul_nonneg (sq_nonneg (r n)) (Real.rpow_nonneg (by linarith [(w.stage n).1]) _))) (by norm_num)
  have hPrice : (ℓ n)^123 * (Real.sqrt ((w.cap n : ℝ)+1)/r n) ≤ B :=
    (mul_le_mul_of_nonneg_left
      (wickVertexDyadic_capStageBound (by linarith : 2 ≤ r n) (w.stage n).1 (w.stage n).2 hc')
      (pow_nonneg hl.le _)).trans (hStage _ (w.stage n).1)
  let a := 2*θ*(2*(w.C₂/(r n)^2))
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hStep : a ≤ 1 := calc
    _ ≤ 2*θ₀*(2*w.C₂) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hθ.2 (by norm_num)) ?_
        (by positivity) (by dsimp only [θ₀]; positivity)
      exact mul_le_mul_of_nonneg_left (div_le_self hC₂.le
        (one_le_pow₀ (by linarith : 1 ≤ r n))) (by norm_num)
    _ = 1 := by dsimp only [θ₀]; field_simp; norm_num
  have hExp : Real.exp a - 1 ≤ 2*a := by
    have h := Real.abs_exp_sub_one_le (by rw [abs_of_nonneg ha]; exact hStep : |a| ≤ 1)
    rw [abs_of_nonneg ha] at h
    exact (le_abs_self _).trans h
  let M := 48*K*w.C₂*(24/c.hbar)^2
  have hm : 0 ≤ M := by dsimp only [M]; positivity
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  refine (mul_le_mul_of_nonneg_left hExp (mul_nonneg (by norm_num) hδ)).trans ?_
  calc
    _ = M * ((ℓ n)^123 * (Real.sqrt ((w.cap n : ℝ)+1)/r n)) * θ * ((e n)^2/ℓ n) := by
      dsimp only [M,δ,a,e]
      field_simp
      ring
    _ ≤ Q * θ * ((e n)^2/ℓ n) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPrice hm) hθ₀) (by positivity)

/-- Cauchy–Schwarz on the annular half counts. This can be applied
before either strong limit and has no cutoff-dependent constant. -/
theorem clipped_square_sum {H : Hilbert} (s : Finset ℕ)
    (F J : Op H) (A : ℕ → Op H) (W : ℕ → Op H) (p : ℕ → ℝ)
    (hp : ∀ n, 0 ≤ p n) (x y : H.E) {C : ℝ} (hC : 0 ≤ C)
    (hAnn : ∀ n ∈ s, ‖⟪x, F (A n y) - A n (F y)⟫_ℂ‖ ≤
      C * p n * (‖W n x‖ * ‖W n (F y)‖))
    (hP : ∀ v, ∑ n ∈ s, p n * ‖W n v‖^2 ≤ 288 * ‖J v‖^2) :
    let T := ∑ n ∈ s, A n
    ‖⟪x,F (T y) - T (F y)⟫_ℂ‖ ≤ 288*C * (‖J x‖ * ‖J (F y)‖) := by
  intro T
  simp only [T,sum_apply,map_sum,← Finset.sum_sub_distrib,inner_sum]
  let a (v : H.E) (n : ℕ) := p n * ‖W n v‖^2
  have ha (v : H.E) (n : ℕ) : 0 ≤ a v n := mul_nonneg (hp n) (sq_nonneg _)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hAnn).trans ?_)
  calc
    _ = C * ∑ n ∈ s, Real.sqrt (a x n) * Real.sqrt (a (F y) n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [a,Real.sqrt_mul (hp n),Real.sqrt_sq (norm_nonneg _)]
      rw [mul_mul_mul_comm (Real.sqrt _) _ (Real.sqrt _) _,Real.mul_self_sqrt (hp n),mul_assoc]
    _ ≤ C * (Real.sqrt (288 * ‖J x‖^2) * Real.sqrt (288 * ‖J (F y)‖^2)) := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact (Real.sum_sqrt_mul_sqrt_le s (ha x) (ha (F y))).trans
        (mul_le_mul (Real.sqrt_le_sqrt (hP x)) (Real.sqrt_le_sqrt (hP (F y)))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = _ := by
      simp only [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 288),Real.sqrt_sq (norm_nonneg _)]
      rw [mul_mul_mul_comm (Real.sqrt _) _ (Real.sqrt _) _,Real.mul_self_sqrt (by norm_num)]
      ring

end QG.Scalar.Fields
