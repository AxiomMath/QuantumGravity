import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadLocalGaps
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The three local square gaps and an exponential price for the widened cap. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

theorem broad_local_scales (c : Constants) (C p : ℝ) (k₀ : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ (b : Bool) {h g R : ℝ},
      h ∈ Icc (1/1000:ℝ) (5/1000) → g ∈ Icc (18/10:ℝ) (185/100) →
      1 ≤ R → R ≤ l^(41/100:ℝ) →
      let H := l^h/l
      let A := H*R
      let H' := l^(h+4/1000)/l
      let A' := H'*R
      let T (K : ℕ) := c.hbar*(6/(2:ℝ)^(K*K))
      ∃ K U V : ℕ, k₀ ≤ K ∧ K % 2 = b.toNat ∧ U % 2 = b.toNat ∧ V % 2 = b.toNat ∧
        l^(1/3:ℝ) ≤ (2:ℝ)^(K*K) ∧ A ≤ T K ∧ T K ≤ l^(-(56/100):ℝ) ∧
        H ≤ T U ∧ T U ≤ H' ∧ l^(-(g+5/100):ℝ) ≤ T V ∧ T V < l^(-g) ∧
        2*1*(2*C/(2:ℝ)^(K*K)) ≤ 1 ∧
        ∃ θ : ℝ, 0 ≤ θ ∧ 2*θ*(2*C/(2:ℝ)^(K*K)) ≤ 1 ∧
          Real.exp (θ*(A-(99999/100000)*A')) ≤ l^(-p) := by
  let a := c.hbar*6
  have ha : 0 < a := mul_pos c.quantum (by norm_num)
  have hExp := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/500)).eventually
    ((isLittleO_exp_neg_mul_rpow_atTop (by norm_num : (0:ℝ) < 1/2) (-500*p)).bound zero_lt_one)
  filter_upwards [eventually_ge_atTop (2:ℝ), broad_local_gaps c, hExp,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).eventually_ge_atTop
      (max ((2:ℝ)^(k₀*k₀)) (4*C)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/1000)).eventually_ge_atTop (4*C/a),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/500)).eventually_ge_atTop 3]
    with l hl hGaps hExp hLate hGain hDecay
  intro b h g R hh hg hR hRTop H A H' A' T
  have hl₁ : 1 < l := (by norm_num : (1:ℝ) < 2).trans_le hl
  have hl₀ := zero_lt_one.trans hl₁
  have hH₀ : 0 < H := div_pos (Real.rpow_pos_of_pos hl₀ _) hl₀
  have hA₀ : 0 < A := mul_pos hH₀ (zero_lt_one.trans_le hR)
  have hHLo : l^(-1:ℝ) ≤ H := by
    change l^(-1:ℝ) ≤ l^h/l
    rw [Real.rpow_neg_one, ← one_div]
    exact div_le_div_of_nonneg_right (Real.one_le_rpow hl₁.le (by linarith only [hh.1])) hl₀.le
  have hHA : H ≤ A := le_mul_of_one_le_right hH₀.le hR
  have hATop : A ≤ l^(-(117/200):ℝ) := calc
    A ≤ (l^(5/1000:ℝ)/l)*l^(41/100:ℝ) := mul_le_mul
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hl₁.le hh.2) hl₀.le)
      hRTop (zero_le_one.trans hR) (by positivity)
    _ = _ := by
      rw [← Real.rpow_sub_one hl₀.ne', ← Real.rpow_add hl₀]
      norm_num
  have hHalf : l^(-(117/200):ℝ) ≤ l^(-(1/2):ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hl₁.le (by norm_num)
  have hCut {x : ℝ} (hx : l^(-1:ℝ) ≤ x) (hx' : x ≤ l^(-(1/2):ℝ)) :
      ∃ K : ℕ, K % 2 = b.toNat ∧ l^(1/3:ℝ) ≤ (2:ℝ)^(K*K) ∧
        x ≤ T K ∧ T K ≤ l^(1/1000:ℝ)*x := by
    have hx₀ : 0 < x := (Real.rpow_pos_of_pos hl₀ _).trans_le hx
    have hLo : l^(1/2:ℝ) ≤ x⁻¹ := by
      have he := inv_anti₀ hx₀ hx'
      rwa [Real.rpow_neg hl₀.le, inv_inv] at he
    have hTop : x⁻¹ ≤ l^2 := by
      have he := inv_anti₀ (Real.rpow_pos_of_pos hl₀ (-1:ℝ)) hx
      rw [Real.rpow_neg_one, inv_inv] at he
      exact he.trans (by simpa only [pow_one] using
        pow_le_pow_right₀ hl₁.le (by decide : 1 ≤ 2))
    simpa only [inv_inv, T] using hGaps b hLo hTop
  obtain ⟨K, hK, hRadius, hKLo, hKTop⟩ := hCut (hHLo.trans hHA) (hATop.trans hHalf)
  obtain ⟨U, hU, _, hULo, hUTop⟩ := hCut hHLo ((hHA.trans hATop).trans hHalf)
  have hVLo : l^(1/2:ℝ) ≤ l^(g+5/100) :=
    Real.rpow_le_rpow_of_exponent_le hl₁.le (by linarith only [hg.1])
  have hVTop : l^(g+5/100) ≤ l^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hl₁.le (by linarith only [hg.2])
  obtain ⟨V, hV, _, hVLo', hVTop'⟩ := hGaps b hVLo hVTop
  rw [← Real.rpow_neg hl₀.le] at hVLo' hVTop'
  have hKSoft : T K ≤ l^(-(56/100):ℝ) := calc
    _ ≤ l^(1/1000:ℝ)*A := hKTop
    _ ≤ l^(1/1000:ℝ)*l^(-(117/200):ℝ) :=
      mul_le_mul_of_nonneg_left hATop (Real.rpow_nonneg hl₀.le _)
    _ = l^(-(584/1000):ℝ) := by rw [← Real.rpow_add hl₀]; norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl₁.le (by norm_num)
  have hWidenH : H' = H*l^(1/250:ℝ) := by
    dsimp only [H', H]
    rw [Real.rpow_add hl₀, show (4/1000:ℝ) = 1/250 by norm_num]
    ring
  have hWidenA : A' = A*l^(1/250:ℝ) := by
    dsimp only [A', A]
    rw [hWidenH]
    ring
  have hUWide : T U ≤ H' := calc
    _ ≤ l^(1/1000:ℝ)*H := hUTop
    _ ≤ l^(1/250:ℝ)*H := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hl₁.le (by norm_num)) hH₀.le
    _ = _ := by rw [hWidenH, mul_comm]
  have hVStrict : T V < l^(-g) := calc
    _ ≤ l^(1/1000:ℝ)*l^(-(g+5/100):ℝ) := hVTop'
    _ = l^(-g-49/1000) := by rw [← Real.rpow_add hl₀]; congr 1; ring
    _ < _ := Real.rpow_lt_rpow_of_exponent_lt hl₁ (by linarith)
  let S := (2:ℝ)^(K*K)
  have hS : 0 < S := by dsimp only [S]; positivity
  have hKLate : k₀ ≤ K := by
    by_contra! h
    exact (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) (Nat.mul_self_lt_mul_self h)).not_ge
      ((le_max_left _ _).trans (hLate.trans hRadius))
  have hStep : 2*1*(2*C/S) ≤ 1 := calc
    _ = (4*C)/S := by ring
    _ ≤ 1 := (div_le_one hS).mpr ((le_max_right _ _).trans (hLate.trans hRadius))
  let θ := l^(-(1/500):ℝ)/A
  have hθ : 0 ≤ θ := (div_pos (Real.rpow_pos_of_pos hl₀ _) hA₀).le
  have hCutPrice : a ≤ (l^(1/1000:ℝ)*A)*S := by
    change c.hbar*(6/S) ≤ l^(1/1000:ℝ)*A at hKTop
    rw [← mul_div_assoc] at hKTop
    exact (div_le_iff₀ hS).mp hKTop
  have hθCancel : θ*(l^(1/1000:ℝ)*(l^(1/1000:ℝ)*A)) = 1 := calc
    _ = (l^(-(1/500):ℝ)*l^(1/1000:ℝ)*l^(1/1000:ℝ))*(A/A) := by
      dsimp only [θ]
      ring
    _ = _ := by rw [div_self hA₀.ne', ← Real.rpow_add hl₀, ← Real.rpow_add hl₀]; norm_num
  have hθStep : 2*θ*(2*C/S) ≤ 1 := calc
    _ = (θ*(4*C))/S := by ring
    _ ≤ 1 := by
      apply (div_le_one hS).mpr
      calc
        _ ≤ θ*(l^(1/1000:ℝ)*a) := mul_le_mul_of_nonneg_left ((div_le_iff₀ ha).mp hGain) hθ
        _ ≤ θ*(l^(1/1000:ℝ)*((l^(1/1000:ℝ)*A)*S)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hCutPrice (Real.rpow_nonneg hl₀.le _)) hθ
        _ = (θ*(l^(1/1000:ℝ)*(l^(1/1000:ℝ)*A)))*S := by ring
        _ = S := by rw [hθCancel, one_mul]
  have hExpArg : θ*(A-(99999/100000)*A') ≤ -(l^(1/500:ℝ))/2 := calc
    _ = l^(-(1/500):ℝ)-(99999/100000:ℝ)*(l^(-(1/500):ℝ)*l^(1/250:ℝ)) := by
      rw [hWidenA]
      dsimp only [θ]
      field_simp [hA₀.ne']
    _ = l^(-(1/500):ℝ)-(99999/100000:ℝ)*l^(1/500:ℝ) := by
      rw [← Real.rpow_add hl₀]
      norm_num
    _ ≤ _ := by
      have hSmall : l^(-(1/500):ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hl₁.le (by norm_num)
      linarith only [hSmall, hDecay]
  have hExp' : Real.exp (-(l^(1/500:ℝ))/2) ≤ l^(-p) := by
    change ‖Real.exp (-(1/2:ℝ)*l^(1/500:ℝ))‖ ≤ 1*‖(l^(1/500:ℝ))^(-500*p)‖ at hExp
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hl₀.le _) _),
      ← Real.rpow_mul hl₀.le] at hExp
    convert hExp using 2 <;> ring
  exact ⟨K, U, V, hKLate, hK, hU, hV, hRadius, hKLo, hKSoft, hULo, hUWide,
    hVLo', hVStrict, hStep, θ, hθ, hθStep, (Real.exp_le_exp.mpr hExpArg).trans hExp'⟩

end QG.Scalar.Dynamics.Radiation
