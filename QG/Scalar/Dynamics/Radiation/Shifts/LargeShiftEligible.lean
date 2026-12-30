import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Scalar exponent margins for the large retained rows. -/

open Filter

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false

theorem shift_eligible {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ ρ : ℝ, 0 < θ ∧ θ < 1/20000 ∧ 0 < ρ ∧ ρ < θ/10 ∧ 8*ρ < δ ∧
      ∀ D : ℝ, ∀ᶠ L : ℝ in atTop, ∀ {t T d : ℝ}, |t| ≤ 1 → 1 ≤ T →
        (1+L*t^2)*(L*T)^δ ≤ d →
        1 ≤ L ∧ D ≤ d ∧ L ≤ d^(1/δ) ∧ 1+L*t^2 ≤ d^(1-4*θ) := by
  let θ := min (δ/100) (1/40000)
  let ρ := θ/20
  have hθ : 0 < θ := lt_min (by linarith) (by norm_num)
  have hθδ : θ ≤ δ/100 := min_le_left ..
  have hθsmall : θ ≤ 1/40000 := min_le_right ..
  have hρ : 0 < ρ := div_pos hθ (by norm_num)
  have hρlt : ρ < θ/10 := by dsimp [ρ]; linarith
  have hρδ : 8*ρ < δ := by dsimp [ρ]; linarith
  have hExp : 0 < 1-4*θ := by linarith
  have hMargin : 8*θ ≤ δ*(1-4*θ) := calc
    _ ≤ δ*(2/25) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hδ.le
  refine ⟨θ, ρ, hθ, by linarith, hρ, hρlt, hρδ, ?_⟩
  intro D
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    (tendsto_rpow_atTop hδ).eventually_ge_atTop D] with L hL hD
  intro t T d ht hT hLower
  let A := 1+L*t^2
  have hL₁ : 1 ≤ L := (by norm_num : (1 : ℝ) ≤ 2).trans hL
  have hLpos := zero_lt_one.trans_le hL₁
  have hA₁ : 1 ≤ A := le_add_of_nonneg_right (mul_nonneg hLpos.le (sq_nonneg t))
  have hApos := zero_lt_one.trans_le hA₁
  have hA : A ≤ L^2 := calc
    _ ≤ 1+L*1 := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ((sq_le_one_iff_abs_le_one t).mpr ht) hLpos.le)
    _ ≤ L*2 := by linarith
    _ ≤ L*L := mul_le_mul_of_nonneg_left hL hLpos.le
    _ = _ := (pow_two _).symm
  have hProduct : A*L^δ ≤ d :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hLpos.le (le_mul_of_one_le_right hLpos.le hT) hδ.le) hApos.le).trans hLower
  have hLd : L^δ ≤ d :=
    (le_mul_of_one_le_left (Real.rpow_nonneg hLpos.le _) hA₁).trans hProduct
  have hLscale : L ≤ d^(1/δ) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hLpos.le _) hLd (one_div_pos.mpr hδ).le
    rwa [← Real.rpow_mul hLpos.le, show δ*(1/δ)=1 by rw [mul_comm, div_mul_cancel₀ _ hδ.ne'],
      Real.rpow_one] at h
  have hAResult : A^(4*θ) ≤ (L^δ)^(1-4*θ) := calc
    _ ≤ (L^2)^(4*θ) := Real.rpow_le_rpow hApos.le hA (by linarith)
    _ = L^(8*θ) := by
      rw [← Real.rpow_natCast L 2, ← Real.rpow_mul hLpos.le, Nat.cast_ofNat]
      congr 1
      ring
    _ ≤ L^(δ*(1-4*θ)) := Real.rpow_le_rpow_of_exponent_le hL₁ hMargin
    _ = _ := Real.rpow_mul hLpos.le _ _
  refine ⟨hL₁, hD.trans hLd, hLscale, ?_⟩
  calc
    A = A^(1-4*θ)*A^(4*θ) := by rw [← Real.rpow_add hApos, sub_add_cancel, Real.rpow_one]
    _ ≤ A^(1-4*θ)*(L^δ)^(1-4*θ) :=
      mul_le_mul_of_nonneg_left hAResult (Real.rpow_nonneg hApos.le _)
    _ = (A*L^δ)^(1-4*θ) := (Real.mul_rpow hApos.le (Real.rpow_nonneg hLpos.le _)).symm
    _ ≤ _ := Real.rpow_le_rpow (mul_nonneg hApos.le (Real.rpow_nonneg hLpos.le _)) hProduct hExp.le

theorem shift_absorb_dyad {D d N : ℝ} (hd : 1 ≤ d) (hD : D ≤ d) :
    D*d^(-(N+1)) ≤ d^(-N) := by
  have hdpos := zero_lt_one.trans_le hd
  calc
    _ ≤ d*d^(-(N+1)) := mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg hdpos.le _)
    _ = d^(1 : ℝ)*d^(-(N+1)) := by rw [Real.rpow_one]
    _ = d^(-N) := by
      rw [← Real.rpow_add hdpos]
      congr 1
      ring

end QG.Scalar.Dynamics.Radiation
