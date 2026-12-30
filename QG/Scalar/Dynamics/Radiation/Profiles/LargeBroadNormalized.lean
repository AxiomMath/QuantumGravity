import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadAdditive
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadScaleCore
import QG.Scalar.Dynamics.Radiation.SoftModes.SharpBroadLinear

/-! Unit graph prices for the two Newton profile letters after dilation. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields QG.Spectral

set_option autoImplicit false

/-- At either near-dyad radius, conjugation by the free dilation and
normalization of the additive and linear insertions give unit graph prices. -/
theorem broad_profile_normalized (c : Constants) (N : ℕ) (M : ℕ → ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ {s j R : ℝ}, l^(98/100 : ℝ) ≤ s → s ≤ l^(102/100 : ℝ) →
      3 ≤ j → j ≤ 1 + Real.log (1 + s) → ∀ hR : 1 ≤ R,
      ∀ t, (t = 1 / s ∨ t = j^32 / s) → ∀ {B : ℝ} {y : Amp},
      SmoothEnergy y → Amplitude (toAmp c y) → (∀ m ≤ N+2, xNorm m y ≤ M m) →
      ∀ T : NewtonProfileInsertion completedSectors c l B t (toAmp c y),
        let κ := l^(11/1000 : ℝ)*R^(1/2 : ℝ)
        let C := (broadCoreScale c hR).conjAlgEquiv ℂ
        ∀ m ≤ N, movingCoreBound (((κ : ℂ)⁻¹)^2 • C T.additive) m (m+2) 1 ∧
          movingCoreBound ((κ : ℂ)⁻¹ • C T.linear) m (m+2) 1 := by
  choose A hA hLinear using fun i : ℕ => broad_profile_linear completedSectors c i
  let D := ∑ i ∈ Finset.range (N+1), A i * |M (i+2)|
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => mul_nonneg (hA i) (abs_nonneg _)
  have hCoeff (i : ℕ) (hi : i ≤ N) : A i * |M (i+2)| ≤ D :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hA j) (abs_nonneg (M (j+2))))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  filter_upwards [eventually_ge_atTop (1 : ℝ), broad_profile_additive completedSectors c,
    (tendsto_rpow_atTop (show (0 : ℝ) < 1/1000 by norm_num)).eventually_ge_atTop (2^(N+1)),
    (tendsto_rpow_atTop (show (0 : ℝ) < 11/1000 by norm_num)).eventually_ge_atTop (2^(N+1)*D)]
    with l hl hAdd hAbsorbA hAbsorbL
  intro s j R hsMin hsMax hj hjMax hR t ht B y hy hf hM T κ C m hm
  let E := (completedSectors.fock c.hbar).energy
  have hl₀ := zero_lt_one.trans_le hl
  have hR₀ := zero_lt_one.trans_le hR
  have hκ : 0 < κ := mul_pos (Real.rpow_pos_of_pos hl₀ _) (Real.rpow_pos_of_pos hR₀ _)
  have hPow : (2 : ℝ)^(m+1) ≤ 2^(N+1) :=
    pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hm 1)
  have hAddBound := broad_scaled_bound c hR (show (1 : ℝ) ∈ Set.Icc 0 2 by norm_num)
    (Real.rpow_nonneg hl₀.le (21/1000 : ℝ)) m T.additive (by
      intro i _ v z hz
      have hv : Graph (E.power ((i : ℝ)+1)) v.1 (movingCorePower E (i+1) v) := by
        simpa only [Nat.cast_add, Nat.cast_one] using movingCorePower_graph E (i+1) v
      rw [graphUnique hz hv]
      exact hAdd hsMin hsMax hj hjMax t ht T i v)
  have hLinearBound := broad_scaled_bound c hR (show (1/2 : ℝ) ∈ Set.Icc 0 2 by norm_num)
    hD m T.linear (by
      intro i hi v z hz
      have hCentre : A i * xNorm (i+2) y ≤ D :=
        (mul_le_mul_of_nonneg_left
          ((hM (i+2) (Nat.add_le_add_right (hi.trans hm) 2)).trans (le_abs_self _)) (hA i)).trans
          (hCoeff i (hi.trans hm))
      exact (hLinear i hy hf T v hz).trans (mul_le_mul_of_nonneg_right hCentre (norm_nonneg _)))
  change movingCoreBound (C T.additive) m (m+2) (2^(m+1)*l^(21/1000 : ℝ)*R^(1 : ℝ)) at hAddBound
  change movingCoreBound (C T.linear) m (m+2) (2^(m+1)*D*R^(1/2 : ℝ)) at hLinearBound
  have hA' : 2^(m+1)*l^(21/1000 : ℝ)*R^(1 : ℝ) ≤ κ^2 := calc
    _ ≤ (l^(1/1000 : ℝ)*l^(21/1000 : ℝ))*R := by
      rw [Real.rpow_one]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hPow.trans hAbsorbA) (Real.rpow_nonneg hl₀.le _)) hR₀.le
    _ = _ := by
      dsimp only [κ]
      rw [mul_pow, ← Real.rpow_add hl₀, ← Real.rpow_mul_natCast hl₀.le,
        ← Real.rpow_mul_natCast hR₀.le]
      norm_num [Real.rpow_one]
  have hL' : 2^(m+1)*D*R^(1/2 : ℝ) ≤ κ :=
    mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hPow hD).trans hAbsorbL)
      (Real.rpow_nonneg hR₀.le _)
  have hInv : ‖(κ : ℂ)⁻¹‖ = κ⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hκ.le]
  have hNormA : ‖((κ : ℂ)⁻¹)^2‖ * κ^2 = 1 := by
    rw [norm_pow, hInv, ← mul_pow, inv_mul_cancel₀ hκ.ne', one_pow]
  have hNormL : ‖(κ : ℂ)⁻¹‖ * κ = 1 := by
    rw [hInv, inv_mul_cancel₀ hκ.ne']
  exact ⟨hNormA ▸ movingCoreBound_smul (((κ : ℂ)⁻¹)^2) (movingCoreBound_mono hA' hAddBound),
    hNormL ▸ movingCoreBound_smul ((κ : ℂ)⁻¹) (movingCoreBound_mono hL' hLinearBound)⟩

end QG.Scalar.Dynamics.Radiation
