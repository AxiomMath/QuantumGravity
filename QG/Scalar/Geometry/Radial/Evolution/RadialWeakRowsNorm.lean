import QG.Scalar.Geometry.Radial.Evolution.RadialWeakRowsFourier

/-! Quantitative Fourier reconstruction from ordered physical rows. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Scalar.Fields QG.Geometry

private theorem radial_lpNorm_mono_ae_real {E : Type*} [NormedAddCommGroup E]
    {f : Space3 → E} {g : Function3} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (h : ∀ᵐ x ∂volume, ‖f x‖ ≤ g x) :
    lpNorm f 2 volume ≤ lpNorm g 2 volume := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae_real hf.aestronglyMeasurable h)

/-- A common size of all weak rows controls the weighted Fourier
norm, with a constant depending only on the fixed order. -/
theorem radial_weak_word_bracket_price {n : ℕ} {U : (l : List Axis) → l.length ≤ n → PhysicalL2}
    (hU : RadialWeakWords U) {B : ℝ} (hB : ∀ l hl, ‖U l hl‖ ≤ B) :
    lpNorm (fun k => QG.Geometry.bracket k ^ n • angularFourierL2 (U [] (by simp)) k) 2 volume ≤
      ((2 : ℝ) ^ n * (1 + Fintype.card (Fin n → Axis)) * ‖angularFourierL2‖) * B := by
  let L := angularFourierL2
  let F := L (U [] (by simp))
  let R (a : Fin n → Axis) := L (U (List.ofFn a) (by simp))
  let W (k : Space3) := ‖F k‖ + ∑ a, ‖R a k‖
  have hR (a) : ⇑(R a) =ᵐ[volume] spatialWeight (List.ofFn a) F :=
    radial_weak_word_spectrum hU (List.ofFn a) (by simp)
  have hF := Lp.memLp F
  have hM (a : Fin n → Axis) : MemLp (fun k => ‖R a k‖) 2 volume := (Lp.memLp (R a)).norm
  have hS : MemLp (fun k => ∑ a, ‖R a k‖) 2 volume := memLp_finsetSum _ fun a _ => hM a
  have hW : MemLp W 2 volume := hF.norm.add hS
  have hPoint : ∀ᵐ k ∂volume, ‖QG.Geometry.bracket k ^ n • F k‖ ≤ (2 : ℝ) ^ n * W k := by
    filter_upwards [ae_all_iff.mpr hR] with k hk
    have hSq : (∑ a, ‖R a k‖ ^ 2) = ‖k‖ ^ (2 * n) * ‖F k‖ ^ 2 :=
      (Finset.sum_congr rfl fun a _ => congrArg (fun z : ℂ => ‖z‖ ^ 2) (hk a)).trans
        (radial_word_spectral_energy n F k)
    have hTop : ‖k‖ ^ n * ‖F k‖ ≤ ∑ a, ‖R a k‖ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, ← pow_mul, Nat.mul_comm n 2, ← hSq]
      exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)
    have hb₀ : 0 ≤ QG.Geometry.bracket k := Real.sqrt_nonneg _
    have hb : QG.Geometry.bracket k ≤ 1 + ‖k‖ := by
      have h := Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖k‖ ^ 2)
      change (QG.Geometry.bracket k)^2 = _ at h
      nlinarith [norm_nonneg k]
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hb₀ _)]
    by_cases hk₀ : ‖k‖ ≤ 1
    · have hpow : QG.Geometry.bracket k ^ n ≤ (2 : ℝ)^n :=
        pow_le_pow_left₀ hb₀ (by linarith) n
      exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
    · have hpow : QG.Geometry.bracket k ^ n ≤ (2 * ‖k‖)^n :=
        pow_le_pow_left₀ hb₀ (by linarith) n
      rw [mul_pow] at hpow
      refine (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hTop.trans (le_add_of_nonneg_left (norm_nonneg _))) (by positivity)
  have hLp := radial_lpNorm_mono_ae_real (radial_weak_word_bracket hU)
    (hW.const_mul ((2 : ℝ)^n)) hPoint
  have hNorm (l : List Axis) (hl : l.length ≤ n) :
      ‖L (U l hl)‖ ≤ ‖L‖ * B :=
    (L.le_opNorm (U l hl)).trans (mul_le_mul_of_nonneg_left (hB l hl) (norm_nonneg _))
  have hLt : lpNorm W 2 volume ≤ ‖L‖ * B + (Fintype.card (Fin n → Axis) : ℝ) * (‖L‖ * B) := by
    have hS' : lpNorm (fun k => ∑ a, ‖R a k‖) 2 volume ≤
        (Fintype.card (Fin n → Axis) : ℝ) * (‖L‖ * B) := by
      rw [show (fun k => ∑ a, ‖R a k‖) = ∑ a, (fun k => ‖R a k‖) from
        funext fun k => (Finset.sum_apply k Finset.univ (fun a k => ‖R a k‖)).symm]
      refine (lpNorm_sum_le (fun a _ => hM a) (by norm_num)).trans ?_
      simp_rw [lpNorm_norm (Lp.aestronglyMeasurable (R _)), ← toReal_eLpNorm, ← Lp.norm_def]
      calc
        (∑ a, ‖R a‖) ≤ ∑ _ : Fin n → Axis, ‖L‖ * B :=
          Finset.sum_le_sum fun a _ => hNorm (List.ofFn a) (by simp)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine (lpNorm_add_le (g := fun k => ∑ a, ‖R a k‖) hF.norm (by norm_num)).trans
      (add_le_add ?_ hS')
    rw [lpNorm_norm hF.aestronglyMeasurable, ← toReal_eLpNorm, ← Lp.norm_def]
    exact hNorm [] (by simp)
  have hLp' : lpNorm (fun k => QG.Geometry.bracket k ^ n • F k) 2 volume ≤
      (2 : ℝ)^n * lpNorm W 2 volume := by
    convert hLp using 1
    rw [show (fun k => (2 : ℝ)^n * W k) = ((2 : ℝ)^n) • W from rfl, lpNorm_const_smul,
      coe_nnnorm, Real.norm_of_nonneg (by positivity)]
  exact hLp'.trans ((mul_le_mul_of_nonneg_left hLt (by positivity)).trans_eq (by ring))

end QG.Scalar.Geometry.Dirichlet
