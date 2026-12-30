import QG.Scalar.Laboratory.Newton.Shear.NewtonTurnKernel

/-! The trilinear spin estimate with the energy weight on its first leg. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields QG.Scalar.Integration.RegisteredQuiet
open private turnMajorant turnMajorant_mem turnMajorant_nonneg turn_poly_pos turn_spin_bound
  from QG.Scalar.Laboratory.Newton.Shear.NewtonTurnKernel
open private le_responseMinRadius from QG.Scalar.Fields.Probes.Moments.ResponseWeightedSymbol

set_option autoImplicit false

private theorem energy_first_shortest_leg (k : Shell 3) (hRadius : 0 < responseMinRadius k) :
    (Real.sqrt (responseMinRadius k))⁻¹ ≤
      (turnMajorant (k 0) + turnMajorant (k 1) + turnMajorant (k 2)) *
        (poly 2 (k 0) * Real.sqrt ‖k 0‖) := by
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, responseMinRadius k = ‖k j‖ := by
    unfold responseMinRadius
    rcases min_choice ‖k 0‖ (min ‖k 1‖ ‖k 2‖) with h | h
    · exact ⟨0, h⟩
    · rcases min_choice ‖k 1‖ ‖k 2‖ with h' | h'
      · exact ⟨1, h.trans h'⟩
      · exact ⟨2, h.trans h'⟩
  have hM : turnMajorant (k j) ≤
      turnMajorant (k 0) + turnMajorant (k 1) + turnMajorant (k 2) := by
    fin_cases j
    · change turnMajorant (k 0) ≤ _
      linarith only [turnMajorant_nonneg (k 1), turnMajorant_nonneg (k 2)]
    · change turnMajorant (k 1) ≤ _
      linarith only [turnMajorant_nonneg (k 0), turnMajorant_nonneg (k 2)]
    · change turnMajorant (k 2) ≤ _
      linarith only [turnMajorant_nonneg (k 0), turnMajorant_nonneg (k 1)]
  have hk₀ : ‖k j‖ ≤ ‖k 0‖ := hj ▸ (le_responseMinRadius.mp le_rfl 0)
  have hOne : 1 ≤ poly 2 (k 0) := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  have hWeight₀ := mul_nonneg (turn_poly_pos (k 0)).le (Real.sqrt_nonneg ‖k 0‖)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hM hWeight₀)
  rw [hj]
  by_cases hSmall : ‖k j‖ ≤ 1
  · have hr : 0 < ‖k j‖ := hj ▸ hRadius
    have hRoot := Real.sqrt_pos.2 hr
    have hInv : (Real.sqrt ‖k j‖)⁻¹ = ‖k j‖⁻¹ * Real.sqrt ‖k j‖ := by
      field_simp [hr.ne', hRoot.ne']
      nlinarith only [Real.sq_sqrt hr.le]
    have hLocal : shellMajorant 0 (k j) = ‖k j‖⁻¹ := by
      have hTwo : ‖k j‖ ≤ 2 := hSmall.trans (by norm_num)
      simp [shellMajorant, hTwo, one_div]
    have hMajorant : ‖k j‖⁻¹ ≤ turnMajorant (k j) := by
      rw [turnMajorant, hLocal]
      exact le_add_of_nonneg_right (inv_nonneg.mpr (turn_poly_pos _).le)
    rw [hInv]
    exact mul_le_mul hMajorant ((Real.sqrt_le_sqrt hk₀).trans
      (le_mul_of_one_le_left (Real.sqrt_nonneg _) hOne))
      (Real.sqrt_nonneg _) (turnMajorant_nonneg _)
  · have hLarge : 1 ≤ ‖k j‖ := le_of_not_ge hSmall
    have hRoot : 1 ≤ Real.sqrt ‖k 0‖ := Real.one_le_sqrt.mpr (hLarge.trans hk₀)
    have hPoly : poly 2 (k j) ≤ poly 2 (k 0) := by
      unfold poly
      exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hk₀) 2
    have hMajorant : (poly 2 (k j))⁻¹ ≤ turnMajorant (k j) :=
      le_add_of_nonneg_left (shellMajorant_nonneg 0 _)
    calc
      _ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hLarge)
      _ ≤ (poly 2 (k j))⁻¹ * (poly 2 (k 0) * Real.sqrt ‖k 0‖) := by
        rw [inv_mul_eq_div]
        exact (one_le_div (turn_poly_pos _)).mpr
          (hPoly.trans (le_mul_of_one_le_right (turn_poly_pos _).le hRoot))
      _ ≤ _ := mul_le_mul_of_nonneg_right hMajorant hWeight₀

/-- The shortest-leg kernel bound pays for an energy weight on the first
amplitude and leaves the other two amplitudes unweighted. -/
theorem energy_first_spin (a b d : Component) {K : Shell 3 → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hK : Measurable K)
    (hb : ∀ k, (∑ j, k j = 0) → ‖K k‖ ≤ C / Real.sqrt (responseMinRadius k))
    {f g h : Amp} (hf : Amplitude (weightAmp (fun k : Space3 => poly 2 k * Real.sqrt ‖k‖) f))
    (hg : Amplitude g) (hh : Amplitude h) :
    ‖∫ p, spinTriple a b d K f g h p‖ ≤
      3 * C * Real.sqrt (∫ k, turnMajorant k ^ 2) *
        normAmp (weightAmp (fun k : Space3 => poly 2 k * Real.sqrt ‖k‖) f) * normAmp g * normAmp h := by
  let w (k : Space3) := poly 2 k * Real.sqrt ‖k‖
  let S (k : Shell 3) := K k / (w (k 0) : ℂ)
  have hm : Measurable S := by
    have hw : Measurable w := by unfold w poly; fun_prop
    exact hK.div ((hw.comp (measurable_pi_apply 0)).complex_ofReal)
  have hPlane (p : Space3 × Space3) : ∑ j, planeTriple p j = 0 := by
    rw [Fin.sum_univ_three]
    change p.1 + p.2 + (-p.1-p.2) = 0
    abel
  have hZero (p : Space3 × Space3) (hz : responseMinRadius (planeTriple p) = 0) :
      K (planeTriple p) = 0 := by
    apply norm_eq_zero.mp
    exact le_antisymm (by simpa only [hz, Real.sqrt_zero, div_zero] using hb _ (hPlane p))
      (norm_nonneg _)
  have hRadius (k : Shell 3) (hz : responseMinRadius k ≠ 0) : 0 < responseMinRadius k :=
    (le_responseMinRadius.mpr fun _ => norm_nonneg _).lt_of_ne hz.symm
  have hw (k : Shell 3) (hz : responseMinRadius k ≠ 0) : 0 < w (k 0) :=
    mul_pos (turn_poly_pos _) (Real.sqrt_pos.2 ((hRadius k hz).trans_le
      (le_responseMinRadius.mp le_rfl 0)))
  have he : (∫ p, spinTriple a b d K f g h p) =
      ∫ p, spinTriple a b d S (weightAmp w f) g h p := by
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      by_cases hz : responseMinRadius (planeTriple p) = 0
      · simp only [spinTriple, S, hZero p hz, zero_div, zero_mul]
      · have hw₀ : (w p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw (planeTriple p) hz).ne'
        simp only [spinTriple, S, weightAmp, Pi.smul_apply, smul_eq_mul]
        change _ = K (planeTriple p) / (w p.1 : ℂ) * ((w p.1 : ℂ) * f p.1 a) * _ * _
        field_simp [hw₀]
  have hBound (p : Space3 × Space3) :
      ‖S (planeTriple p)‖ ≤ C * turnMajorant p.1 + C * turnMajorant p.2 +
        C * turnMajorant (-p.1-p.2) := by
    let k := planeTriple p
    change ‖S k‖ ≤ C * turnMajorant (k 0) + C * turnMajorant (k 1) + C * turnMajorant (k 2)
    by_cases hz : responseMinRadius k = 0
    · have hK₀ : K k = 0 := hZero p hz
      simp only [S, hK₀, zero_div, norm_zero]
      exact add_nonneg (add_nonneg (mul_nonneg hC (turnMajorant_nonneg _))
        (mul_nonneg hC (turnMajorant_nonneg _))) (mul_nonneg hC (turnMajorant_nonneg _))
    · dsimp only [S]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hw k hz).le,
        div_le_iff₀ (hw k hz), ← mul_add, ← mul_add]
      exact (hb k (hPlane p)).trans (by
        rw [div_eq_mul_inv, mul_assoc]
        exact mul_le_mul_of_nonneg_left (energy_first_shortest_leg k (hRadius k hz)) hC)
  have hRoot : Real.sqrt (∫ k, (C * turnMajorant k)^2) =
      C * Real.sqrt (∫ k, turnMajorant k ^ 2) := by
    simp_rw [mul_pow]
    rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC]
  rw [he]
  exact (turn_spin_bound a b d hm (turnMajorant_mem.const_mul C)
    (fun k => mul_nonneg hC (turnMajorant_nonneg k)) hBound hf hg hh).trans_eq (by rw [hRoot]; ring)

end QG.Scalar.Dynamics.Einstein
