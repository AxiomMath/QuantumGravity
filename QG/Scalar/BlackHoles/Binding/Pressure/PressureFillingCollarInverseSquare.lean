import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingCollarInfrared
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingInverseSquareCut

/-! Uniform inverse-square momentum estimates for the scalar cutoff error
of the actual gated Cauchy data. -/

noncomputable section

open MeasureTheory Metric QG.ScalarModel QG.Boson QG.Boson.Labels
open scoped SchwartzMap

namespace QG.Scalar.Binding

open PressureFillingInverseSquareCut (momentum_inverseSquare_cutoff_bound)
open PressureFillingSmoothCollarMomentum (gatedCollarMomentum gatedCollarMomentum_spec)
open PressureFillingWeylHilbert (ComponentSpace FillingOperators)
open private cauchyPart from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingCauchyInverse
open private momentumScalar_annulus_mass collarCutoff_support from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingCollarInfrared

/-- The actual scalar momentum error of the compact Cauchy cutoff has an
integrable inverse-square momentum density, with the physical factor
`a / K` and arbitrary power decay in `K`. The constant is uniform over the
physical length, field parameter, scalar prefactor, collar input and the
literal filling operators with the stated gate. -/
theorem gatedCollarCauchyCutMomentumInverseSquare_tail {αGate βGate d b ρ R : ℝ}
    (hαGate : 0 < αGate) (hβGate : 0 ≤ βGate) (hd : 0 < d) (hρ : 0 < ρ)
    (hr : 0 < b + ρ) (hR : b + ρ < R) (N : ℕ) :
    ∃ C ≥ 0, ∀ (K a : ℝ), 1 ≤ K → ∀ ha : 0 < a,
      ∀ {α β δ η : ℝ} (W : FillingOperators b α β δ η αGate βGate d K)
        (h : ComponentSpace Component),
        (∀ j : Component, ∀ᵐ x ∂volume, ¬ ‖x‖ < b → h j x = 0) →
        ∀ (ℏ : ℝ) (z : ℂ) (q p : Test) (Q P : TensorTest),
          CollarCauchyRead ℏ (z • gatedCollarMomentum αGate βGate d K a h) q p Q P →
          let χ := scaledCollarCutoff ha (collarBump hr hR)
          let F := transformSchwartz (collarCutError χ p)
          Integrable (fun k => ‖k‖⁻¹ ^ 2 * ‖F k‖ ^ 2) ∧
            (∫ k, ‖k‖⁻¹ ^ 2 * ‖F k‖ ^ 2) ≤
              (a / K) * (C * (K ^ N)⁻¹ * (Real.sqrt (2 * ℏ) * (‖z‖ * ‖h‖))) ^ 2 := by
  let M := (N + 1) + (N + 1)
  obtain ⟨D, hD, hTail⟩ := gatedCollarCauchyCutFourierMoment_tail hαGate hβGate hd hρ hr hR
    0 (N + (M + 1))
  let c := min αGate 1
  have hc : 0 < c := lt_min hαGate zero_lt_one
  have hRp : 0 < R := hr.trans hR
  let B₁ := (2 / (3 * Real.pi)) * c * R ^ 3 * βGate
  let B₂ := D ^ 2 / c ^ 2
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hB₂ : 0 ≤ B₂ := by dsimp [B₂]; positivity
  refine ⟨Real.sqrt (B₁ + B₂), Real.sqrt_nonneg _, ?_⟩
  intro K a hK ha α β δ η W h hSupp ℏ z q p Q P hRead
  let χ := scaledCollarCutoff ha (collarBump hr hR)
  let F := transformSchwartz (collarCutError χ p)
  let ε := c * (K ^ M)⁻¹ / a
  let S := Real.sqrt (2 * ℏ) * (‖z‖ * ‖h‖)
  let V := (K ^ N)⁻¹ * S
  have hKp : 0 < K := zero_lt_one.trans_le hK
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hInv : (K ^ M)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hK)
  have hGap : ε ≤ αGate * K / a := by
    refine div_le_div_of_nonneg_right ?_ ha.le
    calc
      c * (K ^ M)⁻¹ ≤ c := mul_le_of_le_one_right hc.le hInv
      _ ≤ αGate := min_le_left _ _
      _ ≤ αGate * K := le_mul_of_one_le_right hαGate.le hK
  obtain ⟨hSmooth, _, _, hAnnulus, hGate⟩ := gatedCollarMomentum_spec hKp ha hαGate hβGate hd W h
    (t := ball (0 : Space3) b) isBounded_ball (fun j => by
      simpa only [mem_ball, dist_zero_right] using hSupp j)
  have hHole (k : Space3) (hk : ‖k‖ < ε) : transformSchwartz p k = 0 := by
    rw [hRead.momentumScalar k]
    have hZero (u : Space3) (hu : ‖u‖ < ε) :
        gatedCollarMomentum αGate βGate d K a h u = 0 :=
      hAnnulus u fun hIn => (not_lt_of_ge (hu.le.trans hGap)) hIn.1
    simp [cauchyPart, realMate, hZero k hk, hZero (-k) (by simpa only [norm_neg] using hk)]
  have hχ (x : Space3) : ‖χ x‖ ≤ 1 := by
    obtain ⟨hx, hx'⟩ := scaledCollarCutoff_bump_range ha hr hR x
    exact (Real.norm_of_nonneg hx).trans_le hx'
  have hSplit := momentum_inverseSquare_cutoff_bound p χ hε (mul_nonneg ha.le hRp.le) hHole hχ
    (collarCutoff_support ha hr hR)
  have hError : collarCutError χ p = -(p - SchwartzMap.smulLeftCLM ℝ (⇑χ) p) := by
    rw [collarCutError, neg_sub]
  have hNorm (k : Space3) :
      ‖transformSchwartz (p - SchwartzMap.smulLeftCLM ℝ (⇑χ) p) k‖ = ‖F k‖ := by
    dsimp [F]
    rw [hError, map_neg]
    exact (norm_neg _).symm
  simp only [hNorm] at hSplit
  have hP : (∫ x, ‖p x‖ ^ 2) ≤ βGate * (K / a) * S ^ 2 :=
    momentumScalar_annulus_mass ha hαGate hβGate hd hKp hRead hSmooth hAnnulus hGate
  have hTailP : (∫ k, ‖F k‖ ^ 2) ≤ K / a * (D * (K ^ (N + (M + 1)))⁻¹ * S) ^ 2 := by
    have hBound := (hTail K a hK ha h hSupp ℏ z q p Q P hRead).momentumScalar.integral_le
    norm_num [collarFourierMoment, collarFourierMomentDensity, F, χ, S] at hBound ⊢
    exact hBound
  have hLow :
      (2 / (3 * Real.pi)) * ε * (a * R) ^ 3 * (∫ x, ‖p x‖ ^ 2) ≤
        a / K * (B₁ * V ^ 2) := by
    calc
      _ ≤ (2 / (3 * Real.pi)) * ε * (a * R) ^ 3 * (βGate * (K / a) * S ^ 2) :=
        mul_le_mul_of_nonneg_left hP (by positivity)
      _ = _ := by
        dsimp [B₁, V, ε, M]
        rw [pow_add K (N + 1) (N + 1), pow_succ K N]
        field_simp [ha.ne', hKp.ne', pow_ne_zero _ hKp.ne', Real.pi_ne_zero]
  have hHigh : ε⁻¹ ^ 2 * (∫ k, ‖F k‖ ^ 2) ≤ a / K * (B₂ * V ^ 2) := by
    calc
      _ ≤ ε⁻¹ ^ 2 * (K / a * (D * (K ^ (N + (M + 1)))⁻¹ * S) ^ 2) :=
        mul_le_mul_of_nonneg_left hTailP (sq_nonneg _)
      _ = _ := by
        dsimp [B₂, V, ε]
        rw [pow_add K N (M + 1), pow_succ K M]
        field_simp [ha.ne', hKp.ne', pow_ne_zero _ hKp.ne', hc.ne']
  change Integrable (fun k => ‖k‖⁻¹ ^ 2 * ‖F k‖ ^ 2) ∧ _
  refine ⟨hSplit.1, hSplit.2.trans ((add_le_add hLow hHigh).trans_eq ?_)⟩
  have hCoefficient : B₁ * V ^ 2 + B₂ * V ^ 2 =
      (Real.sqrt (B₁ + B₂) * (K ^ N)⁻¹ * S) ^ 2 := by
    calc
      _ = (B₁ + B₂) * V ^ 2 := by ring
      _ = (Real.sqrt (B₁ + B₂) * V) ^ 2 := by
        symm
        rw [mul_pow, Real.sq_sqrt (add_nonneg hB₁ hB₂)]
      _ = _ := by rw [← mul_assoc]
  rw [← mul_add, hCoefficient]

end QG.Scalar.Binding
