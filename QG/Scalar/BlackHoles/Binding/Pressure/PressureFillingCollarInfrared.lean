import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingCollarMoments
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingInfraredCut

/-! Uniform inverse-frequency estimates for the scalar momentum cutoff error
of the actual gated Cauchy data. -/

noncomputable section

open Filter MeasureTheory Metric QG.ScalarModel QG.Boson QG.Boson.Labels
open scoped BigOperators Classical ComplexConjugate ContDiff InnerProductSpace SchwartzMap

namespace QG.Scalar.Binding

open PressureFillingInfraredCut (momentum_cutoff_bound)
open PressureFillingOneParticle (physicalAmp physicalAmp_pair)
open PressureFillingSmoothCollarMomentum (gatedCollarMomentum gatedCollarMomentum_spec)
open PressureFillingWeylHilbert (ComponentSpace FillingOperators componentOperator)
open PressureFillingWeylSharpNorm (fillingTT_component_gate_norm_le)
open private cauchyPart from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingCauchyInverse
open private collarBumpFunction from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingCollarCut

private theorem momentumPart_sq_le (g : Amp) (z : ℂ) (k : Space3) :
    ‖cauchyPart true (z • g) k sc‖ ^ 2 ≤
      ‖z‖ ^ 2 * ((‖g k sc‖ ^ 2 + ‖g (-k) sc‖ ^ 2) / 2) := by
  have hnorm : ‖cauchyPart true (z • g) k sc‖ ≤
      ‖z‖ * ((‖g k sc‖ + ‖g (-k) sc‖) / 2) := by
    simp only [cauchyPart, ite_true, norm_mul, norm_neg, norm_div, Complex.norm_I,
      show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc
      _ ≤ (1 / 2) * (‖(z • g) k sc‖ + ‖realMate (z • g) k sc‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
      _ = _ := by simp only [realMate, Complex.norm_conj, Pi.smul_apply, smul_eq_mul, norm_mul]; ring
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  nlinarith [sq_nonneg (‖g k sc‖ - ‖g (-k) sc‖)]

private theorem momentumScalar_annulus_mass {b α β δ η αGate βGate d K a ℏ : ℝ}
    {W : FillingOperators b α β δ η αGate βGate d K} {h : ComponentSpace Component}
    (ha : 0 < a) (hαGate : 0 < αGate) (hβGate : 0 ≤ βGate) (hd : 0 < d) (hK : 0 < K)
    {z : ℂ} {q p : Test} {Q P : TensorTest}
    (hRead : CollarCauchyRead ℏ (z • gatedCollarMomentum αGate βGate d K a h) q p Q P)
    (hSmooth : ContDiff ℝ ∞ (gatedCollarMomentum αGate βGate d K a h))
    (hAnnulus : ∀ k, ¬ (αGate * K / a < ‖k‖ ∧ ‖k‖ < βGate * K / a) →
      gatedCollarMomentum αGate βGate d K a h k = 0)
    (hGate : gatedCollarMomentum αGate βGate d K a h =ᵐ[volume]
      physicalAmp a (componentOperator W.gate h)) :
    (∫ x, ‖p x‖ ^ 2) ≤ βGate * (K / a) * (Real.sqrt (2 * ℏ) * (‖z‖ * ‖h‖)) ^ 2 := by
  let g := gatedCollarMomentum αGate βGate d K a h
  let v := componentOperator W.gate h
  have hV : ‖v‖ ≤ ‖h‖ := by
    simpa only [one_mul] using
      (componentOperator W.gate).le_of_opNorm_le
        (fillingTT_component_gate_norm_le hαGate hβGate hd W.gate_read) h
  have hOutside {k : Space3} (hk : ¬ ‖k‖ < βGate * (K / a)) : g k = 0 := by
    apply hAnnulus
    exact fun hIn => hk (by simpa only [mul_div_assoc] using hIn.2)
  have hInt (i : Component) : Integrable (fun k => ‖g k i‖ ^ 2) := by
    apply ((contDiff_pi.mp hSmooth i).continuous.norm.pow 2).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Space3) (βGate * (K / a)))
    intro k hk
    by_contra hOut
    apply hk
    have hk' : ¬ ‖k‖ < βGate * (K / a) := by
      rw [mem_closedBall, dist_zero_right, not_le] at hOut
      exact not_lt_of_ge hOut.le
    change ‖g k i‖ ^ (2 : ℕ) = 0
    simp [hOutside hk']
  have hPair : pairAmp g g = pairAmp (physicalAmp a v) (physicalAmp a v) :=
    integral_congr_ae (hGate.mono fun k hk => by
      change g k = physicalAmp a v k at hk
      simp only [hk])
  have hMass : (∫ k, ∑ i, ‖g k i‖ ^ 2) = ‖v‖ ^ 2 := by
    have hEq : pairAmp g g = (((∫ k, ∑ i, ‖g k i‖ ^ 2) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      exact ae_of_all _ fun k => by
        change (∑ i, conj (g k i) * g k i) = (((∑ i, ‖g k i‖ ^ 2) : ℝ) : ℂ)
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun i _ => by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    rw [hPair, physicalAmp_pair ha] at hEq
    exact (congrArg Complex.re hEq).symm.trans (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
  have hScalar : (∫ k, ‖g k sc‖ ^ 2) ≤ ‖h‖ ^ 2 := by
    calc
      _ ≤ ∫ k, ∑ i, ‖g k i‖ ^ 2 := integral_mono (hInt sc)
        (integrable_finsetSum _ fun i _ => hInt i) fun k =>
          Finset.single_le_sum (fun i _ => sq_nonneg ‖g k i‖) (Finset.mem_univ sc)
      _ = ‖v‖ ^ 2 := hMass
      _ ≤ ‖h‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hV 2
  let A : ℝ := Real.sqrt (2 * ℏ) ^ 2 * (βGate * (K / a)) * ‖z‖ ^ 2
  let density : Space3 → ℝ := fun k => (‖g k sc‖ ^ 2 + ‖g (-k) sc‖ ^ 2) / 2
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hPoint (k : Space3) : ‖transformSchwartz p k‖ ^ 2 ≤ A * density k := by
    by_cases hk : ‖k‖ < βGate * (K / a)
    · rw [hRead.momentumScalar k, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        mul_pow, mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (norm_nonneg _)]
      calc
        _ ≤ Real.sqrt (2 * ℏ) ^ 2 * (βGate * (K / a)) *
            (‖z‖ ^ 2 * density k) := mul_le_mul
          (mul_le_mul_of_nonneg_left hk.le (sq_nonneg _)) (momentumPart_sq_le g z k)
          (sq_nonneg _) (by positivity)
        _ = _ := by dsimp [A]; ring
    · have hNeg : ¬ ‖-k‖ < βGate * (K / a) := by simpa only [norm_neg] using hk
      have hZero : transformSchwartz p k = 0 := by
        rw [hRead.momentumScalar k]
        have hk₀ : gatedCollarMomentum αGate βGate d K a h k = 0 := hOutside hk
        have hNeg₀ : gatedCollarMomentum αGate βGate d K a h (-k) = 0 := hOutside hNeg
        simp [cauchyPart, realMate, hk₀, hNeg₀]
      rw [hZero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact mul_nonneg hA (by dsimp [density]; positivity)
  have hNeg := Measure.measurePreserving_neg (μ := (volume : Measure Space3))
  have hNegInt : Integrable (fun k => ‖g (-k) sc‖ ^ 2) :=
    hNeg.integrable_comp_of_integrable (hInt sc)
  have hNegMass : (∫ k, ‖g (-k) sc‖ ^ 2) = ∫ k, ‖g k sc‖ ^ 2 :=
    hNeg.integral_comp (MeasurableEquiv.neg Space3).measurableEmbedding (fun k => ‖g k sc‖ ^ 2)
  have hDensity : (∫ k, density k) = ∫ k, ‖g k sc‖ ^ 2 := by
    dsimp [density]
    rw [integral_div, integral_add (hInt sc) hNegInt, hNegMass]
    ring
  rw [← QG.Scalar.Evaporation.TerminalShellAmplitude.transformSchwartz_integral_sq p]
  calc
    _ ≤ ∫ k, A * density k := integral_mono
      ((integrable_collarFourierMomentDensity 0 p).congr
        (ae_of_all _ fun k => by simp [collarFourierMomentDensity]))
      (((hInt sc).add hNegInt).div_const 2 |>.const_mul A) hPoint
    _ = A * (∫ k, ‖g k sc‖ ^ 2) := by rw [integral_const_mul, hDensity]
    _ ≤ A * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_left hScalar hA
    _ = _ := by dsimp [A]; ring

private theorem collarCutoff_support {a r R : ℝ} (ha : 0 < a) (hr : 0 < r) (hR : r < R) :
    Function.support (⇑(scaledCollarCutoff ha (collarBump hr hR))) ⊆ ball (0 : Space3) (a * R) := by
  intro y hy
  by_contra hOff
  apply hy
  rw [scaledCollarCutoff_apply]
  change collarBumpFunction hr hR (a⁻¹ • y) = 0
  apply (collarBumpFunction hr hR).zero_of_le_dist
  change R ≤ dist (a⁻¹ • y) 0
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
  have hY : a * R ≤ ‖y‖ := by simpa only [mem_ball, dist_zero_right, not_lt] using hOff
  calc
    R = a⁻¹ * (a * R) := by rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
    _ ≤ a⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left hY (inv_nonneg.mpr ha.le)

/-- The actual scalar momentum error of the compact Cauchy cutoff has an
integrable inverse-frequency density and arbitrary power decay in the
dimensionless scale `K`. The constant is uniform over the physical length,
field parameter, scalar prefactor, collar input and the literal filling
operators with the stated gate. -/
theorem gatedCollarCauchyCutMomentumInfrared_tail {αGate βGate d b ρ R : ℝ}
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
          Integrable (fun k => ‖k‖⁻¹ * ‖F k‖ ^ 2) ∧
            (∫ k, ‖k‖⁻¹ * ‖F k‖ ^ 2) ≤
              (C * (K ^ N)⁻¹ * (Real.sqrt (2 * ℏ) * (‖z‖ * ‖h‖))) ^ 2 := by
  obtain ⟨D, hD, hTail⟩ := gatedCollarCauchyCutFourierMoment_tail hαGate hβGate hd hρ hr hR
    0 (N + (N + 1))
  let c := min αGate 1
  have hc : 0 < c := lt_min hαGate zero_lt_one
  have hRp : 0 < R := hr.trans hR
  let B₁ := (1 / (3 * Real.pi)) * c ^ 2 * R ^ 3 * βGate
  let B₂ := D ^ 2 / c
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hB₂ : 0 ≤ B₂ := by dsimp [B₂]; positivity
  refine ⟨Real.sqrt (B₁ + B₂), Real.sqrt_nonneg _, ?_⟩
  intro K a hK ha α β δ η W h hSupp ℏ z q p Q P hRead
  let χ := scaledCollarCutoff ha (collarBump hr hR)
  let F := transformSchwartz (collarCutError χ p)
  let ε := c * (K ^ (N + 1))⁻¹ / a
  let S := Real.sqrt (2 * ℏ) * (‖z‖ * ‖h‖)
  let V := (K ^ N)⁻¹ * S
  have hKp : 0 < K := zero_lt_one.trans_le hK
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hInv (n : ℕ) : (K ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hK)
  have hGap : ε ≤ αGate * K / a := by
    refine div_le_div_of_nonneg_right ?_ ha.le
    calc
      c * (K ^ (N + 1))⁻¹ ≤ c := mul_le_of_le_one_right hc.le (hInv (N + 1))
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
  have hSplit := momentum_cutoff_bound p χ hε (mul_nonneg ha.le hRp.le) hHole hχ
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
  have hTailP : (∫ k, ‖F k‖ ^ 2) ≤ K / a * (D * (K ^ (N + (N + 1)))⁻¹ * S) ^ 2 := by
    have hBound := (hTail K a hK ha h hSupp ℏ z q p Q P hRead).momentumScalar.integral_le
    norm_num [collarFourierMoment, collarFourierMomentDensity, F, χ, S] at hBound ⊢
    exact hBound
  have hLow : (1 / (3 * Real.pi)) * ε ^ 2 * (a * R) ^ 3 * (∫ x, ‖p x‖ ^ 2) ≤ B₁ * V ^ 2 := by
    calc
      _ ≤ (1 / (3 * Real.pi)) * ε ^ 2 * (a * R) ^ 3 * (βGate * (K / a) * S ^ 2) :=
        mul_le_mul_of_nonneg_left hP (by positivity)
      _ = B₁ * V ^ 2 * K⁻¹ := by
        dsimp [B₁, V, ε]
        rw [pow_succ K N]
        field_simp [ha.ne', hKp.ne', pow_ne_zero _ hKp.ne', Real.pi_ne_zero]
      _ ≤ B₁ * V ^ 2 := mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hK)
  have hHigh : ε⁻¹ * (∫ k, ‖F k‖ ^ 2) ≤ B₂ * V ^ 2 := by
    calc
      _ ≤ ε⁻¹ * (K / a * (D * (K ^ (N + (N + 1)))⁻¹ * S) ^ 2) :=
        mul_le_mul_of_nonneg_left hTailP (inv_nonneg.mpr hε.le)
      _ = B₂ * V ^ 2 * (K ^ N)⁻¹ := by
        dsimp [B₂, V, ε]
        rw [pow_add K N (N + 1), pow_succ K N]
        field_simp [ha.ne', hKp.ne', pow_ne_zero _ hKp.ne', hc.ne']
      _ ≤ B₂ * V ^ 2 := mul_le_of_le_one_right (by positivity) (hInv N)
  change Integrable (fun k => ‖k‖⁻¹ * ‖F k‖ ^ 2) ∧ _
  refine ⟨hSplit.1, hSplit.2.trans ((add_le_add hLow hHigh).trans_eq ?_)⟩
  calc
    B₁ * V ^ 2 + B₂ * V ^ 2 = (B₁ + B₂) * V ^ 2 := by ring
    _ = (Real.sqrt (B₁ + B₂) * V) ^ 2 := by
      symm
      rw [mul_pow, Real.sq_sqrt (add_nonneg hB₁ hB₂)]
    _ = _ := by rw [← mul_assoc]

end QG.Scalar.Binding
