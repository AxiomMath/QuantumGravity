import QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpectatorSchur
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Weighted Schur integrability on the exact fixed-total measure, including
all number-changing vertices. -/

noncomputable section
open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

/-- A fixed spin entry admits the standard weighted Schur bound with the
incoming and outgoing costs measured on their respective occupations. -/
theorem fixedTotalSpectator_schur (a b n : ℕ) {E : ℝ} {P : Four}
    (hP : P.1 ≤ E) {K : Shell (2+a) × Shell (2+b) → ℂ} (hK : Measurable K)
    {L : Shell (2+a) → ℝ≥0∞} (hL : Measurable L)
    {R : Shell (2+b) → ℝ≥0∞} (hR : Measurable R)
    (hin : ∀ Q : Four, Q.1 ≤ E → ∀ᵐ p ∂occupationFibreMeasure a Q,
      (∫⁻ q, ‖K (p,q)‖ₑ ∂occupationFibreMeasure b Q) ≤ L p)
    (hout : ∀ Q : Four, Q.1 ≤ E → ∀ᵐ q ∂occupationFibreMeasure b Q,
      (∫⁻ p, ‖K (p,q)‖ₑ ∂occupationFibreMeasure a Q) ≤ R q)
    {u : Shell (2+(a+n)) → ℂ} {v : Shell (2+(b+n)) → ℂ}
    (hu : Measurable u) (hv : Measurable v) :
    let μ := fixedTotalSpectatorMeasure a b n P
    let κ (z : SpectatorShells a b n) :=
      K (spectatorActiveShell a n z.1, spectatorActiveShell b n z.2)
    let U := ∫⁻ p, L (spectatorActiveShell a n p) * ‖u p‖ₑ ^ 2 ∂occupationFibreMeasure (a+n) P
    let V := ∫⁻ q, R (spectatorActiveShell b n q) * ‖v q‖ₑ ^ 2 ∂occupationFibreMeasure (b+n) P
    (∫⁻ z, ‖conj (v z.2) * κ z * u z.1‖ₑ ∂μ) ≤ U ^ (1/2 : ℝ) * V ^ (1/2 : ℝ) := by
  intro μ κ U V
  have hκ : Measurable κ := hK.comp
    (((measurable_spectatorActiveShell a n).comp measurable_fst).prodMk
      ((measurable_spectatorActiveShell b n).comp measurable_snd))
  let w (z : SpectatorShells a b n) := ENNReal.ofReal (Real.sqrt ‖κ z‖)
  let f (z : SpectatorShells a b n) := w z * ‖u z.1‖ₑ
  let g (z : SpectatorShells a b n) := w z * ‖v z.2‖ₑ
  have hw : Measurable w := hκ.norm.sqrt.ennreal_ofReal
  have hf : Measurable f := hw.mul (hu.comp measurable_fst).enorm
  have hg : Measurable g := hw.mul (hv.comp measurable_snd).enorm
  have hw2 (z : SpectatorShells a b n) : w z ^ (2 : ℕ) = ‖κ z‖ₑ := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (norm_nonneg _), ofReal_norm]
  have hprod (z : SpectatorShells a b n) : ‖conj (v z.2) * κ z * u z.1‖ₑ = f z * g z := by
    rw [enorm_mul, enorm_mul, RCLike.enorm_conj, ← hw2]
    dsimp only [f, g]
    ring
  have hf2 : (∫⁻ z, f z ^ (2 : ℕ) ∂μ) ≤ U := by
    simp only [f, mul_pow, hw2]
    have hm : Measurable (fun z : SpectatorShells a b n => ‖κ z‖ₑ * ‖u z.1‖ₑ ^ 2) :=
      hκ.enorm.mul ((hu.comp measurable_fst).enorm.pow_const 2)
    dsimp only [μ]
    rw [lintegral_fixedTotalSpectatorMeasure a b n P hm]
    exact (fixedTotalSpectatorIntegral_incoming_le a b n hP hK.enorm hL hin (hu.enorm.pow_const 2)).trans_eq
      (lintegral_occupationFibreMeasure (a+n) P
        ((hL.comp (measurable_spectatorActiveShell a n)).mul (hu.enorm.pow_const 2))).symm
  have hg2 : (∫⁻ z, g z ^ (2 : ℕ) ∂μ) ≤ V := by
    simp only [g, mul_pow, hw2]
    have hm : Measurable (fun z : SpectatorShells a b n => ‖κ z‖ₑ * ‖v z.2‖ₑ ^ 2) :=
      hκ.enorm.mul ((hv.comp measurable_snd).enorm.pow_const 2)
    dsimp only [μ]
    rw [lintegral_fixedTotalSpectatorMeasure a b n P hm]
    exact (fixedTotalSpectatorIntegral_outgoing_le a b n hP hK.enorm hR hout (hv.enorm.pow_const 2)).trans_eq
      (lintegral_occupationFibreMeasure (b+n) P
        ((hR.comp (measurable_spectatorActiveShell b n)).mul (hv.enorm.pow_const 2))).symm
  simp_rw [hprod]
  have h2 : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ h2 hf.aemeasurable hg.aemeasurable
  simp only [ENNReal.rpow_two] at h
  exact h.trans (mul_le_mul' (ENNReal.rpow_le_rpow hf2 (by norm_num)) (ENNReal.rpow_le_rpow hg2 (by norm_num)))

end QG.Scalar.Scattering
