import QG.Scalar.Fields.Peierls.PeierlsBoundaryForm

/-! The screened energy and physical amplitudes of real canonical spectra. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Fields

open ScalarModel Boson

/-- The energy amplitude combining real angular configuration and momentum
in the boundary convention with skew sign q₁p₂ − p₁q₂. -/
def canonicalEnergyAmplitude (q p : Amp) : Amp := fun k =>
  (Real.sqrt 2 : ℂ)⁻¹ • ((‖k‖ : ℂ) • q k + Complex.I • p k)

private theorem canonicalEnergyAmplitude_apply (q p : Amp) (k : Space3) (a : Component) :
    canonicalEnergyAmplitude q p k a = (Real.sqrt 2 : ℂ)⁻¹ * ((‖k‖ : ℂ) * q k a + Complex.I * p k a) := rfl

private theorem canonicalEnergyAmplitude_screen {q p : Amp} {k : Space3}
    (hq : Screen k (q k)) (hp : Screen k (p k)) : Screen k (canonicalEnergyAmplitude q p k) :=
  screen_smul _ (screen_add (screen_smul _ hq) (screen_smul _ hp))

/-- Both the energy and the physical amplitudes are screened and in
Lebesgue L². Positions need one derivative for the energy amplitude and
half a derivative for the physical amplitude. Momenta use the inverse
half-order weight in the physical amplitude. -/
theorem canonicalEnergyAmplitude_valid (c : Constants) {q p : Amp}
    (hq : ∀ᵐ k ∂volume, Screen k (q k)) (hp : ∀ᵐ k ∂volume, Screen k (p k))
    (hq₁ : ∀ a, MemLp (fun k => ‖k‖ • q k a) 2 volume)
    (hqHalf : ∀ a, MemLp (fun k => Real.sqrt ‖k‖ • q k a) 2 volume)
    (hp₀ : ∀ a, MemLp (fun k => p k a) 2 volume)
    (hpHalf : ∀ a, MemLp (fun k => (Real.sqrt ‖k‖)⁻¹ • p k a) 2 volume) :
    Amplitude (canonicalEnergyAmplitude q p) ∧ Amplitude (toAmp c (canonicalEnergyAmplitude q p)) := by
  have hs : ∀ᵐ k ∂volume, Screen k (canonicalEnergyAmplitude q p k) := by
    filter_upwards [hq,hp] with k hq hp
    exact canonicalEnergyAmplitude_screen hq hp
  constructor
  · refine ⟨?_,hs⟩
    intro a
    exact ((hq₁ a).add ((hp₀ a).const_mul Complex.I)).const_mul ((Real.sqrt 2 : ℂ)⁻¹)
  · refine ⟨?_,?_⟩
    · intro a
      have h := ((hqHalf a).add ((hpHalf a).const_mul Complex.I)).const_mul
        ((Real.sqrt (c.hbar) : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹)
      apply h.ae_eq
      filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
      let r : ℂ := Real.sqrt ‖k‖
      have hR : r ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (norm_pos_iff.mpr hk)).ne'
      have hSq : r ^ 2 = (‖k‖ : ℂ) := by
        change (Real.sqrt ‖k‖ : ℂ) ^ 2 = (‖k‖ : ℂ)
        exact_mod_cast Real.sq_sqrt (norm_nonneg k)
      have hW : (Real.sqrt (c.hbar * ‖k‖) : ℂ)⁻¹ =
          (Real.sqrt c.hbar : ℂ)⁻¹ * r⁻¹ := by
        rw [Real.sqrt_mul c.quantum.le, Complex.ofReal_mul, mul_inv_rev]
        exact mul_comm _ _
      simp only [toAmp, weightedAmp, Pi.smul_apply, canonicalEnergyAmplitude_apply, Complex.real_smul,
        Complex.ofReal_inv, hW, Pi.add_apply]
      change ((Real.sqrt c.hbar : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
        (r * q k a + Complex.I * (r⁻¹ * p k a)) = _
      rw [← hSq]
      field_simp
    · filter_upwards [hs] with k hk
      change Screen k (((Real.sqrt (c.hbar * ‖k‖))⁻¹ : ℝ) • canonicalEnergyAmplitude q p k)
      convert screen_smul ((Real.sqrt (c.hbar * ‖k‖) : ℂ)⁻¹) hk using 1
      funext a
      simp only [Pi.smul_apply, Complex.real_smul, Complex.ofReal_inv, smul_eq_mul]

/-- Conjugate reflection recovers the two real spectra from the same
complex energy amplitude and preserves the prescribed momentum sign. -/
theorem canonicalEnergyAmplitude_boundary {q p : Amp}
    (hq : realMate q =ᵐ[volume] q) (hp : realMate p =ᵐ[volume] p) :
    boundaryPositionSpectrum (canonicalEnergyAmplitude q p) =ᵐ[volume] q ∧
      boundaryMomentumSpectrum (canonicalEnergyAmplitude q p) =ᵐ[volume] p := by
  have hs₀ : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hmate : ∀ᵐ k ∂volume, ∀ a, realMate (canonicalEnergyAmplitude q p) k a =
      (Real.sqrt 2 : ℂ)⁻¹ * ((‖k‖ : ℂ) * q k a - Complex.I * p k a) := by
    filter_upwards [hq,hp] with k hq hp
    intro a
    have hqa := congrFun hq a
    have hpa := congrFun hp a
    simp only [realMate, canonicalEnergyAmplitude_apply, norm_neg, map_mul, map_add, map_inv₀,
      Complex.conj_ofReal, Complex.conj_I] at hqa hpa ⊢
    rw [hqa,hpa]
    ring
  constructor
  · filter_upwards [hmate,Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hmate hk
    funext a
    have hn : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
    rw [boundaryPositionSpectrum, canonicalEnergyAmplitude_apply, hmate, Complex.ofReal_mul]
    field_simp
    ring_nf
    rw [hs]
  · filter_upwards [hmate] with k hmate
    funext a
    rw [boundaryMomentumSpectrum, canonicalEnergyAmplitude_apply, hmate]
    field_simp
    ring_nf
    rw [Complex.I_sq, hs]
    ring

end QG.Scalar.Fields
