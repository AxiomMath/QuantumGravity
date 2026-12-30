import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealGapPlane
import QG.Scalar.Dynamics.Radiation.Counting.PulseJet

/-! The gap shell evaluated at comoving momenta with the laboratory cutoff. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Scattering Fields

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hilbert} {L : ℝ}

private theorem pulseGap_lab_apply (hL : 0 < L) (f : Amp) (k : Space3) (j : Component) :
    pulseLab L f (L⁻¹ • k) j = (L : ℂ)^2 * (Real.sqrt L : ℂ) * f k j := by
  have hpow : L ^ (3/2 : ℝ) = L * Real.sqrt L := by
    calc
      _ = L ^ (1 + 1/2 : ℝ) := by norm_num
      _ = _ := by rw [Real.rpow_add hL, Real.rpow_one, Real.sqrt_eq_rpow]
  simp only [pulseLab, Pi.smul_apply, Complex.real_smul, dilate, smul_smul,
    mul_inv_cancel₀ hL.ne', one_smul, hpow, Complex.ofReal_mul]
  ring

private theorem pulseGap_divided_scale (c : Constants) (hL : 0 < L)
    (b₀ b₁ j : Component) (z : Space3 × Space3) :
    relativeEntry_wickShell_physicalVertex c b₀ b₁ j (wickVertexPlane (L⁻¹ • z)) /
        (rareSplitGap (L⁻¹ • z) : ℂ) =
      (Real.sqrt L : ℂ) *
        (relativeEntry_wickShell_physicalVertex c b₀ b₁ j (wickVertexPlane z) /
          (rareSplitGap z : ℂ)) := by
  have hs := fastCubic_divided_scale c (inv_pos.mpr hL) b₀ b₁ j z
  rw [Real.sqrt_inv, Complex.ofReal_inv] at hs
  have hroot : (Real.sqrt L : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hL).ne'
  rw [← hs, ← mul_assoc, mul_inv_cancel₀ hroot, one_mul]

private theorem pulseGapDensity_scale (c : Constants) (hL : 0 < L)
    (f : Amp) (z : Space3 × Space3) :
    pulseGapDensity c (pulseLab L f) (L⁻¹ • z) = (L : ℂ)^8 * pulseGapDensity c f z := by
  simp only [pulseGapDensity, Prod.smul_fst, Prod.smul_snd, ← smul_add,
    pulseGap_lab_apply hL, pulseGap_divided_scale c hL, map_mul, map_pow, Complex.conj_ofReal,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
  have hroot : (Real.sqrt L : ℂ)^4 = (L : ℂ)^2 := by
    norm_cast
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hL.le]
  linear_combination (L : ℂ)^6 * conj (f z.1 (b 0)) * conj (f z.2 (b 1)) *
    (relativeEntry_wickShell_physicalVertex c (b 0) (b 1) j (wickVertexPlane z) /
      (rareSplitGap z : ℂ)) * f (z.1 + z.2) j * hroot

/-- The Cartesian integral of the actual scheduled ordered up-entry,
with the shell evaluated on the laboratory legs. -/
theorem pulseGapDensity_ordered (S : Sectors H) (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (hL : 0 < L) {f : Amp} (hf : Amplitude f) :
    let X := pulseLab L f
    let K := fun z => (rareReturn_gapShell cut D n (L⁻¹ • z) : ℂ) * pulseGapDensity c f z
    Integrable K ∧
      (L^2 : ℂ)⁻¹ * (Complex.I * c.hbar) *
        sectorInner (S.wave 2 (datedGapPower S 2 X))
          (datedGapRow c cut D n (S.wave 1 (datedGapPower S 1 X))) =
        Complex.I * ∫ z, K z := by
  intro X K
  let G := fun z => (rareReturn_gapShell cut D n z : ℂ) * pulseGapDensity c X z
  obtain ⟨hG, hLab⟩ := pulseGapDensity_lab S c cut D n (pulseLab_valid hL hf)
  change Integrable G at hG
  change sectorInner _ _ = (c.hbar : ℂ)⁻¹ * ∫ z, G z at hLab
  let : (volume : Measure (Space3 × Space3)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hScale (z : Space3 × Space3) : G (L⁻¹ • z) = (L^8 : ℝ) • K z := by
    simp only [G, X, K, pulseGapDensity_scale c hL, Complex.real_smul, Complex.ofReal_pow]
    ring
  have hInt := (hG.comp_smul (inv_ne_zero hL.ne')).congr (ae_of_all _ hScale)
  change Integrable ((L^8 : ℝ) • K) at hInt
  refine ⟨(integrable_smul_iff (pow_ne_zero 8 hL.ne') _).mp hInt, ?_⟩
  have hd : Module.finrank ℝ (Space3 × Space3) = 6 := by
    rw [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin]
  have hIntegral : (∫ z, G z) = (L^2 : ℝ) • ∫ z, K z := by
    have h := integral_congr_ae (ae_of_all volume hScale)
    rw [Measure.integral_comp_smul_of_nonneg volume _ _ (hR := (inv_pos.mpr hL).le),
      hd, inv_pow, inv_inv, integral_smul] at h
    calc
      _ = (L^6 : ℝ)⁻¹ • ((L^6 : ℝ) • ∫ z, G z) := by
        rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero 6 hL.ne'), one_smul]
      _ = _ := by
        rw [h, smul_smul, show (L^6 : ℝ)⁻¹ * L^8 = L^2 by field_simp [hL.ne']]
  rw [hLab, hIntegral, Complex.real_smul, Complex.ofReal_pow]
  field_simp [Complex.ofReal_ne_zero.mpr hL.ne', Complex.ofReal_ne_zero.mpr c.quantum.ne']

end QG.Scalar.Dynamics.Radiation
