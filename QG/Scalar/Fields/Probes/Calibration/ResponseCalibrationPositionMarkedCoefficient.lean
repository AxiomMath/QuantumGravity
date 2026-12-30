import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPositionCoefficientBounds
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPositionRowChart

/-! Measurability and compact momentum support for every incident mark. -/

noncomputable section
set_option quotPrecheck false
open Filter MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Removal Fields FittedTaylorWickSymmetry Canonical.BH.RegularFlow
open QG.Scalar.Geometry.Dirichlet
open private width_pos from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds

variable {j : ℕ} (c : Constants) (B : Assignment j) (L r : ℝ) (ε : Fin 3 → Bool)

local notation "o" => Fintype.card (TrialNegativeSlots ε)
local notation "i" => Fintype.card (TrialPositiveSlots ε)
local notation "ω" => responseCalibrationInstalledSlots ε
local notation "K" => responseCalibrationPolarizedPositionKernel c j (dyadicCut 0).rho step
  (patch L) r (radius B.1) (radius B.2.1) (unitBand j) (radius ∘ B.2.2) ω

private def installedModePair (u : Modes (1+(o+1))) (v : Modes (1+(i+1))) :
    ResponseCalibrationRowModes (i+1) (o+1) 0 :=
  ((u,v),(Fin.elim0,Fin.elim0))

private theorem installedMarkMomentum_measurable (d : ResponseCalibrationSevenSlots) :
    Measurable (fun p : Modes (1+(o+1)) × Modes (1+(i+1)) =>
      responseCalibrationRowMomentums ω (installedModePair ε p.1 p.2) d) := by
  have hout (a : Fin (1+(o+1))) :
      Measurable (fun p : Modes (1+(o+1)) × Modes (1+(i+1)) => p.1.1 a) :=
    (measurable_pi_apply a).comp measurable_fst.fst
  have hin (a : Fin (1+(i+1))) :
      Measurable (fun p : Modes (1+(o+1)) × Modes (1+(i+1)) => p.2.1 a) :=
    (measurable_pi_apply a).comp measurable_snd.fst
  rcases d with q | q
  · by_cases h : q = 0
    · simpa only [responseCalibrationRowMomentums, installedModePair, h, ite_true] using
        hout 0
    · simpa only [responseCalibrationRowMomentums, installedModePair, h, ite_false] using
        hin 0
  · cases h : (responseCalibrationInstalledSlots ε).symm q with
    | inl a =>
      simpa only [responseCalibrationRowMomentums, installedModePair, h, Sum.elim_inl] using
        hout (Fin.natAdd 1 a)
    | inr a =>
      simpa only [responseCalibrationRowMomentums, installedModePair, h, Sum.elim_inr] using
        hin (Fin.natAdd 1 a)

private theorem installedMarkMomentum_band {u : Modes (1+(o+1))} {v : Modes (1+(i+1))}
    (hu : u.1 ∈ trialLegSet (unitBand j) _) (hv : v.1 ∈ trialLegSet (unitBand j) _)
    (d : ResponseCalibrationSevenSlots) :
    responseCalibrationRowMomentums ω (installedModePair ε u v) d ∈ unitBand j := by
  rcases d with q | q
  · by_cases h : q = 0
    · simpa only [responseCalibrationRowMomentums, installedModePair, h, ite_true] using hu 0
    · simpa only [responseCalibrationRowMomentums, installedModePair, h, ite_false] using hv 0
  · cases h : (responseCalibrationInstalledSlots ε).symm q with
    | inl a =>
      simpa only [responseCalibrationRowMomentums, installedModePair, h, Sum.elim_inl] using hu (Fin.natAdd 1 a)
    | inr a =>
      simpa only [responseCalibrationRowMomentums, installedModePair, h, Sum.elim_inr] using hv (Fin.natAdd 1 a)

theorem installedPolarizedMarkedKernel_measurable (hL : 0 < L)
    (mark : ResponseCalibrationSevenSlots → Option Bool) :
    Measurable (fun z : Space3 × (Modes (1+(o+1)) × Modes (1+(i+1))) => K mark z.1 z.2.1 z.2.2) := by
  let Z := Space3 × (Modes (1+(o+1)) × Modes (1+(i+1)))
  have hp (d : ResponseCalibrationSevenSlots) :
      Measurable (fun z : Z =>
        (responseCalibrationEnergyMark c (mark d)
          (responseCalibrationRowMomentums ω (installedModePair ε z.2.1 z.2.2) d) : ℂ)) := by
    have hm := ((installedMarkMomentum_measurable ε d).comp
      (measurable_snd : Measurable (Prod.snd : Z → _))).norm.const_mul c.hbar
    rcases h : mark d with _ | (_ | _)
    · simpa only [h, responseCalibrationEnergyMark] using measurable_const
    · simpa only [h, responseCalibrationEnergyMark, Function.comp_apply, Pi.neg_apply] using hm.neg.complex_ofReal
    · simpa only [h, responseCalibrationEnergyMark, Function.comp_apply, Pi.neg_apply] using hm.complex_ofReal
  have he (z : Z) : K mark z.1 z.2.1 z.2.2 =
      installedPolarizedKernel c B L r ε z.1 z.2.1 z.2.2 *
        ∏ d : ResponseCalibrationSevenSlots, (responseCalibrationEnergyMark c (mark d)
          (responseCalibrationRowMomentums ω (installedModePair ε z.2.1 z.2.2) d) : ℂ) :=
    responseCalibration_polarizedPositionKernel_mark c j (dyadicCut 0).rho step (patch L)
      r (radius B.1) (radius B.2.1) (unitBand j) (radius ∘ B.2.2) ω mark z.1
      (installedModePair ε z.2.1 z.2.2)
  simp_rw [he]
  exact (installedPolarizedKernel_measurable c B L r ε hL).mul
    (Finset.measurable_prod _ fun d _ => hp d)

theorem installedPolarizedMarkedKernel_fixedBound (hL : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ mark b u v, ‖K mark b u v‖ ≤ C) ∧
      ∀ mark b u v, K mark b u v ≠ 0 →
        u.1 ∈ trialLegSet (unitBand j) (1+(o+1)) ∧
        v.1 ∈ trialLegSet (unitBand j) (1+(i+1)) := by
  obtain ⟨C, hC, hBound, hSupport⟩ := installedPolarizedKernel_fixedBound c B L r ε hL
  let D := max 1 (c.hbar * width j)
  have hD : 0 ≤ D := zero_le_one.trans (le_max_left _ _)
  have he (mark : ResponseCalibrationSevenSlots → Option Bool) (b : Space3) (u v) :
    K mark b u v = installedPolarizedKernel c B L r ε b u v *
      ∏ d : ResponseCalibrationSevenSlots, (responseCalibrationEnergyMark c (mark d)
        (responseCalibrationRowMomentums ω (installedModePair ε u v) d) : ℂ) :=
    responseCalibration_polarizedPositionKernel_mark c j (dyadicCut 0).rho step (patch L)
      r (radius B.1) (radius B.2.1) (unitBand j) (radius ∘ B.2.2) ω mark b
      (installedModePair ε u v)
  refine ⟨C * D ^ 7, mul_nonneg hC (pow_nonneg hD _), ?_, ?_⟩
  · intro mark b u v
    by_cases hn : installedPolarizedKernel c B L r ε b u v = 0
    · rw [he, hn, zero_mul, norm_zero]
      positivity
    obtain ⟨hu, hv⟩ := hSupport b u v hn
    rw [he, norm_mul, norm_prod]
    refine mul_le_mul (hBound b u v) ?_ (by positivity) hC
    have hp (d : ResponseCalibrationSevenSlots) :
      ‖(responseCalibrationEnergyMark c (mark d)
        (responseCalibrationRowMomentums ω (installedModePair ε u v) d) : ℂ)‖ ≤ D := by
      let q := responseCalibrationRowMomentums ω (installedModePair ε u v) d
      have hq : ‖q‖ ≤ width j := (installedMarkMomentum_band ε hu hv d).2.le
      have hE := (mul_le_mul_of_nonneg_left hq c.quantum.le).trans (le_max_right 1 _)
      have hE₀ : 0 ≤ c.hbar * ‖q‖ := mul_nonneg c.quantum.le (norm_nonneg _)
      change ‖(responseCalibrationEnergyMark c (mark d) q : ℂ)‖ ≤ D
      rcases h : mark d with _ | (_ | _)
      · simpa only [h, responseCalibrationEnergyMark, Complex.ofReal_one, norm_one] using le_max_left 1 (c.hbar * width j)
      · simpa only [h, responseCalibrationEnergyMark, Complex.norm_real, norm_neg,
          Real.norm_of_nonneg hE₀] using hE
      · simpa only [h, responseCalibrationEnergyMark, Complex.norm_real,
          Real.norm_of_nonneg hE₀] using hE
    calc
      _ ≤ ∏ _ : ResponseCalibrationSevenSlots, D :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun d _ => hp d)
      _ = D ^ 7 := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
  · intro mark b u v h
    apply hSupport b u v
    intro hz
    exact h (by rw [he, hz, zero_mul])

end QG.Scalar.Scattering.ParticleCalibration
