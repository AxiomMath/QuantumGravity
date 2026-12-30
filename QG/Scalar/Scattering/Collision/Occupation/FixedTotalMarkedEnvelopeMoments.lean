import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedSoftEnvelope
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestBalancedMoment
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedPairing

/-! One-sided square moments on the exact unit-rest shared-spectator measure. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

open private fixedTotal_schur_moment_fst fixedTotal_schur_moment_snd
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestBalancedMoment
open private occupationPair_mass_le phaseTwo_mass_ne_top
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedPairing
open private invariantMass_le_lab_energy from QG.Scalar.Scattering.Collision.Occupation.PairEnergySmallSchur

local notation "RestSector" n => fixedTotalOccupation n (1,0) unitOccupationTotal_future
local notation "μ[" n "]" => fixedTotalSpectatorMeasure 0 1 n (1,0)

private theorem occupationTriple_mass_le_one (Q : Four) (hQ : Q.1 ≤ 1) :
    occupationFibreMeasure 1 Q univ ≤ occupationRestMeasure 1 univ := by
  by_cases h : Q ∈ futureCone
  · rw [occupationFibreMeasure_univ_eq 1 h]
    apply mul_le_of_le_one_left' _
    have hm := (invariantMass_le_lab_energy h).trans hQ
    apply ENNReal.ofReal_le_one.mpr
    exact pow_le_one₀ (Real.sqrt_nonneg _) hm
  · rw [← lintegral_one, lintegral_occupationFibreMeasure 1 Q measurable_const,
      occupationFibreIntegral_eq_zero_outside 1 h]
    exact zero_le

/-- The squared marked envelope has a uniform pair-side moment. The
outgoing triple requires only the plain moment of the wave. -/
theorem exists_fixedTotalMarkedEnvelope_moments :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (a : Fin 3) (n : ℕ)
      (u : RestSector (0+n)) (v : RestSector (1+n)) (l : Spins (2+(0+n))) (r : Spins (2+(1+n))),
    let E (z : SpectatorShells 0 1 n) := fixedTotalMarkedSoftEnvelope a
      (spectatorActiveShell 0 n z.1, spectatorActiveShell 1 n z.2)
    (∫⁻ z, ENNReal.ofReal (E z ^ (2 : ℕ)) *
      ‖fixedTotalOccupationWave u z.1 l‖ₑ ^ (2 : ℕ) ∂μ[n]) ≤ C * ENNReal.ofReal (‖u‖ ^ 2) ∧
    (∫⁻ z, ‖fixedTotalOccupationWave u z.1 l‖ₑ ^ (2 : ℕ) ∂μ[n]) ≤
      occupationRestMeasure 1 univ * ENNReal.ofReal (‖u‖ ^ 2) ∧
    (∫⁻ z, ‖fixedTotalOccupationWave v z.2 r‖ₑ ^ (2 : ℕ) ∂μ[n]) ≤
      phaseTwo univ * ENNReal.ofReal (‖v‖ ^ 2) := by
  obtain ⟨C,hC,hrow⟩ := exists_fixedTotalMarkedSoftEnvelope_square_row
  refine ⟨C,hC,?_⟩
  intro a n u v l r E
  refine ⟨?_, ?_, ?_⟩
  · let K (z : Shell 2 × Shell 3) := ENNReal.ofReal (fixedTotalMarkedSoftEnvelope a z ^ (2 : ℕ))
    have hK : Measurable K :=
      ((measurable_fixedTotalMarkedSoftEnvelope a).pow_const 2).ennreal_ofReal
    have hK_eq (z : Shell 2 × Shell 3) :
        ‖(fixedTotalMarkedSoftEnvelope a z : ℂ)‖ₑ ^ (2 : ℕ) = K z := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (nonneg_fixedTotalMarkedSoftEnvelope _ _),
        ← ENNReal.ofReal_pow (nonneg_fixedTotalMarkedSoftEnvelope _ _)]
    exact fixedTotal_schur_moment_fst 0 1 n hK C (fun Q hQ => by
      simpa only [hK_eq] using hrow 1 a Q hQ) u l
  · have h := fixedTotal_schur_moment_fst 0 1 n (K := fun _ => 1) measurable_const
        (occupationRestMeasure 1 univ) (fun Q hQ => ae_of_all _ fun _ => by
          simpa only [lintegral_one] using occupationTriple_mass_le_one Q hQ) u l
    simpa only [one_mul] using h
  · have h := fixedTotal_schur_moment_snd 0 1 n (K := fun _ => 1) measurable_const
        (phaseTwo univ) (fun Q _ => ae_of_all _ fun _ => by
          simpa only [lintegral_one] using occupationPair_mass_le Q) v r
    simpa only [one_mul] using h

end QG.Scalar.Scattering
