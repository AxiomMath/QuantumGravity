import QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticSchurMoment
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOrdinaryRows

/-! Balanced square moments on the exact unit-rest shared-spectator measure. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

open private fixedTotal_balanced_rows from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOrdinaryRows
open private massBalance_inv from QG.Scalar.Scattering.Collision.Generators.OrdinaryBalancedSchur

local notation "RestSector" n => fixedTotalOccupation n (1,0) unitOccupationTotal_future
local notation "μ[" a "," b "," n "]" => fixedTotalSpectatorMeasure a b n (1,0)

private theorem fixedTotal_schur_moment_fst (a b n : ℕ) {K : Shell (2+a) × Shell (2+b) → ℝ≥0∞}
    (hK : Measurable K) (C : ℝ≥0∞)
    (hin : ∀ Q : Four, Q.1 ≤ 1 → ∀ᵐ p ∂occupationFibreMeasure a Q,
      (∫⁻ q, K (p,q) ∂occupationFibreMeasure b Q) ≤ C)
    (u : RestSector (a+n)) (i : Spins (2+(a+n))) :
    (∫⁻ z, K (spectatorActiveShell a n z.1,spectatorActiveShell b n z.2) *
      ‖fixedTotalOccupationWave u z.1 i‖ₑ ^ (2 : ℕ) ∂μ[a,b,n]) ≤
      C * ENNReal.ofReal (‖u‖ ^ 2) := by
  let f (p : Shell (2+(a+n))) := ‖fixedTotalOccupationWave u p i‖ₑ ^ (2 : ℕ)
  have hf : Measurable f := (measurable_fixedTotalOccupationWave u i).enorm.pow_const 2
  have hm : Measurable (fun z : SpectatorShells a b n =>
      K (spectatorActiveShell a n z.1,spectatorActiveShell b n z.2) * f z.1) :=
    (hK.comp (((measurable_spectatorActiveShell a n).comp measurable_fst).prodMk
    ((measurable_spectatorActiveShell b n).comp measurable_snd))).mul (hf.comp measurable_fst)
  have hs := fixedTotalSpectatorIntegral_incoming_le a b n (P := (1,0))
    (show ((1,0) : Four).1 ≤ 1 from le_rfl) hK measurable_const hin hf
  change (∫⁻ z : SpectatorShells a b n,
    K (spectatorActiveShell a n z.1,spectatorActiveShell b n z.2) * f z.1 ∂μ[a,b,n]) ≤ _
  rw [lintegral_fixedTotalSpectatorMeasure a b n (1,0) hm]
  refine hs.trans ?_
  have hcf : Measurable (fun p => C * f p) := measurable_const.mul hf
  rw [← lintegral_occupationFibreMeasure _ _ hcf, lintegral_const_mul _ hf]
  exact mul_le_mul' le_rfl (fixedTotalOccupationWave_component_norm_le u i)

private theorem fixedTotal_schur_moment_snd (a b n : ℕ) {K : Shell (2+a) × Shell (2+b) → ℝ≥0∞}
    (hK : Measurable K) (C : ℝ≥0∞)
    (hout : ∀ Q : Four, Q.1 ≤ 1 → ∀ᵐ q ∂occupationFibreMeasure b Q,
      (∫⁻ p, K (p,q) ∂occupationFibreMeasure a Q) ≤ C)
    (v : RestSector (b+n)) (j : Spins (2+(b+n))) :
    (∫⁻ z, K (spectatorActiveShell a n z.1,spectatorActiveShell b n z.2) *
      ‖fixedTotalOccupationWave v z.2 j‖ₑ ^ (2 : ℕ) ∂μ[a,b,n]) ≤
      C * ENNReal.ofReal (‖v‖ ^ 2) := by
  let f (q : Shell (2+(b+n))) := ‖fixedTotalOccupationWave v q j‖ₑ ^ (2 : ℕ)
  have hf : Measurable f := (measurable_fixedTotalOccupationWave v j).enorm.pow_const 2
  have hm : Measurable (fun z : SpectatorShells a b n =>
      K (spectatorActiveShell a n z.1,spectatorActiveShell b n z.2) * f z.2) :=
    (hK.comp (((measurable_spectatorActiveShell a n).comp measurable_fst).prodMk
    ((measurable_spectatorActiveShell b n).comp measurable_snd))).mul (hf.comp measurable_snd)
  have hs := fixedTotalSpectatorIntegral_outgoing_le a b n (P := (1,0))
    (show ((1,0) : Four).1 ≤ 1 from le_rfl) hK measurable_const hout hf
  change (∫⁻ z : SpectatorShells a b n,
    K (spectatorActiveShell a n z.1,spectatorActiveShell b n z.2) * f z.2 ∂μ[a,b,n]) ≤ _
  rw [lintegral_fixedTotalSpectatorMeasure a b n (1,0) hm]
  refine hs.trans ?_
  have hcf : Measurable (fun p => C * f p) := measurable_const.mul hf
  rw [← lintegral_occupationFibreMeasure _ _ hcf, lintegral_const_mul _ hf]
  exact mul_le_mul' le_rfl (fixedTotalOccupationWave_component_norm_le v j)

/-- The rest active mass envelope for a transported ordinary coefficient. -/
def fixedTotalOrdinaryEnvelope (a b : ℕ) (C : ℝ) (z : Shell (2+a) × Shell (2+b)) : ℝ :=
  C / invariantMass (total z.1) ^ (a+b)

theorem measurable_fixedTotalOrdinaryEnvelope (a b : ℕ) (C : ℝ) :
    Measurable (fixedTotalOrdinaryEnvelope a b C) := by
  unfold fixedTotalOrdinaryEnvelope invariantMass total nullVec minkowski
  fun_prop

/-- Opposite mass-balance factors give finite weighted square moments
of the ordinary envelope on the same shared-spectator measure. -/
theorem fixedTotalRestOrdinaryEnvelope_moments (a b n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (u : RestSector (a+n)) (v : RestSector (b+n))
    (i : Spins (2+(a+n))) (j : Spins (2+(b+n))) :
    let ξ (z : SpectatorShells a b n) :=
      (spectatorActiveShell a n z.1, spectatorActiveShell b n z.2)
    let E := fixedTotalOrdinaryEnvelope a b C
    let θ := ordinaryMassBalance a b
    (∫⁻ z, ENNReal.ofReal (E (ξ z) * θ (ξ z)) *
      ‖fixedTotalOccupationWave u z.1 i‖ₑ ^ (2 : ℕ) ∂μ[a,b,n]) ≤
        (ENNReal.ofReal C * occupationRestMeasure b univ) * ENNReal.ofReal (‖u‖ ^ 2) ∧
    (∫⁻ z, ENNReal.ofReal (E (ξ z) * (θ (ξ z))⁻¹) *
      ‖fixedTotalOccupationWave v z.2 j‖ₑ ^ (2 : ℕ) ∂μ[a,b,n]) ≤
        (ENNReal.ofReal C * occupationRestMeasure a univ) * ENNReal.ofReal (‖v‖ ^ 2) := by
  intro ξ E θ
  let W : KernelRS (2+a) (2+b) := fun p q _ _ => (E (p,q) : ℂ)
  have hp (p : Shell (2+a)) (q : Shell (2+b)) :
      ‖W p q (fun _ => sc) (fun _ => sc)‖ * invariantMass (total p)^(a+b) ≤ C := by
    have hm : 0 ≤ invariantMass (total p) ^ (a+b) := pow_nonneg (Real.sqrt_nonneg _) _
    change ‖((C / invariantMass (total p) ^ (a+b) : ℝ) : ℂ)‖ * _ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hC hm)]
    change C / invariantMass (total p) ^ (a+b) * _ ≤ C
    by_cases h : invariantMass (total p) ^ (a+b) = 0
    · simp [h, hC]
    · exact (div_mul_cancel₀ C h).le
  have hrow (Q : Four) (hQ : Q.1 ≤ 1) :=
    fixedTotal_balanced_rows a b W (fun _ => sc) (fun _ => sc) hC (fun p q _ _ => hp p q) Q hQ
  have hn (p : Shell (2+a)) (q : Shell (2+b)) :
      ‖W p q (fun _ => sc) (fun _ => sc)‖ = E (p,q) := by
    apply Complex.norm_of_nonneg
    exact div_nonneg hC (pow_nonneg (Real.sqrt_nonneg _) _)
  have hE : Measurable E := measurable_fixedTotalOrdinaryEnvelope a b C
  have hθ : Measurable θ := measurable_ordinaryMassBalance a b
  constructor
  · exact fixedTotal_schur_moment_fst a b n (hE.mul hθ).ennreal_ofReal
      (ENNReal.ofReal C * occupationRestMeasure b univ) (fun Q hQ => by
        simpa only [hn, θ, Pi.mul_apply, Pi.inv_apply] using (hrow Q hQ).1) u i
  · exact fixedTotal_schur_moment_snd a b n (hE.mul hθ.inv).ennreal_ofReal
      (ENNReal.ofReal C * occupationRestMeasure a univ) (fun Q hQ => by
        simpa only [hn, θ, Pi.mul_apply, Pi.inv_apply] using (hrow Q hQ).2) v j

end QG.Scalar.Scattering
