import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationChart
import QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialIntegrability
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalSchurPairing

/-! Weighted square moments and matrix-element bounds on the exact two-body
spectator measure with fixed unit-rest total. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

local notation "μ" n => fixedTotalSpectatorMeasure 0 0 n (1,0)
local notation "ν" n => occupationFibreMeasure (0+n) (1,0)
local notation "SectorHilbert" n => fixedTotalOccupation (0+n) (1,0) unitOccupationTotal_future

theorem occupationFibreMeasure_zero_univ_le (Q : Four) :
    occupationFibreMeasure 0 Q univ ≤ phaseTwo univ := by
  by_cases hQ : Q ∈ futureCone
  · have h : Measurable (boostedRestPair Q) := measurable_boostedRestPair.of_uncurry_left
    rw [occupationFibreMeasure, ite_eq_left hQ, Measure.map_apply h MeasurableSet.univ, preimage_univ]
  · simp [occupationFibreMeasure, hQ]

/-- A uniform incoming row bound controls every incoming spin-component
second moment through the shared spectators. -/
theorem fixedTotalQuartic_schur_moment_fst (n : ℕ) {K : Shell 2 × Shell 2 → ℝ≥0∞}
    (hK : Measurable K) (C : ℝ≥0∞)
    (hin : ∀ Q : Four, Q.1 ≤ 1 → ∀ᵐ p ∂occupationFibreMeasure 0 Q,
      (∫⁻ q, K (p,q) ∂occupationFibreMeasure 0 Q) ≤ C)
    (u : SectorHilbert n) (i : Spins (2+(0+n))) :
    (∫⁻ z, K (spectatorActiveShell 0 n z.1,spectatorActiveShell 0 n z.2) *
      ‖fixedTotalOccupationWave u z.1 i‖ₑ ^ (2 : ℕ) ∂μ n) ≤
      C * ENNReal.ofReal (‖u‖ ^ 2) := by
  let f (p : Shell (2+(0+n))) := ‖fixedTotalOccupationWave u p i‖ₑ ^ (2 : ℕ)
  have hf : Measurable f := (measurable_fixedTotalOccupationWave u i).enorm.pow_const 2
  have hm : Measurable (fun z : SpectatorShells 0 0 n =>
      K (spectatorActiveShell 0 n z.1,spectatorActiveShell 0 n z.2) * f z.1) :=
    (hK.comp (((measurable_spectatorActiveShell 0 n).comp measurable_fst).prodMk
    ((measurable_spectatorActiveShell 0 n).comp measurable_snd))).mul (hf.comp measurable_fst)
  have hs := fixedTotalSpectatorIntegral_incoming_le 0 0 n (P := (1,0))
    (show ((1,0) : Four).1 ≤ 1 from le_rfl) hK measurable_const hin hf
  change (∫⁻ z : SpectatorShells 0 0 n,
    K (spectatorActiveShell 0 n z.1,spectatorActiveShell 0 n z.2) * f z.1 ∂μ n) ≤ _
  rw [lintegral_fixedTotalSpectatorMeasure 0 0 n (1,0) hm]
  refine hs.trans ?_
  have hcf : Measurable (fun p => C * f p) := measurable_const.mul hf
  rw [← lintegral_occupationFibreMeasure _ _ hcf, lintegral_const_mul _ hf]
  exact mul_le_mul' le_rfl (fixedTotalOccupationWave_component_norm_le u i)

/-- A uniform outgoing row bound controls every outgoing spin-component
second moment through the shared spectators. -/
theorem fixedTotalQuartic_schur_moment_snd (n : ℕ) {K : Shell 2 × Shell 2 → ℝ≥0∞}
    (hK : Measurable K) (C : ℝ≥0∞)
    (hout : ∀ Q : Four, Q.1 ≤ 1 → ∀ᵐ q ∂occupationFibreMeasure 0 Q,
      (∫⁻ p, K (p,q) ∂occupationFibreMeasure 0 Q) ≤ C)
    (v : SectorHilbert n) (j : Spins (2+(0+n))) :
    (∫⁻ z, K (spectatorActiveShell 0 n z.1,spectatorActiveShell 0 n z.2) *
      ‖fixedTotalOccupationWave v z.2 j‖ₑ ^ (2 : ℕ) ∂μ n) ≤
      C * ENNReal.ofReal (‖v‖ ^ 2) := by
  let f (q : Shell (2+(0+n))) := ‖fixedTotalOccupationWave v q j‖ₑ ^ (2 : ℕ)
  have hf : Measurable f := (measurable_fixedTotalOccupationWave v j).enorm.pow_const 2
  have hm : Measurable (fun z : SpectatorShells 0 0 n =>
      K (spectatorActiveShell 0 n z.1,spectatorActiveShell 0 n z.2) * f z.2) :=
    (hK.comp (((measurable_spectatorActiveShell 0 n).comp measurable_fst).prodMk
    ((measurable_spectatorActiveShell 0 n).comp measurable_snd))).mul (hf.comp measurable_snd)
  have hs := fixedTotalSpectatorIntegral_outgoing_le 0 0 n (P := (1,0))
    (show ((1,0) : Four).1 ≤ 1 from le_rfl) hK measurable_const hout hf
  change (∫⁻ z : SpectatorShells 0 0 n,
    K (spectatorActiveShell 0 n z.1,spectatorActiveShell 0 n z.2) * f z.2 ∂μ n) ≤ _
  rw [lintegral_fixedTotalSpectatorMeasure 0 0 n (1,0) hm]
  refine hs.trans ?_
  have hcf : Measurable (fun q => C * f q) := measurable_const.mul hf
  rw [← lintegral_occupationFibreMeasure _ _ hcf, lintegral_const_mul _ hf]
  exact mul_le_mul' le_rfl (fixedTotalOccupationWave_component_norm_le v j)

end QG.Scalar.Scattering
