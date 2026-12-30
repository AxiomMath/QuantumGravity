import QG.Scalar.Geometry.CalibrationNative.NativeScalarCurrentL2

/-! Low-frequency slopes of the original native prepared action. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry.NativeCoefficientPlacedCover

open ScalarModel ScalarModel.BH Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.FractionSymbol
  QG.Scalar.Fields QG.Scalar.Geometry.Dirichlet
open private taper_interval from QG.Scalar.Geometry.Radial.Evolution.RadialQuantifiedWidth
open private amplitude_translated normAmp_translate_exact from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private nativeLow_project_support from QG.Scalar.Geometry.CalibrationNative.NativeLowFittedEnergy
open private stageTapered_smoothEnergy from QG.Scalar.Geometry.CalibrationNative.NativePreparedScalarCurrent

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1300000

/-- Retained low directions satisfy the physical square-root (L^2)
estimate after translation, mesh projection, taper and energy weighting.
The cost is uniform in the stage and translation. -/
theorem stage_retained_scalar_rates_l2 {s : Schedule} {j : ℕ} (S : Stage s j)
    (hInstalled : ∀ w, Amplitude w → S.project w = nativeRadialPhysicalProject s j w)
    {v : Amp} (hv : Amplitude v) {ρ : ℝ}
    (hLow : ∀ k : Space3, ρ < ‖k‖ → v k = 0) (x : Space3) :
    let q := S.project (DS.translate x v)
    let w := toEnergy units (weightedAmp q fun k => S.taper ‖k‖)
    let M := 2 * Real.sqrt (units.hbar * (4 * ρ)) * normAmp v
    (MemLp (velocity w sc) 2 volume ∧ lpNorm (velocity w sc) 2 volume ≤ M) ∧
      ∀ i, MemLp (partialD (position w sc) i) 2 volume ∧
        lpNorm (partialD (position w sc) i) 2 volume ≤ M := by
  intro q w M
  have hx := amplitude_translated hv x
  have hq : Amplitude q := stage_project_amplitude S _
  have hqLow (k : Space3) (hk : 4 * ρ < ‖k‖) : q k = 0 :=
    nativeLow_project_support S hInstalled hx
      (fun p hp => by simp [DS.translate, hLow p hp]) hk
  have hNorm : normAmp q ≤ normAmp v := (S.normControl _ hx).trans_eq (normAmp_translate_exact v x)
  have hPrice : 2 * Real.sqrt (units.hbar * (4 * ρ)) * normAmp q ≤ M :=
    mul_le_mul_of_nonneg_left hNorm (by positivity)
  obtain ⟨⟨hV,hVP⟩,hG⟩ := low_tapered_scalar_rates_l2 hq hqLow S.taper (taper_interval S)
    (stageTapered_smoothEnergy S hq)
  exact ⟨⟨hV,hVP.trans hPrice⟩, fun i => ⟨(hG i).1,(hG i).2.trans hPrice⟩⟩

/-- The physical low-current slope at each actual translated native point
is bounded on the original ordinary Fourier direction. The only rate
prices in this bound are (L^2) prices of the four physical corrections. -/
theorem regularEnergyPrepared_low_retained_slope_le_l2
    {s : Schedule} {j : ℕ} (S : Stage s j)
    (hInstalled : ∀ w, Amplitude w → S.project w = nativeRadialPhysicalProject s j w)
    {lo hi : ℝ} (A : RegularEnergyAnnularCubic units lo hi)
    {z v : Amp} (hz : Amplitude z) (hv : Amplitude v) (hScalar : ScalarOnly v)
    {ρ : ℝ} (hρ : 4 * ρ < lo) (hLow : ∀ k : Space3, ρ < ‖k‖ → v k = 0)
    (x : Space3) (solve : Amp → Aux) (a : Aux)
    (Z : ℝ → AuxiliarySlot → ScalarCompletion 6) (hZ₀ : Z 0 = 0) (hZ : DifferentiableAt ℝ Z 0) :
    let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse A)
    let y := prepare (S.project (DS.translate x z))
    let w := toEnergy units (weightedAmp (S.project (DS.translate x v)) fun k => S.taper ‖k‖)
    let p (τ : ℝ) := S.project (DS.translate x (z + τ • v))
    let U := scalarConfigurationCorrection units y a
    let V := scalarMomentumCurrentCorrection units y a
    (∀ᶠ τ in 𝓝 (0 : ℝ), solve (y + τ • w) = strongRayAuxiliary a (τ, Z τ)) →
    Energy.Stationary units y 0 a →
    DifferentiableAt ℝ (fun t : StrongRayParameter =>
      Energy.action units (y + t.1 • w) 0 (strongRayAuxiliary a t)) 0 →
    |deriv (fun τ : ℝ =>
      Energy.action units (prepare (p τ)) 0 (solve (prepare (p τ))) -
        regularEnergyNativeFree S (p τ)) 0| ≤
      (2 * Real.sqrt (units.hbar * (4 * ρ)) * normAmp v) *
        (lpNorm U 2 volume + ∑ i, lpNorm (V i) 2 volume) := by
  intro prepare y w p U V hGraph hStat hAction
  have hq : Amplitude (S.project (DS.translate x z)) := stage_project_amplitude S _
  have hy : SmoothEnergy y := by
    change SmoothEnergy (toEnergy units (weightedAmp
      (regularEnergyAnnularInverse A (S.project (DS.translate x z))) fun k => S.taper ‖k‖))
    exact stageTapered_smoothEnergy S (amplitude_sub hq (regularEnergyAnnularShift_valid A _))
  obtain ⟨hU,hV⟩ := stationary_scalar_current_memLp hy hStat
  have hD := regularEnergyPrepared_low_retained_hasDerivAt_current
    S hInstalled A hz hv hScalar hρ hLow x solve a Z hZ₀ hZ hGraph hStat hAction
  have hRate := stage_retained_scalar_rates_l2 S hInstalled hv hLow x
  rw [hD.deriv]
  exact scalar_current_pair_l2 hU hV hRate.1 hRate.2

end QG.Scalar.Geometry.NativeCoefficientPlacedCover
