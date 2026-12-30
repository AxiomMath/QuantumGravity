import QG.Scalar.Geometry.CalibrationNative.NativePreparedLowSlope
import QG.Scalar.Geometry.CalibrationNative.NativeFrozenScalarCurrent
import QG.Scalar.Geometry.CalibrationNative.NativeScalarFourierPair
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsError

/-! The paired physical scalar current on the original prepared low ray. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry.NativeCoefficientPlacedCover
open ScalarModel ScalarModel.BH Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.FractionSymbol
  QG.Scalar.Fields QG.Scalar.Geometry.Dirichlet QG.Boson.TensorTests
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private regularEnergyPrepared_tapered_xNorm_le
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsError
open private taperedDilatedEnergy from QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularMesh

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 900000

private theorem nativeScalarProject_zero_tensor {s : Schedule} {j : ℕ}
    {v : Amp} (hv : Amplitude v) (hScalar : ScalarOnly v) (k : Space3) (i j' : Axis) :
    nativeRadialPhysicalProject s j v k (tt i j') = 0 := by
  let W := nativeRadialMeshWindows s j
  let : Fact (0 < W.period) := ⟨W.period_pos⟩
  have hCoeff (l : Fin W.count) (n : RadialMeshIndex) (a b : Axis) :
      radialMeshCoefficient W.period (W.left l) (fun p => W.window l p • v p (tt a b)) n = 0 := by
    rw [radialMeshCoefficient, ← integral_zero (α := Space3) (μ := volume) (G := ℂ)]
    apply integral_congr_ae
    filter_upwards [hScalar] with p hp
    simp [hp a b]
  have hOperator (a b : Axis) :
      radialMeshScalarOperator W (fun p => v p (tt a b)) k = 0 := by
    simp only [radialMeshScalarOperator, radialMeshLocalReconstruction, hCoeff, zero_smul,
      Finset.sum_const_zero, smul_zero]
  unfold nativeRadialPhysicalProject
  rw [nativeRadialMeshCoordinate_project_eq_screen _ hv]
  simp only [radialMeshFibreProjection, Fintype.sum_sum_type, Fintype.sum_unique]
  have hSum : (∑ a : Axis × Axis,
      radialMeshScalarOperator W (fun p => v p (.inl a)) k * screenCoordinate (.inl a) k (tt i j')) = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨a,b⟩ _
    rw [show radialMeshScalarOperator W (fun p => v p (.inl (a,b))) k = 0 from hOperator a b, zero_mul]
  rw [hSum]
  simp [tt, screenCoordinate]

private theorem stageTapered_smoothEnergy {s : Schedule} {j : ℕ}
    (S : Stage s j) {f : Amp} (hf : Amplitude f) :
    SmoothEnergy (toEnergy units (weightedAmp f fun k => S.taper ‖k‖)) := by
  intro m
  have hL : (1 : ℝ) ∈ Set.Icc (1 / 4 : ℝ) 4 := by norm_num
  have h := (regularEnergyPrepared_tapered_xNorm_le S hL m hf).1
  have he : taperedDilatedEnergy S 1 f = toEnergy units (weightedAmp f fun k => S.taper ‖k‖) := by
    funext k i
    simp [taperedDilatedEnergy, dilatedEnergy]
  exact he ▸ h

private theorem smooth_amplitude {f : Amp} (hf : SmoothEnergy f) : Amplitude f := by
  have he : xWeight 0 f = f := by
    funext k
    simp only [xWeight, weightedAmp, pow_zero, one_smul]
  simpa only [X, he] using hf 0

/-- The slope of the literal prepared action minus the stage free energy
is the configuration and current correction on the same prepared base.
The retained scalar tangent appears as physical velocity and gradient
tests in the Lebesgue integral. -/
theorem regularEnergyPrepared_low_retained_hasDerivAt_current
    {s : Schedule} {j : ℕ} (S : Stage s j)
    (hInstalled : ∀ w, Amplitude w → S.project w = nativeRadialPhysicalProject s j w)
    {lo hi : ℝ} (A : RegularEnergyAnnularCubic units lo hi)
    {z v : Amp} (hz : Amplitude z) (hv : Amplitude v) (hScalar : ScalarOnly v)
    {ρ : ℝ} (hρ : 4 * ρ < lo) (hLow : ∀ k : Space3, ρ < ‖k‖ → v k = 0)
    (x : Space3) (solve : Amp → Aux) (a : Aux)
    (Z : ℝ → AuxiliarySlot → ScalarCompletion 6) (hZ₀ : Z 0 = 0) (hZ : DifferentiableAt ℝ Z 0) :
    let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse A)
    let q := S.project (DS.translate x z)
    let u := S.project (DS.translate x v)
    let y := prepare q
    let w := toEnergy units (weightedAmp u fun k => S.taper ‖k‖)
    let p (τ : ℝ) := S.project (DS.translate x (z + τ • v))
    (∀ᶠ τ in 𝓝 (0 : ℝ), solve (y + τ • w) = strongRayAuxiliary a (τ, Z τ)) →
    Energy.Stationary units y 0 a →
    DifferentiableAt ℝ (fun t : StrongRayParameter =>
      Energy.action units (y + t.1 • w) 0 (strongRayAuxiliary a t)) 0 →
    HasDerivAt (fun τ : ℝ =>
      Energy.action units (prepare (p τ)) 0 (solve (prepare (p τ))) -
        regularEnergyNativeFree S (p τ))
      (∫ r, scalarConfigurationCorrection units y a r * velocity w sc r +
        ∑ i, scalarMomentumCurrentCorrection units y a i r * partialD (position w sc) i r) 0 := by
  intro prepare q u y w p hGraph hStat hAction
  have hqValid : Amplitude q := stage_project_amplitude S _
  have huValid : Amplitude u := stage_project_amplitude S _
  have hq : Amplitude (toEnergy units (weightedAmp q fun k => S.taper ‖k‖)) :=
    smooth_amplitude (stageTapered_smoothEnergy S hqValid)
  have hy : SmoothEnergy y := by
    change SmoothEnergy (toEnergy units (weightedAmp (regularEnergyAnnularInverse A q)
      fun k => S.taper ‖k‖))
    exact stageTapered_smoothEnergy S (amplitude_sub hqValid (regularEnergyAnnularShift_valid A q))
  have hw : SmoothEnergy w := stageTapered_smoothEnergy S huValid
  have hvTranslated : ScalarOnly (DS.translate x v) :=
    hScalar.mono fun k hk i l => by simp [DS.translate, hk i l]
  have hScalarW : ScalarOnly w := .of_forall fun k i l => by
    have he : u k (tt i l) = 0 := by
      dsimp only [u]
      rw [hInstalled _ (amplitude_translated hv x)]
      exact nativeScalarProject_zero_tensor (amplitude_translated hv x) hvTranslated k i l
    simp [w, toEnergy, weightedAmp, he]
  have hwAmp : Amplitude w := smooth_amplitude hw
  have hDerivative := regularEnergyPrepared_low_retained_sub_free_hasDerivAt
    S hInstalled A hz hv hρ hLow x solve a Z hZ₀ hZ hGraph hStat hAction hq hwAmp
  have hPhysical := scalar_frozen_action_sub_flat_pair hy hw hStat hScalarW
  rw [scalar_flat_pair_eq hy hw hScalarW] at hPhysical
  exact hPhysical ▸ hDerivative

end QG.Scalar.Geometry.NativeCoefficientPlacedCover
