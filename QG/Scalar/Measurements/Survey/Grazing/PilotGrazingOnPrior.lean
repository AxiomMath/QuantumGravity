import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingCovariant
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingCutError
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchModes
import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthReturn

/-! Recovery of the real field slots from the ordinary two-sign approximation
of the registered tangent. The truncated envelopes may be arbitrary tensors. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set MeasureTheory ScalarModel ScalarModel.Null Boson Canonical Canonical.Stations
open Barriers (modes)
open QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel.Stations (frequency)
open QG.Scalar.Geometry (AmpCore EinsteinFlow)
open Geometry.DifferenceProof (mapValid)
open private ordinary_carriers from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOrdinary
open private x_zero_iff from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointVelocitySynthesis
open scoped ContDiff SchwartzMap

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

/-- The datum is in the image of the odd sector by a bounded equivariant
normalization in the physical amplitude norm. -/
def PilotGrazingOddLaunch (c : Constants) (f : Amp) : Prop :=
  ∃ (T : Amp → Amp) (g : Amp), StationRotationMap T ∧ Amplitude g ∧
    (∀ j : ModeIndex, j.type ≠ .odd → ∀ z : ℝ → ℂ, MemLp z 2 volume →
      pairAmp (BH.mode modes j z) g = 0) ∧ T g =ᵐ[volume] toAmp c f

/-- Both choices of input coordinates on the normalized compact launch.
The ordinary map may contain the ordered inverse frame. -/
theorem pilotGrazingOddLaunch (c : Constants) (χ : ContDiffBump (0 : Space3)) (a : Space3 → ℂ)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (hAnn : ∀ x ∈ tsupport a, χ.rOut < ‖x‖)
    (b : ℂ) (l : ℝ) (y p : Space3) (m : ℝ)
    (g : Axis × Axis → 𝓢(Space3, ℂ)) (z : Amp)
    (hg : ∀ i j x, g (i,j) x = ((m⁻¹:ℝ):ℂ) * pilotGrazingLaunchTensor χ a b l y p i j x)
    (hz : ∀ k, z k sc = 0 ∧ ∀ i j, z k (tt i j) = QG.Scalar.Laboratory.faceFlatComplexFourier (g (i,j)) k)
    (hAmp : Amplitude z) (hCore : AmpCore c z) {T : Amp → Amp} (hT : StationRotationMap T) :
    (∀ {f : Amp}, T z =ᵐ[volume] toAmp c f → PilotGrazingOddLaunch c f) ∧
    ∀ (a₀ a₁ : ℝ) {f : Amp}, T (toAmp c (a₀ • z + a₁ • realMate z)) =ᵐ[volume] toAmp c f →
      PilotGrazingOddLaunch c f := by
  constructor
  · intro f hf
    refine ⟨T,z,hT,hAmp,?_,hf⟩
    intro j hj v hv
    exact pilotGrazingModePair_zero j hv hAmp.1 fun _ hr =>
      pilotGrazingLaunchAngular χ a ha hc hAnn b l y p m g z hg hz j hj hr
  · intro a₀ a₁ f hf
    refine ⟨T,_,hT,?_,pilotGrazingLaunchModes c χ a ha hc hAnn b l y p m g z hg hz
      hCore.2 a₀ a₁,hf⟩
    have hCombo : toAmp c (a₀ • z + a₁ • realMate z) =
        (a₀:ℂ) • toAmp c z + (a₁:ℂ) • realMate (toAmp c z) := by
      funext k d
      simp only [toAmp, weightedAmp, Pi.add_apply, Pi.smul_apply, Complex.real_smul, realMate,
        norm_neg, map_mul, Complex.conj_ofReal, smul_eq_mul]
      ring
    rw [hCombo]
    exact amplitude_add (amplitude_smul _ hCore.2) (amplitude_smul _ (mate_valid hCore.2))

/-- A single compact set works at every date and every prior member.
The only approximation is in the original energy coordinates. -/
theorem StationAngularTransport.grazingLocalized {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {S : History → Tangent} {F : EinsteinFlow c}
    {χ : Test} {b C : ℝ} {P : Prior e χ b modes}
    (h : StationAngularTransport S P C) (hF : QG.Scalar.Integration.PilotBounds F e S)
    (κ : Fin 6 → ℝ) (hκ : ∀ i, 1 ≤ κ i) (q : ℕ)
    {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) {R α : ℝ} (hR : 1 ≤ R) (hα : 0 < α) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧
    ∀ᶠ N : ℕ in atTop, ∀ i : Fin 6, 2 ≤ i.val →
    let K := κ i * frequency N i
    ∀ y p : Space3, ‖y‖ ≤ R → 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
    α*(N:ℝ)⁻¹ ≤ ‖grazingCross y p‖^2 →
    ∀ θ : P.box, ∀ t ∈ Icc 0 P.time, ∀ {f : Amp}, AmpCore c f → PilotGrazingOddLaunch c f →
    let v := F.tangent (energyData c (P.z θ.val)) f t
    ∀ H : Bool → Axis → Axis → 𝓢(Space3, ℂ), (∀ s a b, H s a b ∈ U) →
    let m := fun s => pilotGrazingSpectrum N q K y p (H s)
    normAmp (v - toEnergy c (m false + realMate (m true))) ≤
      ((N:ℝ)⁻¹)^(pilotGrazingRepairOrder q+1) →
    PilotGrazingLocalized c (q+2) V N K y p v := by
  obtain ⟨W,hW,cut⟩ := pilotGrazingCutError c hU q (pilotGrazingRepairOrder q)
  obtain ⟨V,hV,recover⟩ := pilotGrazingCovariant c κ hκ q hW hR hα
  obtain ⟨_,_,transport⟩ := stationPrior_transport hF
  refine ⟨V,hV,?_⟩
  filter_upwards [cut,recover,ordinary_carriers κ hκ] with N hCut hRecover carriers
  intro i hi K y p hy hp hp' cross θ t ht f hf odd v H hH m near
  obtain ⟨T,g,hT,hg,hOdd,hEq⟩ := odd
  obtain ⟨_,time,hTime,hWindow⟩ := stationPrior_interval hF θ
  have hDate : |t| ≤ time := by rw [abs_of_nonneg ht.1]; exact ht.2.trans hTime
  have hv : Amplitude v := (x_zero_iff _).1 ((hWindow.equation f hf.1 t hDate).1 0)
  obtain ⟨G,hG,hScreen,hHigh,hu,hNear⟩ := hCut (carriers i hi).1 y p hp hp' H hH v hv near
  have hDirect := (h θ t ht).2.1
  exact hRecover i hi y p hy hp hp' cross G hG hScreen hHigh hu (hDirect.comp hT) hg hOdd v hv
    ((Geometry.boundedReal_congr hDirect.1 (mapValid hT.1 hg) hf.2 hEq).trans
      (((transport θ).1 t ht).2 f hf)) hNear

end QG.Scalar.Measurements.Stations
