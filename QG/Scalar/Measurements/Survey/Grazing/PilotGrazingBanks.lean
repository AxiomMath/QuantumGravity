import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingCartesian
import QG.Scalar.Measurements.Survey.Rim.PilotInstalledDetuning

/-! Both real slots on the actual orbit from the propagated inverse and its two signed rows. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Metric Set MeasureTheory ScalarModel ScalarModel.Null Boson Canonical Canonical.Stations
open QG.Scalar.Geometry
open QG.Scalar.Laboratory.PilotGrazingAmbient
open Barriers (modes)
open ScalarModel.Stations (frequency)
open private ordinary_carriers from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOrdinary
open private spectrumRepair_energy spectrumRepair_energy_add_mate spectrumRepair_mate_memLp
  spectrumRepair_norm_add from QG.Scalar.Measurements.Survey.Launches.PilotGrazingSpectrumRepair
open scoped InnerProductSpace SchwartzMap

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

/-- The bank family is fixed before both error constants and the resolution.
The physical propagation and ordinary inverse expansion each have their own
eighth-order error. Only the tensor rows are needed on the exact odd orbit. -/
theorem SeedPilotAnnulus.grazingBanks {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    {B : SeedBox e hχ b τ center} (J : SeedPilotAnnulus B)
    {S : History → Tangent} {Φ : EinsteinFlow c} (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
    {hτ : 0 < τ} {C C₀ : ℝ}
    {V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse modes (B.D θ) true C}
    {I : Band} {hI : I.B ≤ 7*b/8} (h : StationAngularTransport S (B.prior hτ V I hI) C₀)
    (κ : Fin 6 → ℝ) (hκ : ∀ i, 1 ≤ κ i) {E : Set 𝓢(Space3, ℂ)} (hE : IsCompact E) :
    ∃ U : Set 𝓢(Space3, ℂ), IsCompact U ∧ ∀ L M : ℝ, ∀ᶠ N : ℕ in atTop,
    ∀ i : Fin 6, 2 ≤ i.val →
    let K := κ i * frequency N i
    let l := Real.sqrt K
    ∀ θ ∈ closedBall center B.r, ∀ t₀ ∈ Ioc 0 (min J.T (τ/2)), ∀ y p : ℝ → Space3,
    ScalarModel.Stations.ray (B.D θ).g 0 t₀ y p → ‖p 0‖ = 1 →
    1 - (⟪y 0,p 0⟫_ℝ / ‖y 0‖)^2 = 1/N →
    (∀ t ∈ Icc 0 t₀, ‖y t‖ ∈ Ioo J.lo J.hi ∧ 1/2 ≤ ‖p t‖ ∧ ‖p t‖ ≤ 2) →
    ∀ {f : Amp}, AmpCore c f → PilotGrazingOddLaunch c f → ∀ t ∈ Icc 0 t₀,
    let v := Φ.tangent (energyData c (seedLabel c χ θ)) f t
    Amplitude v ∧ (∀ᵐ k ∂volume, toAmp c v k sc = 0) ∧
    ∀ {w : Amp}, Amplitude w → normAmp (v-w) ≤ L*(l⁻¹)^8 →
    ∀ H : Bool → Axis → Axis → 𝓢(Space3, ℂ), (∀ s a b, H s a b ∈ E) →
    let a := fun s => pilotGrazingSpectrum N 4 K (y t) (p t) (H s)
    let z := toEnergy c (a false + realMate (a true))
    let screen := fun k => radialMeshFibreProjection k (z k)
    normAmp (w-screen) ≤ normAmp (w-z) ∧
      (normAmp (w-screen) ≤ M*(l⁻¹)^8 → PilotGrazingLocalized c 6 U N K (y t) (p t) v) := by
  obtain ⟨α,hα,cross⟩ := J.grazingCrossBound
  obtain ⟨U,hU,banks⟩ := h.grazingScreened hΦ κ hκ (le_max_left 1 J.hi) hα hE
  obtain ⟨_,_,energy⟩ := spectrumRepair_energy c hE
  refine ⟨U,hU,fun L M => ?_⟩
  filter_upwards [banks (L+M),ordinary_carriers κ hκ,eventually_gt_atTop (0:ℕ)]
    with N install carriers hN
  intro i hi K l θ hθ t₀ ht₀ y p ray unit angle strip f hf odd t ht v
  let P := B.prior hτ V I hI
  let β : P.box := ⟨θ,hθ⟩
  have label : P.z β.val = seedLabel c χ θ := B.label θ (B.covers hθ)
  obtain ⟨hT,hDate⟩ := le_min_iff.mp ht₀.2
  have step := install i hi β t ⟨ht.1,ht.2.trans hDate⟩ hf odd
  dsimp only at step
  rw [label] at step
  obtain ⟨hv,zero,localize⟩ := step
  refine ⟨hv,zero,?_⟩
  intro w hw propagate H hH a z screen
  obtain ⟨hy,hp,hp'⟩ := strip t ht
  have hCross := cross hN ht₀.1 hT θ hθ y p ray unit angle (fun s hs => (strip s hs).1) t ht
  have hl : 1 ≤ l :=
    Real.one_le_sqrt.mpr ((one_le_pow₀ (Nat.one_le_cast.mpr hN)).trans (carriers i hi).1)
  have valid (s : Bool) (j : Component) : MemLp (fun k => toEnergy c (a s) k j) 2 volume := by
    simpa only [a,one_smul] using (energy N 4 hl (y t) (p t) hp' (H s) (hH s) 1).1 j
  have hz (j : Component) : MemLp (fun k => z k j) 2 volume := by
    dsimp only [z]
    rw [spectrumRepair_energy_add_mate]
    exact (valid false j).add (spectrumRepair_mate_memLp (valid true j))
  obtain ⟨hScreen,contract⟩ := pilotGrazingScreenError hw z hz
  refine ⟨contract,fun expansion => ?_⟩
  refine localize (y t) (p t) (hy.2.le.trans (le_max_right ..)) hp hp' hCross H hH ?_
  have estimate := spectrumRepair_norm_add (f := v-w) (g := w-screen)
    (fun j => (hv.1 j).sub (hw.1 j)) (fun j => (hw.1 j).sub (hScreen.1 j))
  rw [sub_add_sub_cancel] at estimate
  rw [add_mul]
  exact estimate.trans (add_le_add propagate expansion)

end QG.Scalar.Measurements.Stations
