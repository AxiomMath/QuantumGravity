import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOnPrior
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingPaths
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingResidualError
import QG.Scalar.Measurements.Survey.Rim.PilotInstalledDetuning

/-! From the signed ordinary packet expansion to the actual trajectories on the prior. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Metric Set MeasureTheory ScalarModel ScalarModel.Null ScalarModel.Shares Boson Canonical
open Canonical.Stations Canonical.StationSources
open QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient Fields
open Barriers (modes)
open ScalarModel.Stations (frequency)
open Canonical.BH.RegularFlow QG.Scalar.Geometry
open scoped InnerProductSpace SchwartzMap Topology
open private ordinary_carriers from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOrdinary

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {B : SeedBox e hχ b τ center}

/-- Input in the ordinary inverse frame. Only the initial datum carries a
symmetry condition. The two unconstrained raw envelopes approximate the
forced path in energy. The same launch must pass the phase tests. -/
def PilotGrazingResiduals (F : Geometry.EinsteinFlow c) (J : SeedPilotAnnulus B) (ρ : ℝ) : Prop :=
  let seed := fun θ => energyData c (seedLabel c χ θ)
  ∃ floor : ℝ, ∀ κ : Fin 6 → ℝ, (∀ i, floor < κ i ∧ 1 ≤ κ i) →
    ∃ R ≥ (1:ℝ), ∃ Δ ∈ Ioc 0 τ, ∀ᶠ t₀ in 𝓝[>] (0:ℝ), t₀ < Δ/2 → t₀ ≤ J.T →
    ∃ A ≥ (1:ℝ), ∀ ε > (0:ℝ), ∀ ξ > (0:ℝ),
    ∃ (q : ℕ) (S : ℕ × ℕ → ℝ) (L : ℝ),
    ∀ᶠ N : ℕ in atTop, ∀ i : Fin 6, 2 ≤ i.val →
    ∀ θ ∈ closedBall center B.r, ∀ (y p : ℝ → Space3),
      ScalarModel.Stations.ray (B.D θ).g 0 t₀ y p →
      b - ‖y 0‖ = 1/N → ‖p 0‖ = 1 → 1 - (⟪y 0,p 0⟫_ℝ/‖y 0‖)^2 = 1/N →
      (∀ t ∈ Icc 0 t₀, ‖y t‖ ∈ Ioo J.lo J.hi ∧ 1/2 ≤ ‖p t‖ ∧ ‖p t‖ ≤ 2 ∧
        1/(2*N) ≤ (B.F θ).radius t - ‖y t‖ ∧
        (B.F θ).radius t - ‖y t‖ ≤ 2/N ∧ ⟪y t,p t⟫_ℝ < 0) →
      let K := κ i * frequency N i
      ∃ (f : Amp) (v force : ℝ → Amp),
        AmpCore c f ∧ PilotGrazingOddLaunch c f ∧
        normAmp f ≤ A*pilotDecay N (-(9/8)) ∧ normAmp (toAmp c f) ≤ R ∧
        Amplitude (toAmp c (toAmp c f)) ∧ normAmp (toAmp c (toAmp c f)) ≤ A*pilotDecay N (-(9/8)) ∧
        Amplitude (weightedAmp (toAmp c f) (fun k => 1+b*‖k‖)) ∧
        normAmp (weightedAmp (toAmp c f) (fun k => 1+b*‖k‖)) ≤ A*pilotDecay N (-(9/4)) ∧
        (∀ s, |s| < t₀ → SmoothEnergy (v s)) ∧ (∀ s, |s| < t₀ → SmoothEnergy (force s)) ∧
        (∀ m, ContinuousOn (coordinates m ∘ force) (Ioo (-t₀) t₀)) ∧
        (∀ s, |s| < t₀ → ∀ m, HasDerivAt (coordinates m ∘ v)
          (coordinates m (vectorField (F.gradient.linearization (F.flow (seed θ) s) (v s))) +
            coordinates m (force s)) s) ∧
        let tol := L*((N:ℝ)⁻¹)^(pilotGrazingRepairOrder q+2)
        normAmp (v 0 - f) ≤ tol ∧ (∀ s, |s| < t₀ → normAmp (force s) ≤ tol) ∧
        (∀ t ∈ Ioo 0 t₀, ∃ H : Bool → Axis → Axis → 𝓢(Space3, ℂ),
          (∀ s i j a, schwartzSeminormFamily ℝ Space3 ℂ a (H s i j) ≤ S a) ∧
          let m := fun s => pilotGrazingSpectrum N q K (y t) (p t) (H s)
          normAmp (v t - toEnergy c (m false + realMate (m true))) ≤ tol) ∧
        ∀ t ∈ Icc (pilotChosenGrazingStart t₀ i) (pilotChosenGrazingStop t₀ i),
          FlightGrazingTrial F B Δ A ρ ε ξ θ t (y t) (p t) K f

/-- Replacing the trial trajectory by the exact tangent recovers both odd
slots and gives zero inhomogeneity in the installed estimate. -/
theorem pilotGrazingPaths_of_residuals (F : EinsteinFlow c) (hτ : 0 < τ) :
    ∃ cap > (0:ℝ), ∀ {x : Realized c} {e : Canonical.Background x} {S : History → Tangent},
    QG.Scalar.Integration.PilotBounds F e S →
    ∀ {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param} (B : SeedBox e hχ b τ center),
    (∀ θ ∈ closedBall center B.r, xNorm 6 (energyData c (B.z θ)) < cap) →
    ∀ {C : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse modes (B.D θ) true C)
      {I : Band} (hI : I.B ≤ 7*b/8) {K : ℝ},
    StationAngularTransport S (B.prior hτ V I hI) K →
    ∀ (J : SeedPilotAnnulus B) {ρ : ℝ}, PilotGrazingResiduals F J ρ → PilotGrazingPaths F J ρ := by
  obtain ⟨cap,hCap,estimate⟩ := pilotGrazingResidualError F hτ
  refine ⟨cap,hCap,?_⟩
  intro x e S hF χ hχ b center B hSmall C V I hI K hT J ρ raw
  let P := B.prior hτ V I hI
  obtain ⟨α,hα,cross⟩ := J.grazingCrossBound
  obtain ⟨floor,raw⟩ := raw
  let seed := fun θ => energyData c (seedLabel c χ θ)
  refine ⟨floor,?_⟩
  intro κ hκ
  obtain ⟨R,hR,Δ,hΔ,short⟩ := raw κ hκ
  refine ⟨R,hR,Δ,hΔ,?_⟩
  filter_upwards [short,self_mem_nhdsWithin] with t₀ tests ht₀
  intro ht hJ
  have htP : t₀ ≤ P.time := ht.le.trans (div_le_div_of_nonneg_right hΔ.2 (by norm_num))
  have htτ : t₀ ≤ τ := htP.trans (half_le_self hτ.le)
  obtain ⟨A,hA,waves⟩ := tests ht hJ
  refine ⟨A,hA,?_⟩
  intro ε hε ξ hξ
  obtain ⟨q,M,L,large⟩ := waves ε hε ξ hξ
  obtain ⟨U,hU,envelope⟩ := pilotGrazingEnvelopeCompact M
  have hκ₁ (i) := (hκ i).2
  obtain ⟨W,hW,loc⟩ := hT.grazingLocalized hF κ hκ₁ q hU (le_max_left 1 J.hi) hα
  refine ⟨q+2,W,hW,?_⟩
  filter_upwards [large,loc,ordinary_carriers κ hκ₁,eventually_gt_atTop (0:ℕ),
    estimate q (pilotGrazingRepairOrder q+1) L hU] with N motion localize carriers hN bound
  intro i hi θ hθ y p ray depth norm angle strip κN
  obtain ⟨f,v,b',hf,odd,energy,amplitude,inverse,inverseBound,weighted,weightedBound,
    smooth,force,cont,equation,initial,residual,near,trial⟩ :=
    motion i hi θ hθ y p ray depth norm angle strip
  let β : P.box := ⟨θ,hθ⟩
  have hLabel : P.z β.val = seedLabel c χ θ := B.label θ (B.covers hθ)
  have hSize : xNorm 6 (seed θ) < cap := by
    change xNorm 6 (energyData c (seedLabel c χ θ)) < cap
    rw [← hLabel]
    exact hSmall θ hθ
  obtain ⟨_,T,hTime,window⟩ := stationPrior_interval hF β
  change F.TangentInterval _ (energyData c (P.z β.val)) T at window
  rw [hLabel] at window
  refine ⟨f,F.tangent (seed θ) f,0,pilotGrazingExactPath window hA (htP.trans hTime)
    hf energy amplitude inverse inverseBound weighted weightedBound,?_,trial⟩
  intro t ht'
  have htClosed := Ioo_subset_Icc_self ht'
  have hDate : t ∈ Icc 0 P.time := ⟨htClosed.1,htClosed.2.trans htP⟩
  have hAbs : |t| < t₀ := by rw [abs_of_pos ht'.1]; exact ht'.2
  obtain ⟨hy,hp,hp',_⟩ := strip t htClosed
  have hCross := cross hN ht₀ hJ θ hθ y p ray norm angle
    (fun s hs => (strip s hs).1) t htClosed
  obtain ⟨H,hH,hApprox⟩ := near t ht'
  have hMem (s a d) := envelope _ (hH s a d)
  have hError := bound (carriers i hi).1 (w := seedLabel c χ θ) hSize hf.1 htτ smooth force
    cont equation initial residual t hAbs (y t) (p t) hp hp' H hMem hApprox
  have recover := localize i hi (y t) (p t) (hy.2.le.trans (le_max_right ..)) hp hp' hCross
    β t hDate hf odd H hMem
  dsimp only at recover
  rw [hLabel] at recover
  exact recover hError

end QG.Scalar.Measurements.Stations
