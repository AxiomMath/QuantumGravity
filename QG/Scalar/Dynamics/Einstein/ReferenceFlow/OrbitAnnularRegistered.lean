import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitHessianFixed
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitHessianUniform
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitShearPath
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitShearRegistered
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitScreenTest
import QG.Scalar.Dynamics.Einstein.Transport.OrbitKickAnnular

/-! `sp:II:dy:fit-theorem`. The same physical rows as for the tracked centre transport
every fixed annular variation, with the actual quadratic changes at entrance and exit. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical.BH.RegularFlow
open Canonical.CellRegion (scale)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry (solveEinsteinFlow TangentBound AmpCore)
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

private abbrev E := ↥freeSpace

/-- The chart caps precede the incident data, the bank, the limiting
date and every annular direction. All Hessians are taken on the same
finite Hamiltonian used to track the centre. -/
theorem orbit_annular_registered (c : Constants) :
    ∃ a₀ > (0:ℝ), ∀ {A : CollisionData} (S : RadialRegistration.Selection c A)
      {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors b ℓ C₀),
      S.blocks.a ≤ a₀ → ∀ {r : ℝ}, 0 < r → r ≤ newtonPhaseRadius c S.blocks.a →
    ∃ δ > (0:ℝ), ∃ τ > (0:ℝ), ∀ {r₀ cap horizon : ℝ}
      (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon), cap ≤ δ → horizon ≤ τ →
    ∀ {u : Amp} {T t : ℝ}, AmpCore c u → 0 < xNorm 6 u → xNorm 6 u ≤ D.e.small →
      |t| < T → T*xNorm 6 u ≤ 2*D.e.time →
    let q := fun s => newtonStrongCentre c (D.e.flow u s)
    OrbitReference c S.blocks.a r T u q →
    ∀ (H : Shear c) {L d s : ℕ → ℝ} {B : ℕ → Finset ℕ},
      Tendsto L atTop atTop → ∀ (hl : ∀ n, 0 < L n), Tendsto s atTop (𝓝 t) →
      Tendsto d atTop (𝓝 (normAmp (newtonStrongCentre c u)^2)) →
      (∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a) (L n*d n) (B n)) →
    ∀ {C K : ℝ}, 0 ≤ C → 0 ≤ K → ∀ {f : ℕ → ℕ → E → ℝ},
      (∀ᶠ n in atTop, ∀ (hl : 0 < L n) i, i ∈ B n → ∀ hi : S.blocks.trialPower ≤ i,
        1 ≤ L n / scale i → OrbitRowReading S.design trial.stages hl hi (f n i) ∧
          OrbitRowRegular r C (f n i)) →
    let V := fun n p => ∑ i ∈ B n, f n i p
    (∀ᶠ n in atTop, OrbitTrackingJets r K (V n)) →
    (∀ᶠ n in atTop, ∀ b x, V n (newtonTranslate b x) = V n x) →
    ∀ {y : ℕ → ℝ → Amp},
      (∀ᶠ n in atTop, ∀ s, |s| ≤ T → SmoothEnergy (y n s) ∧ xNorm 6 (y n s) ≤ r/2) →
      (∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s, |s| ≤ T → normAmp (y n s - q s) ≤ ε) →
      (∃ M ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ s, |s| ≤ T → ∀ v w,
        NewtonJets 2 (newtonPoint (y n s)) (fun p => fderiv ℝ (fderiv ℝ (V n)) p v w)
          (M*weakNorm v*weakNorm w)) →
    ∀ {P : ℕ → ℝ → Amp → Amp} {W : ℕ → Tangent},
      (∀ᶠ n in atTop, ∀ s, |s| ≤ T → ∀ x, SmoothEnergy x →
        SmoothEnergy (P n s x) ∧ newtonPoint (P n s x) = newtonPoint x +
          fderiv ℝ (newtonGradient (V n)) (newtonPoint (y n s)) (newtonPoint x)) →
      (∀ᶠ n in atTop, OrbitScreenTest c (s n) (P n) (W n)) →
      (∃ K : ℝ, ∀ᶠ n in atTop, TangentBound K (W n)) →
      OrbitAnnular H hl W u (D.e.flow u t) t := by
  obtain ⟨a₀,ha₀,read⟩ := orbit_hessian_reading c
  obtain ⟨ρ,hρ,fixed⟩ := orbit_hessian_fixed c
  refine ⟨a₀,ha₀,?_⟩
  intro A S b ℓ C₀ trial ha r hr hR
  obtain ⟨η,hη,hRead⟩ := read S trial ha hr hR
  obtain ⟨δ,hδ,τ,hτ,base⟩ := orbit_shear_registered c (lt_min hρ hη)
  refine ⟨δ,hδ,τ,hτ,?_⟩
  intro r₀ cap horizon D hCap hTime u T t hu hp huD ht hWait
  rw [D.flow]
  intro q ref H L d s B hL hl hs hd hLive C K hC hK f hRows V hV hInv y hSize hTrack
    hSecond P W hRep hTest hW
  let F := solveEinsteinFlow c
  let Y := F.flow u
  have hT := (abs_nonneg t).trans_lt ht
  have hZero : |(0:ℝ)| ≤ T := abs_zero.le.trans hT.le
  obtain ⟨R,hR',hSol,hY,tangent⟩ := base D hCap hTime hu hp huD hT hWait
  refine orbit_kick_annular H hL hl hW hs hu (hY 0 hZero).1 (hY t ht.le).1 hSol.1 ?_
  intro g hg
  let v := F.tangent u (toEnergy c g)
  let Z := newtonStrongCentre c
  let z a := Z (Y a + v a) - Z (Y a) - Z (v a) + v a
  obtain ⟨hv,hInit,hCore⟩ := tangent g hg
  have hv₀ := hCore 0 hZero
  refine ⟨hv₀,hCore _ ht.le,hInit,?_⟩
  obtain ⟨hz,hOrder,w,hc,hw⟩ := orbit_shear_path F.gradient hR' F.subset hSol hv
  have hz₀ : Amplitude (toAmp c (z 0)) :=
    (orbit_kick_polar H hL hl (hY _ hZero).1 hv₀).1
  have hContinuous : ContinuousOn (coordinates 2 ∘ z) (Icc (-T) T) :=
    fun a h => (hw a h).2.2.2.continuousAt.continuousWithinAt
  have hD (a) (h : a ∈ Icc (-T) T) := (hw a h).1
  refine orbit_screen_test c ht hs hz hD hc (fun a h => (hw a h).2.2) hz₀ hTest ?_
  apply orbit_hessian_uniform ref hr hK hV hInv hSize hTrack hSecond hz hOrder hContinuous hD hc
  · intro a h
    have hDate := abs_le.mpr h
    exact fixed hr hK ref.positive hV
      (fun {_} hw => hRead ref hL hl hd hLive hC (f := f) hRows hw)
      (hY a hDate).1.1 (hCore a hDate).1
      (hY a hDate).2 (hw a h).2.1 (ref.collar a hDate)
  · filter_upwards [hRep] with n hn a h
    exact hn a (abs_le.mpr h) _ (hz a h)

end QG.Scalar.Dynamics.Einstein
