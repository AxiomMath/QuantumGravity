import QG.Scalar.Laboratory.Newton.Flow.NewtonOrbitTracking
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitConsistencyUniform
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitReferenceLive
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitReferenceSum

/-! `sp:II:dy:fit-theorem`. The signed finite Hamiltonian on the actual moving list has the
Einstein gradient in the physical weak norm. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open Canonical.CellRegion (scale)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakHilbert weakNorm weakNorm_physical
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- Uniform on the reference dates for the live list selected at the
entrance. The list can depend on the incident energy at each scale. -/
theorem orbit_consistency (c : Constants) :
    ∃ a₀ > (0:ℝ), ∀ {A : CollisionData} (S : RadialRegistration.Selection c A)
      {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors b ℓ C₀),
      S.blocks.a ≤ a₀ →
    ∀ {r T : ℝ} {u : Amp} {q : ℝ → Amp}, 0 < r → r ≤ newtonPhaseRadius c S.blocks.a →
      OrbitReference c S.blocks.a r T u q →
    ∀ {L d : ℕ → ℝ} {B : ℕ → Finset ℕ}, Tendsto L atTop atTop → (∀ n, 0 < L n) →
      Tendsto d atTop (𝓝 (normAmp (newtonStrongCentre c u)^2)) →
      (∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a) (L n*d n) (B n)) →
    ∀ {D : ℝ}, 0 ≤ D → ∀ {ε : ℝ}, 0 < ε →
    ∀ᶠ n in atTop, ∀ (hl : 0 < L n) (f : ℕ → E → ℝ),
      (∀ i ∈ B n, ∀ hi : S.blocks.trialPower ≤ i, 1 ≤ L n / scale i →
        OrbitRowReading S.design trial.stages hl hi (f i) ∧ OrbitRowRegular r D (f i)) →
      NewtonGradientAccuracy c q T (fun z => ∑ i ∈ B n, f i z) ε := by
  obtain ⟨a₀,ha₀,rows⟩ := orbit_consistency_uniform c
  refine ⟨a₀,ha₀,?_⟩
  intro A S b ℓ C₀ trial ha r T u q hr hSize ref L d B hL hl hd hLive D hD ε hε
  obtain ⟨R,_,live⟩ := orbit_reference_live ref S.blocks.a_pos hSize hL hl hd
  have hCost : 0 < ε/5 := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (rows S trial ha hr hSize ref hD R hCost)
  filter_upwards [hLive, live (max S.blocks.trialPower N)] with n hB hn
  intro hL' f hf t ht
  obtain ⟨he,hE,hBand,hScale⟩ := hn.2 _ hB t ht
  let z := newtonPoint (q t)
  let g := (trialEinsteinPhysicalGradient c).gradient z
  let e := normAmp (q t)^2
  have hAt (i : ℕ) (hi : i ∈ B n) := hf i hi
    ((le_max_left _ _).trans (hScale i hi).1) (hScale i hi).2.1
  change weakNorm (_ - (g + z)) ≤ ε
  rw [add_comm g z]
  have hErr := orbit_reference_gradient_error S trial hB hn.1 he hE hBand
    ((einsteinStationary c).E u - e) z g f hCost.le
    (fun i hi => (hAt i hi).2.pair z)
  refine (hErr ?_).trans_eq (by ring)
  intro i hi
  have h := hN i ((le_max_right _ _).trans (hScale i hi).1)
    ((le_max_left _ _).trans (hScale i hi).1) hL' (hScale i hi).2
    (f i) (hAt i hi).1 (hAt i hi).2 t (abs_le.mp ht)
  dsimp only at h
  rw [orbit_reference_free (ref.orbit.smooth _ ht 2)] at h
  exact h

end QG.Scalar.Dynamics.Einstein
