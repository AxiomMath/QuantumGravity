import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitConsistency
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitTracking
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitReferenceEntry

/-! `sp:II:dy:fit-theorem`. One fixed live list for the whole physical trajectory. The
single-row comparison is made on the exact path. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open Canonical.CellRegion (scale)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open private normAmp_ae from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- The order-six data of the solved finite Hamiltonian on a closed
signed interval. The free summand is explicit in the gradient. -/
structure OrbitSignedEquation (r D T : ℝ) (f : E → ℝ) (x : Amp)
    (y : ℝ → Amp) (grad : Amp → Amp) : Prop where
  jets : OrbitTrackingJets r D f
  sol : solves 2 grad x y T
  size : ∀ t, |t| ≤ T → xNorm 6 (y t) ≤ r/2
  gradient : ∀ t, |t| ≤ T → SmoothEnergy (grad (y t)) ∧
    newtonPoint (grad (y t)) = newtonPoint (y t) + newtonGradient f (newtonPoint (y t))

/-- On a smooth positive restart, the entrance error and all gradient
errors vanish uniformly in signed time, with the very same physical
rows as in the equation. -/
theorem orbit_tracking_path (c : Constants) :
    ∃ a₀ > (0:ℝ), ∀ {A : CollisionData} (S : RadialRegistration.Selection c A)
      {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors b ℓ C₀),
      S.blocks.a ≤ a₀ →
    ∀ {r T : ℝ} {u : Amp} {q : ℝ → Amp}, 0 < r → r ≤ 1 → r ≤ newtonPhaseRadius c S.blocks.a →
      OrbitReference c S.blocks.a r T u q → SmoothEnergy u →
    ∀ (H : Shear c) {L : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ},
      Tendsto L atTop atTop → (∀ n, 0 < L n) → BroadEntry c L (fun _ => 1) x →
      Tendsto (fun n => xNorm 2 (toEnergy c (responseUndo H (L n) (x n)) - u)) atTop (𝓝 0) →
      (∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
        (L n*xNorm 0 (toEnergy c (x n))^2) (B n)) →
    ∀ {C D : ℝ}, 0 ≤ C → 0 ≤ D → D*r ≤ 1/2 →
    ∀ {f : ℕ → ℕ → E → ℝ} {y : ℕ → ℝ → Amp} {grad : ℕ → Amp → Amp},
      (∀ᶠ n in atTop, ∀ (hl : 0 < L n) i, i ∈ B n → ∀ hi : S.blocks.trialPower ≤ i,
        1 ≤ L n / scale i → OrbitRowReading S.design trial.stages hl hi (f n i) ∧
          OrbitRowRegular r C (f n i)) →
      (∀ᶠ n in atTop, OrbitSignedEquation r D T (fun z => ∑ i ∈ B n, f n i z)
        (toEnergy c (x n)) (y n) (grad n)) →
      ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s, |s| ≤ T → normAmp (y n s - q s) ≤ ε := by
  obtain ⟨a₀,ha₀,estimate⟩ := orbit_consistency c
  refine ⟨a₀,ha₀,?_⟩
  intro A S b ℓ C₀ trial ha r T u q hr hUnit hRadius ref hu H L x B hL hl hx hLimit hLive
    C D hC hD hSmall f y grad hRows hPath ε hε
  obtain ⟨_,hEntry,hMass⟩ := orbit_reference_entry H hL hl hx hu hLimit
  obtain ⟨η,hη,track⟩ := orbit_tracking ref hr hUnit hD hSmall hε
  have hEstimate := estimate S trial ha hr hRadius ref hL hl hMass hLive hC hη
  filter_upwards [hPath,hRows,hEstimate,(hEntry 0).eventually_le_const hη]
    with n arc rows hAcc h₀
  apply track arc.jets (hAcc (hl n) (f n) (rows (hl n))) arc.sol
  · rw [xNorm_zero_eq_normAmp] at h₀
    exact (normAmp_ae (arc.sol.1.sub ref.initial)).trans_le h₀
  intro t ht
  exact ⟨arc.size t ht,(arc.gradient t ht).1 2,(arc.gradient t ht).2⟩

end QG.Scalar.Dynamics.Einstein
