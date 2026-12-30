import QG.Scalar.Dynamics.Einstein.Transport.OrbitForwardPrices
import QG.Scalar.Dynamics.Radiation.Trials.BroadReached

/-! One position floor and one reached family through the signed turns of Theorem 3
trajectories, Theorem 3 response and Theorem 4 radiation. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open ScalarModel.BH Witness Scattering Recognition QG.Spectral
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows Bump)
open QG.Scalar.Integration.RegisteredSplitting
open QG.Scalar.Integration.RegisteredNearby (NewtonRows PhysicalWord nearTest)
open MeasureTheory
set_option maxRecDepth 4096

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {N : ℕ}

theorem orbit_reached_prices (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ in atTop, ∀ {B : CollisionData} (S : RadialRegistration.Selection c B)
      {η δ : ℝ} {Z : Choice c C 25 η j₀ S.design.windows}
      {visible : ℕ} (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a),
      0 < δ → TrialOnsets S.design.windows →
      ∀ {F : Bool → NewtonLocalGroup c}, NewtonLocalRotation Z F →
      (∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l) →
      ∀ (G : ℕ → Set RealFrameAmbient → Set RealFrameAmbient),
      (∀ n H, TotallyBounded H → TotallyBounded (G n H)) →
      ∃ (A : ℕ → Set RealFrameAmbient) (P : (ℕ → ℝ) → (ℕ → Amp) → Prop),
        OrbitMenu C Z.window δ S.blocks.a A P ∧
        (∀ {L x y}, P L x → BroadLabImage G L x y → P L y) ∧
        ∀ s : Schedule, ∃ floor : ℕ → ℝ, ∀ {space species : ℕ → ℝ} {first : ℕ}
          {shell : ℕ → Op completedHilbert} (Q : PhysicalWord S Y F s first space species shell),
          floor ≤ space → BroadReachedPrices Q P ∧ OrbitTurnPrices Q P := by
  filter_upwards [broad_positioned c C,orbit_preparation c C] with j₀ position prepare
  intro B S η δ Z visible Y hδ hW F rot pay G hG
  obtain ⟨A,P,hA,menu,image⟩ := orbit_menu C Z.window hδ S.fit.region.a_pos G hG
  refine ⟨A,P,menu,image,?_⟩
  intro s
  obtain ⟨floor,install⟩ := position S Y hδ hW rot s P (menu.broad.detection hA)
  obtain ⟨floor',ready⟩ := prepare Z Y hδ S.fit.region.a_pos hW rot S.design.g s A hA
  refine ⟨floor ⊔ floor',?_⟩
  intro space species first shell Q hSpace
  obtain ⟨V,U,hV,hU,h⟩ := install Q (le_sup_left.trans hSpace)
  exact ⟨broad_forward_prices Q menu.broad.arcs hV hU h rot pay hδ hW,
    orbit_forward_prices Q menu hV hU h (ready space (le_sup_right.trans hSpace)) rot pay hδ hW⟩

end QG.Scalar.Dynamics.Einstein
