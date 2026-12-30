import QG.Scalar.Dynamics.Radiation.Trials.BroadForward
import QG.Scalar.Dynamics.Radiation.ThinShells.BroadMenus
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadGapActive
import QG.Scalar.Dynamics.Einstein.Response.ResponseActive

/-! A single choice of the two colour comparisons through both signed histories. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson Fields Scattering Recognition QG.Spectral
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows Bump)
open QG.Scalar.Integration.RegisteredSplitting

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open QG.Scalar.Integration.RegisteredNearby (NewtonRows PhysicalWord nearTest)
open Einstein
local notation "Auto" => Unitary completedHilbert completedHilbert

variable {c : Constants} {B : CollisionData} {S : RadialRegistration.Selection c B}
    {N j₀ visible : ℕ} {η δ : ℝ} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {F : Bool → NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (Q : PhysicalWord S Y F s first d d' shell)
    {A : ℕ → Set RealFrameAmbient} {P : (ℕ → ℝ) → (ℕ → Amp) → Prop}

/-- The response uses just the leading motion at a far radial wait.
Its incident first variation can be an arbitrary Schwartz history. -/
def ResponseFarSteps {X : Realized c} (W : Windows) (δ a : ℝ)
    (e₀ : Canonical.Background (base c)) (f : Factors X) (T : Sectors X.H) (L b : ℕ → ℝ)
    (P : (ℕ → ℕ) → (ℕ → Amp) → Prop) : Prop :=
  ∀ {φ x u v}, StrictMono φ → P φ x →
    ResponseShareJet c W δ a (L ∘ φ) (b ∘ φ) x u v →
    (∀ᶠ n in atTop, let E := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage W (L (φ n)))^(-6:ℝ) < E ∧
        (L (φ n))^(99/100:ℝ) ≤ L (φ n)*E) →
    (∀ᶠ n in atTop, let y := toEnergy c (x n)
      L (φ n)^(95/100:ℝ) < L (φ n) * xNorm 0 y^2 - ‖L (φ n) • flux y‖) →
    ∀ t : ℝ, t ≠ 0 → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ResponseHighWait e₀ W δ a f T (L ∘ φ ∘ ψ) (b ∘ φ ∘ ψ) (P (φ ∘ ψ)) (x ∘ ψ) u t

variable {X : Realized c} {e₀ : Canonical.Background (base c)} {e : Canonical.Background X}
    {f : Factors X} {T : Sectors X.H} {L b : ℕ → ℝ}

theorem BroadReachedPrices.gap
    (hP : BroadReach C Z.window δ S.blocks.a A P) (h : BroadReachedPrices Q P)
    (hδ : 0 < δ) (hW : TrialOnsets S.design.windows) (hs : SmallSignal L b)
    (hFar : BroadFarSteps S.design.windows δ S.blocks.a e₀ e f T L b (fun φ => P (L ∘ φ))) :
    BroadGapSteps S Z Q e₀ e f T L b := by
  have sig {φ : ℕ → ℕ} (hφ : StrictMono φ) : SmallSignal (L ∘ φ) (b ∘ φ) :=
    ⟨hs.1.comp hφ.tendsto_atTop,hs.2.comp hφ.tendsto_atTop⟩
  refine ⟨fun φ => P (L ∘ φ),hP.zero hs.1,?_,?_,?_,hP.pass L b,?_,hFar⟩
  · exact fun _ hp hψ => hP.comp hp hψ.tendsto_atTop
  · intro φ p z hφ hp hEntry _
    exact ((hP.impulses (sig hφ) hp hEntry).2 z).2
  · intro φ p hφ hp hEntry
    exact hP.flight (sig hφ).1 hp hEntry
  · refine broad_active_of_forward Q hδ hW hs (hP.pass L b) ?_
    intro φ x u v hφ hp hx hLarge j hm
    exact ⟨id,strictMono_id,h (sig hφ) hp hx.entry hLarge hm⟩

theorem BroadReachedPrices.response
    (hP : BroadReach C Z.window δ S.blocks.a A P) (h : BroadReachedPrices Q P)
    (hs : SmallSignal L b)
    (hFar : ResponseFarSteps S.design.windows δ S.blocks.a e₀ f T L b (fun φ => P (L ∘ φ))) :
    ResponseActiveSteps S Z Q e₀ f T L b := by
  have sig {φ : ℕ → ℕ} (hφ : StrictMono φ) : SmallSignal (L ∘ φ) (b ∘ φ) :=
    ⟨hs.1.comp hφ.tendsto_atTop,hs.2.comp hφ.tendsto_atTop⟩
  refine ⟨fun φ => P (L ∘ φ),hP.zero hs.1,?_,?_,?_,?_,hP.pass L b,?_,hFar⟩
  · exact fun _ hp hψ => hP.comp hp hψ.tendsto_atTop
  · intro φ p hφ hp hEntry z
    exact ((hP.impulses (sig hφ) hp hEntry).2 z).1
  · exact fun hφ hp hEntry => (hP.impulses (sig hφ) hp hEntry).1
  · intro φ p hφ hp hEntry _
    exact hP.flight (sig hφ).1 hp hEntry
  · intro φ x hφ hp hx hLarge j hm
    exact ⟨id,strictMono_id,h (sig hφ) hp hx hLarge hm⟩

/-- Before any lists, word or occupation cutoff, choose one position
floor covering every reached label. The extra map G can include the
exits of the high radial comparison. -/
theorem broad_reached_prices (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ in atTop, ∀ {B : CollisionData} (S : RadialRegistration.Selection c B)
      {η δ : ℝ} {Z : Choice c C 25 η j₀ S.design.windows}
      {visible : ℕ} (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a),
      0 < δ → TrialOnsets S.design.windows →
      ∀ {F : Bool → NewtonLocalGroup c}, NewtonLocalRotation Z F →
      (∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l) →
      ∀ (G : ℕ → Set RealFrameAmbient → Set RealFrameAmbient),
      (∀ n H, TotallyBounded H → TotallyBounded (G n H)) →
      ∃ (A : ℕ → Set RealFrameAmbient) (P : (ℕ → ℝ) → (ℕ → Amp) → Prop),
        BroadReach C Z.window δ S.blocks.a A P ∧
        (∀ {L x y}, P L x → BroadLabImage G L x y → P L y) ∧
        ∀ s : Schedule, ∃ floor : ℕ → ℝ, ∀ {space species : ℕ → ℝ} {first : ℕ}
          {shell : ℕ → Op completedHilbert} (Q : PhysicalWord S Y F s first space species shell),
          floor ≤ space → BroadReachedPrices Q P := by
  filter_upwards [broad_positioned c C] with j₀ position
  intro B S η δ Z visible Y hδ hW F rot pay G hG
  obtain ⟨A,P,hA,reach,image⟩ := broad_reach C Z.window hδ S.fit.region.a_pos G hG
  refine ⟨A,P,reach,image,?_⟩
  intro s
  obtain ⟨floor,install⟩ := position S Y hδ hW rot s P (reach.detection hA)
  refine ⟨floor,?_⟩
  intro space species first shell Q hSpace
  obtain ⟨V,U,hV,hU,h⟩ := install Q hSpace
  exact broad_forward_prices Q reach.arcs hV hU h rot pay hδ hW

end QG.Scalar.Dynamics.Radiation
