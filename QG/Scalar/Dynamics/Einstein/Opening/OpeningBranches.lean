import QG.Scalar.Dynamics.Einstein.Opening.OpeningLarge
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquareLaunch
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSmallStage
import QG.Scalar.Dynamics.Einstein.Opening.OpeningRestoration
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRaySpectralRows
import QG.Scalar.Laboratory.Newton.Shear.NewtonGlobalArcs

/-! `sp:II:dy:restore`. Split a moving opening at the stage of the smallest comparable
window. The choice of dyad is common to both branches and comes before passing to a
subsequence. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering Radiation
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredNearby
open Canonical.RadialDelay (Windows)
open QG.Geometry (freeEnergy)
open QG.Scalar.Laboratory (NewtonLocalRotation NewtonLocalGroup)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {win : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ win}
    (Y : NewtonRows Z visible Ec δ a)

local notation "Auto" => Unitary completedHilbert completedHilbert

/-- The installed comparison at small squared strength. -/
def OpeningSmall (V : Auto) : Prop :=
  ∀ {m : ℕ} (z : Fin m → Label) {L b : ℕ → ℝ} {u : ℕ → Label} {j : ℕ → ℕ},
    Tendsto L atTop atTop → (∀ n, 0 < L n) → Tendsto b atTop (𝓝 0) →
    (∀ n, u n ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u n) = 1 ∧ 0 < b n) →
    ∀ ρ > (0:ℝ), (∀ n, openingRadius win ρ (L n) < b n) →
    (∀ᶠ n in atTop, (b n)^2 ≤ 2 * (win.stage (L n^5):ℝ)^(-(5/8:ℝ))) →
    (∀ᶠ n in atTop, L n*(b n)^2/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*(L n*(b n)^2)) →
    ∀ᶠ n in atTop, ‖turnLaunch c V (L n) (b n • u n) -
      turnLaunch c (openingRaw Y (j n)) (L n) (b n • u n)‖ ≤ L n^(-7/8:ℝ)

/-- One distance floor works on the whole finite plane. It pays the
installed inverse on the small square band, the approximate row comparison
in the transition and exact row agreement above the exclusion threshold. -/
theorem opening_branches (c : Constants) {N : ℕ} (C : WickVertexCubeFamily N) :
    ∀ᶠ visible : ℕ in atTop, ∀ᶠ j₀ : ℕ in atTop,
    ∀ {A : CollisionData} (S : RadialRegistration.Selection c A)
      {η δ : ℝ} {Z : Choice c C 25 η j₀ S.design.windows}
      (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a),
      0 < δ → TrialOnsets S.design.windows →
      (∀ᶠ t : ℝ in atTop, rareReturn_scheduledClosing_stageThreshold
        (S.design.windows.stage t) ≤ t) →
      ∀ {F : Bool → NewtonLocalGroup c}, NewtonLocalRotation Z F →
      ∀ s : Schedule, (∀ k ≥ s.floor, s.χ k = fun t => normalizedScheduleGate (t / r k)) →
      ∃ space₀ : ℕ → ℝ, ∀ᶠ first : ℕ in atTop,
      ∀ {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
        (word : PhysicalWord S Y F s first d d' shell), space₀ ≤ d →
      let V : Auto := (Z.regular (word.U₀.inverse.trans word.Ug)).map
      QG.Scalar.Laboratory.NewtonProfileArcs c s visible (fun k => S.design.windows.stage (r k))
        Y.K (Y.A true) (nearTest c S.design.g d) ∧
      OpeningSmall Y V ∧ OpeningOuter c V S.design.windows := by
  filter_upwards [newton_hidden_series c, QG.Scalar.Laboratory.newton_ray_spectral_rows c, QG.Scalar.Laboratory.newton_global_arcs c C]
    with visible acts spectators global
  filter_upwards [global] with j₀ arcs
  intro A S η δ Z Y hδ onsets hPay F rotation s hSchedule
  have ha := S.fit.region.a_pos
  obtain ⟨space₁,h₁⟩ := arcs Y hδ ha S.design.g s
  obtain ⟨space₂,h₂⟩ := opening_large Y rotation S.design.g s hSchedule
    (fun i => acts Y.windows i (Y.common i)) (fun i => spectators Y.windows i (Y.common i))
    hPay hδ ha
  obtain ⟨space₃,h₃⟩ := opening_square_launch Y rotation hPay hδ ha onsets S.design.g
  refine ⟨space₁ ⊔ (space₂ ⊔ space₃),?_⟩
  filter_upwards [h₂] with first large
  intro d d' shell word hSpace V
  have hBoth : space₂ ⊔ space₃ ≤ d := le_sup_right.trans hSpace
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hB : 0 < c.mass*r visible/2 := half_pos (mul_pos hMass (pow_pos (by norm_num) _))
  let W := S.design.windows
  have all : ∀ {m : ℕ} (z : Fin m → Label) {L b : ℕ → ℝ} {u : ℕ → Label} {j : ℕ → ℕ},
      Tendsto L atTop atTop → (∀ n, 0 < L n) → Tendsto b atTop (𝓝 0) →
      (∀ n, u n ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u n) = 1 ∧ 0 < b n) →
      ∀ ρ > (0:ℝ), (∀ n, openingRadius W ρ (L n) < b n) →
      (∀ᶠ n in atTop, L n*(b n)^2/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*(L n*(b n)^2)) →
      ∀ᶠ n in atTop, ‖turnLaunch c V (L n) (b n • u n) -
        turnLaunch c (openingRaw Y (j n)) (L n) (b n • u n)‖ ≤ L n^(-7/8:ℝ) := by
    intro m z L b u j hL hp hb hu ρ hρ hr hj
    let good (n : ℕ) := ‖turnLaunch c V (L n) (b n • u n) -
      turnLaunch c (openingRaw Y (j n)) (L n) (b n • u n)‖ ≤ L n^(-7/8:ℝ)
    refine opening_stage_split c onsets hL hb hρ hr good ?_ ?_
    · intro φ hφ high regimes
      have ht := hφ.tendsto_atTop
      exact large d (le_sup_left.trans hBoth) word.localRows word.globalRows hB word.forms
        z (u := u ∘ φ) (j := j ∘ φ) (hL.comp ht)
        (fun n => hp (φ n)) (hb.comp ht) (fun n => hu (φ n)) ρ hρ (fun n => hr (φ n))
        high regimes (ht.eventually hj)
    · intro φ hφ small
      have ht := hφ.tendsto_atTop
      exact h₃ d (le_sup_right.trans hBoth) word.localRows word.globalRows hB word.forms
        z (u := u ∘ φ) (j := j ∘ φ) (hL.comp ht)
        (fun n => hp (φ n)) (hb.comp ht) (fun n => hu (φ n)) ρ hρ (fun n => hr (φ n))
        small (ht.eventually hj)
  refine ⟨h₁ d (le_sup_left.trans hSpace),?_,
    opening_outer_of_restoration Y rotation hPay hδ ha ?_⟩
  · intro m z L b u j hL hp hb hu ρ hρ hr _ hm
    exact all z hL hp hb hu ρ hρ hr hm
  intro m z L b u hL hp hb ρ hρ hu
  have hr (n : ℕ) := (hu n).2.2
  have unit (n : ℕ) := And.intro (hu n).1
    (And.intro (hu n).2.1 ((opening_radius_pos W hρ (L n)).trans (hr n)))
  obtain ⟨j,hj⟩ := broad_meeting_exists c (opening_meeting_scale W hL hb hρ hr).1
  exact ⟨j,hj.and (all z hL hp hb unit ρ hρ hr hj)⟩

end QG.Scalar.Dynamics.Einstein
