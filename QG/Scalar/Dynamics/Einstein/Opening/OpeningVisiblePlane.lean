import QG.Scalar.Dynamics.Einstein.Opening.OpeningArcBand
import QG.Scalar.Dynamics.Einstein.Opening.OpeningGlobalVisible
import QG.Scalar.Dynamics.Einstein.Opening.OpeningPlaneTests

/-! Visible position tests along the shrinking finite-plane opening. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition QG.Scalar.Laboratory
open QG.Geometry (freeEnergy)
open Canonical.RadialDelay (Bump Windows)
open QG.Scalar.Integration.RegisteredConversionWindow (narrow)
open QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {c : Constants} {visible : ℕ} {K : Bool → ℕ → ℕ → Op completedHilbert}

/-- A single distance floor gives the bare and visible position estimates
at each meeting index along any shrinking finite-plane opening rotation. -/
theorem opening_visible_plane (W : Windows) (g : Bump) (s : Schedule)
    (hidden : ∀ i, Hidden c visible (K i) 1)
    (acts : ∀ i l, visible ≤ l → ∀ n, ActsOnHidden c (outerHiddenBand_measurable c l) n (K i n l)) :
    ∃ space₀ : ℕ → ℝ, ∀ space ≥ space₀,
      ∀ {m : ℕ} (z : Fin m → Label) {L b : ℕ → ℝ} {u : ℕ → Label} {f : ℕ → Amp},
        Tendsto L atTop atTop → ∀ hp : ∀ n, 0 < L n, Tendsto b atTop (𝓝 0) →
        (∀ n, u n ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u n) = 1 ∧ 0 < b n) →
        ∀ ρ > (0 : ℝ), (∀ n, openingRadius W ρ (L n) < b n) →
        (∀ᶠ n in atTop, 1 ≤ (W.stage (L n*(b n)^2/(16*c.mass)) : ℝ)^(23/32 : ℝ)*(b n)^2) →
        OpeningRotation (lateShear c) hp b u (fun n => toEnergy c (f n)) →
        ∀ {J : ℝ}, (∀ᶠ n in atTop, OpeningBand c W J (L n) (L n*(b n)^2) (f n)) →
        ∀ᶠ n in atTop,
          let d := L n*(b n)^2
          ∀ j, d/8 ≤ c.mass*r j ∧ c.mass*r j ≤ 8*d →
          ∀ i : Bool, ∀ v : completedHilbert.E,
            (completedSectors.jointEnergy c.hbar 1).P (Iic (L n^(1/8 : ℝ))) v = v →
            (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L n^(1/4 : ℝ)) →
            ‖v‖ ≤ L n^(1/4 : ℝ) →
            let k := ⌈L n^4⌉₊
            let u := completedSectors.scaling (L n) (completedSectors.displacement (L n • f n) v)
            let w := newtonColourInput c (L n) (f n) v
            let E : Spectrum completedHilbert := (base c).F.energy
            let N := E.bounded (fun e => narrow c s j e * narrow c s j e)
            let T := newtonColourVisible c visible (fun k => W.stage (r k)) (K i) d k
            let near := nearTest c g space j
            ‖near u - u‖ ≤ 3 * (L n^7)⁻¹ ∧
            ∀ x, x = w ∨ x = N w →
              ‖near x - x‖ ≤ (L n^7)⁻¹ ∧ ‖near (T x) - T x‖ ≤ (L n)⁻¹/4 := by
  obtain ⟨space₀, distance⟩ := opening_global_visible W g s hidden acts
  refine ⟨space₀, ?_⟩
  intro space hSpace m z L b u f hL hp hb hu ρ hρ hRadius hStage hRot J hBand
  have hVisible := hRot.plane_tests z hL hb hu _ (distance space hSpace)
  have hFloor := opening_large_floor c hL hp hb hρ hRadius hStage
  filter_upwards [hVisible, hFloor, hBand] with n hTest hFloor hBand
  obtain ⟨_, hSmall, hLo, hHi, hLoad⟩ := hFloor
  have hd : 0 ≤ L n*(b n)^2 := mul_nonneg (hp n).le (sq_nonneg _)
  exact hTest hSmall hLo hHi hLoad hBand.valid hBand.weighted hBand.lower
    (newton_ray_weight hBand.valid hBand.weighted hBand.size (m := 17) (by decide))
    (hBand.drift.trans (by linarith only [hd]))

end QG.Scalar.Dynamics.Einstein
