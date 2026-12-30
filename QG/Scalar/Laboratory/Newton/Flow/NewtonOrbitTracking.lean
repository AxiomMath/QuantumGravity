import QG.Scalar.Laboratory.Newton.Flow.NewtonOrbit

/-! Compare the finite and uncut physical evolutions on any shorter
signed interval using only the gradient error on the reference. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Geometry.Dirichlet
open Canonical.BH.RegularFlow
open QG.Scalar.Geometry (coordinates_norm_le_xNorm lower_X x_add xNorm_add_le xNorm_nonneg)
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakNorm weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

/-- The uncut orbit supplies the only points at which a consistency
estimate is required. The free part occurs on both sides. -/
def NewtonGradientAccuracy (c : Constants) (q : ℝ → Amp) (τ : ℝ) (f : E → ℝ) (η : ℝ) : Prop :=
  ∀ t, |t| ≤ τ →
    let z := newtonPoint (q t)
    weakNorm (newtonGradient (fun x => strongFree x + f x) z -
      ((trialEinsteinPhysicalGradient c).gradient z + z)) ≤ η

/-- One tolerance, independent of the finite list and stopping time,
controls both the initial displacement and the gradient defect. -/
theorem newton_orbit_tracking {c : Constants} {r τ D ε : ℝ} {q : ℝ → Amp}
    (h : NewtonOrbit c r τ q) (hr : 0 < r) (hD : 0 ≤ D) (hε : 0 < ε) :
    ∃ η > (0:ℝ), ∀ {f : E → ℝ}, NewtonInteraction f r D 1 →
      NewtonGradientAccuracy c q τ f η →
      ∀ {T ρ : ℝ} {y : ℝ → Amp} {z : Amp} {grad : Amp → Amp}, 0 ≤ T → T ≤ τ →
        solves ρ grad z y T → normAmp (y 0 - q 0) ≤ η →
        (∀ t, |t| ≤ T → xNorm 2 (y t) ≤ r ∧ X 2 (grad (y t)) ∧
          newtonPoint (grad (y t)) = newtonPoint (y t) + newtonGradient f (newtonPoint (y t))) →
        ∀ t, |t| ≤ T → normAmp (y t - q t) ≤ ε := by
  obtain ⟨V,hV,speed⟩ := h.equation
  obtain ⟨δ,hδ,close⟩ := newton_physical_stability_until (mul_nonneg hD hV) h.time hε
  obtain ⟨ν,hν,test⟩ := newton_velocity_test hD zero_le_one hδ
  refine ⟨min δ ν,lt_min hδ hν,?_⟩
  intro f hf accuracy T ρ y z grad hT hTτ sol init data
  let F := fun x => strongFree x + f x
  let p := fun t => newtonPoint (y t)
  let b := fun t => newtonPoint (q t)
  have hy (s : ℝ) (hs : |s| ≤ T) : X 2 (y s) := (sol.2 s (abs_le.mp hs)).1.1
  have hq (s : ℝ) (hs : |s| ≤ T) := h.smooth s (hs.trans hTτ)
  have h0 : |(0:ℝ)| ≤ T := (abs_zero).le.trans hT
  have initial : weakNorm (p 0 - b 0) ≤ δ :=
    (newton_point_distance (hy 0 h0) (hq 0 h0 2)).trans_le (init.trans (min_le_left _ _))
  suffices tracked : ∀ t, |t| ≤ T → weakNorm (p t - b t) ≤ ε by
    exact fun t ht => (newton_point_distance (hy t ht) (hq t ht 2)).symm.trans_le (tracked t ht)
  refine close hT hTτ F p b initial ?_
  intro t ht
  have htτ := ht.trans hTτ
  obtain ⟨hG,hb,g,hg,eq,hv,hd⟩ := speed t htτ
  obtain ⟨cap,hx,rep⟩ := data t ht
  have hp : ‖p t‖ ≤ r := (newton_point_norm_le (hy t ht)).trans cap
  have hb' : ‖b t‖ ≤ r :=
    (newton_point_norm_le (hq t ht 2)).trans ((h.small t htτ).trans (half_le_self hr.le))
  obtain ⟨w,hw,hvw,hF,hwg⟩ := test hf (hq t ht) hb' hg eq hG hv (by
    rw [eq]
    exact (accuracy t htτ).trans (min_le_right _ _))
  have hY : X 2 (vectorField (grad (y t))) := ((sol.2 t (abs_le.mp ht)).2.2 2).1
  refine ⟨grad (y t),w,hx,hw,hY,hvw,?_,hF,
    newton_point_derivative (solves_coordinates_hasDerivAt sol 2 t (abs_le.mp ht)),
    hd.differentiableAt,?_,hf.chord le_rfl hp hb' hb⟩
  · rw [rep]
    exact hf.gradient _
  · change weakNorm (newtonPoint (vectorField w) - deriv (fun s => newtonPoint (q s)) t) ≤ δ
    rwa [hd.deriv]

end QG.Scalar.Laboratory
