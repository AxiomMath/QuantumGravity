import QG.Scalar.Integration.ClockLines.RegisteredLineCutEvents
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineDistanceCut
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineDistanceMean
import QG.Scalar.Integration.ClockLines.RegisteredLineLocalizer
import QG.Scalar.Integration.Propagation.RegisteredSpatialFilter

/-! The distance, including its off-diagonal pair contribution,
has invariant resolution. This fixes the localizer at the original
read without any assumption on its choice of distance spectra. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Fields
open Scattering (RadialMotion)
open private distanceCut distanceCut_product distanceCut_star distanceCut_mono
  distanceCut_strong from QG.Scalar.Fields.Occupation.DistanceAssembly
open private RegisteredQuiet.distanceCut_fixed from QG.Scalar.Integration.Propagation.RegisteredSpatialFilter

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ}
    (g : Guard.Cut x s J) (S : Sectors x.H)

theorem lineDistance_events (hF : x.F = S.fock c.hbar)
    (ha : g.a = (roundedObservable c).spectral S) (M : RadialMotion)
    (j : ℕ) (L : Spectrum x.H) (hL : Guard.distance g j L)
    (E : Set ℝ) (hE : MeasurableSet E) : Function.Commute (L.P E) (M.act x) := by
  have hN (N : ℕ) : x.F.number.P (Iic (N : ℝ)) = particleCut S N := by rw [hF]; rfl
  have hA (N : ℕ) : g.a.P (Iic (N : ℝ)) = roundedCut S c N := by rw [ha]; rfl
  have parts (N : ℕ) (v : x.H.E) (hv : distanceCut S c N v = v) :
      particleCut S N v = v ∧ roundedCut S c N v = v := by
    simpa only [hv] using RegisteredQuiet.distanceCut_fixed S c N v
  refine lineCut_events L hL.1 M (distanceCut S c)
    (fun N => ⟨distanceCut_mono S c N N le_rfl, distanceCut_star S c N⟩)
    (distanceCut_strong S c) ?_ ?_ ?_ E hE
  · intro N v hv
    obtain ⟨hn, ha'⟩ := parts N v hv
    obtain ⟨y, hy, hyN, hyA⟩ := lineDistanceCut_graph g S hF ha j L hL N v hn ha'
    refine ⟨y, hy, ?_⟩
    rw [distanceCut_product, mul_apply_eq_comp, hyA, hyN]
  · intro N
    rw [distanceCut_product, ← hN N, ← hA N]
    exact (M.number_commute measurableSet_Iic).comp_left (lineGuard_rounded_motion g M measurableSet_Iic)
  intro N v hv
  apply lineDistance_mean g M j L hL N v
  · rw [hN N]
    exact (parts N v hv).1
  rw [hA N]
  exact (parts N v hv).2

/-- The physical localizer commutes with sign, mate, spatial
translation and proper rotation, simultaneously. -/
theorem lineSpatial_motion (hF : x.F = S.fock c.hbar)
    (ha : g.a = (roundedObservable c).spectral S)
    (G : Op x.H) (hG : Guard.localizer g G) (M : RadialMotion) :
    Function.Commute G (M.act x) :=
  lineLocalizer_motion g G hG M (fun _ hE => lineGuard_rounded_motion g M hE)
    (fun j _ => lineDistance_events g S hF ha M j)

end QG.Scalar.Integration.RegisteredClockBlocks
