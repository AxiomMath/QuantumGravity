import QG.Scalar.Integration.LocalTests.RegisteredColourUltrasoft
import QG.Scalar.Integration.Experiments.RegisteredNewtonRays
import QG.Scalar.Integration.Placement.RegisteredOccupiedSandwich
import QG.Scalar.Integration.Splitting.RegisteredSpeciesUltrasoft

/-! The same closed five-factor word fixes the entire bounded
ultrasoft column in both directions, uniformly in both distances. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel ScalarModel.BH Witness Boson Fields Scattering RegisteredSplitting
open Scattering.RadialRegistration (base)
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh
open private occupiedProjection_wave from QG.Scalar.Integration.Placement.RegisteredOccupiedRegion
open private fitted_energy_eq_body from QG.Scalar.BlackHoles.Binding.Vacancies.BindingFitted

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)

private theorem occupied_count (u : completedHilbert.E) (n : ℕ) :
    ∀ᵐ k ∂volume, completedSectors.wave n
        (occupiedProjection c S.design.windows S.fit.region.carrierStart u) k ≠ 0 →
      5 ≤ n ∧ (n : ℝ) ≤ (Body.energy c k)^3 := by
  filter_upwards [occupiedProjection_wave c S.design.windows S.fit.region.carrierStart n u]
    with k hk h
  by_cases hc : Canonical.CellRegion.carrier c S.design.windows S.fit.region.carrierStart k
  · rw [← fitted_energy_eq_body]
    exact ⟨hc.2.1, hc.2.2.1⟩
  · exact (h (hk.trans (ite_eq_right hc))).elim

/-- Both orientations at the physical lab energy and body-frequency cap. -/
def Ultrasoft (Q : FactorMap (elementaryBoundary c)) : Prop :=
  ∀ {t : ℝ}, 1 ≤ t → ∀ v, OccupiedSoftColumn (x := base c) c completedSectors t v →
    Q.map v = v ∧ Q.map.symm v = v

/-- No additional restriction on the positions is needed. The first
index pays for the strict square guard whenever its window meets t. -/
theorem eventually_ultrasoft :
    ∀ᶠ first : ℕ in atTop, ∀ {n j₀ visible : ℕ} {η δ : ℝ} {cube : WickVertexCubeFamily n}
      {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
      {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
      {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule} {d d' : ℕ → ℝ}
      {shell : ℕ → Op completedHilbert} (W : PhysicalWord S Y motion s first d d' shell),
    Ultrasoft (outerWord W.U₀ W.Ug W.Sa W.Ss W.R) := by
  filter_upwards [RegisteredSpeciesBlocks.eventually_ultrasoft c S.design.windows]
    with first convert
  intro n j₀ visible η δ cube Z Y motion s d d' shell W t ht v hv
  have hB := half_pos (mul_pos (mass_pos c) (radialDyad_pos visible))
  exact ScalarConversion.registeredOuter_fixes (x := base c) completedSectors rfl
    (occupiedProjection_project c _ _) (occupied_count S)
    W.U₀.map W.Ug.map W.Sa.map W.Ss.map W.R.map (outerWord W.U₀ W.Ug W.Sa W.Ss W.R).map
    W.anchor.sandwich W.slow.sandwich
    (fun _ hv => (W.localRows.ultrasoft hB hv).1)
    (fun _ hv => (W.globalRows.ultrasoft hB hv).1)
    (fun ht hv => (convert _ s S.fit.region.a_pos _ hB W.conversion ht hv).1) rfl ht v hv

end QG.Scalar.Integration.RegisteredNearby
