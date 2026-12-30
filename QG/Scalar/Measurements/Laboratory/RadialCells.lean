import QG.Scalar.BlackHoles.Binding.Vacancies.BindingUpperInstallation
import QG.Scalar.Integration.Splitting.RegisteredOuterGraphs
import QG.Scalar.Scattering.Radial.RadialSelection

/-! The selected regular and radial factors preserve each upper kinetic cell
on sufficiently high vacancy strips. -/

noncomputable section

open Filter

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Witness Boson Fields Scattering Canonical
open Canonical.BindingRanges (Vacancy stripWindow)
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting
open QG.Scalar.Binding (normalizedOrdinaryKinetic)
open private upper upper_cell from QG.Scalar.BlackHoles.Binding.Vacancies.BindingUpperInstallation

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- The regular factor fixes high scalar vacancies, and the actual radial
comparison carries each such vacancy within its ordinary kinetic cell. -/
theorem selected_cells {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A)
    {U : UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (b : PhysicalRadialBounds S.low U) {a j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily a}
    (Z : QG.Scalar.Integration.RegisteredSplitting.Choice c cube 25 ε j₀ S.design.windows)
    (Q : FactorMap (elementaryBoundary c))
    {B₀ K : ℝ} (hBand : QG.Scalar.Integration.RegisteredSplitting.OuterBands c B₀ K Q.map) :
    let R := (Z.regular Q).map.trans (RadialRegistration.factor S.core b).map
    let E := normalizedOrdinaryKinetic (base c)
    ∀ᶠ i : ℕ in atTop, ∀ (V : Vacancy (base c) (stripWindow i)) (v : completedHilbert.E),
      V.reads v → ∀ l : ℕ, E.P (S.mesh.cell l) v = v → E.P (S.mesh.cell l) (R v) = R v := by
  let X := S.core.fullSignedRealization
  let Y := RadialRegistration.factor S.core b
  let f : Factors X := ⟨Y.map, Y.map, Y.map, Y.map, Y.map, Y.map, Y.map, Y.map, by
    intro W hW
    have hList : W ∈ List.replicate 8 (Y.map : Unitary X.H X.H) := hW
    obtain rfl := List.eq_of_mem_replicate hList
    exact Y.symmetry⟩
  let D := RadialProduct.assemble S.low U b.mass b.above b.outside b.shift (f := f) rfl
  let E := normalizedOrdinaryKinetic (base c)
  dsimp only
  filter_upwards [fixes_vacancy Z.rotation, eventually_ge_atTop (10 : ℕ), QG.Scalar.Binding.BindingUpper.radial D]
    with i hInner hi hRad V v hv l hCell
  let V' : Vacancy X (stripWindow i) := ⟨V.five, V.six⟩
  have hv' : V'.reads v := hv
  have hY : Y.map v = upper D v := hRad V' v hv'
  have hQ := (hBand.high v (HighLegs.of_vacancy hi V hv)).1
  change E.P (S.mesh.cell l) (Y.map (Q.map (Z.inner.map v))) =
    Y.map (Q.map (Z.inner.map v))
  erw [hInner V v hv, hQ, hY]
  have h := upper_cell D l v
  change E.P (S.mesh.cell l) (upper D (E.P (S.mesh.cell l) v)) =
    upper D (E.P (S.mesh.cell l) v) at h
  erw [hCell] at h
  exact h

end QG.Scalar.Measurements.Laboratory
