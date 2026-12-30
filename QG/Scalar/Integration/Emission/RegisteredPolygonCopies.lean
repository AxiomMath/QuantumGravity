import QG.Scalar.Integration.Emission.RegisteredAdmittedBand
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedColours

/-! `sp:V:last-two` and polygon escape. Use the same signed copies for the graph bounds and
the test on all depths. The isometry in the copy equation is the mixed shift of the raw
opening. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Canonical.PolygonView
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs)
open QG.Scalar.Microscopic.OpeningOccupiedRestrictions (AdmittedEnclosure)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {S : PhysicalSources x} {E : FactorInputs S}

structure PolygonCopies (Y : AdmittedEnclosure E) (C₀ : ℝ) (N : ℕ) where
  Key : Type
  s : Key → ScalarModel.BH.IdleLaw.Setting
  μ : Key → Measure Mat3
  shape : Key → Shape41 → Order
  chart : ∀ q, Chart (s q) (μ q) (shape q)
  packed : ∀ q, Packed (s q)
  mesh : ∀ q, Mesh (s q)
  shapes : ∀ q, Shapes (chart q) (packed q)
  initial : Key → ℕ
  τ : Key → ℝ
  C : Key → ℝ
  copies : ∀ q, Canonical.EmissionSpace.Copies QG.Scalar.Binding.radiusCalibration (initial q)
    (τ q) (C q) (mesh q) (shapes q) E.source.shift
  ordered : ∀ q, QG.Scalar.Microscopic.PhysicalPolygonRead.OrderedCoordinates (x := x) (chart q)
  distinct : ∀ d, Pairwise fun q q' => ∀ u ∈ (copies q).generators d,
    ∀ v ∈ (copies q').generators d, ⟪u,v⟫_ℂ = 0
  generators : ∀ d j, Y.generators d j =
    {u | ∃ q, (s q).1 = j ∧ u ∈ (copies q).generators d}
  floor : ∀ q, N ≤ (s q).1
  band : ∀ q, (s q).2.1 ∈ Icc (0.45 * r (s q).1) (2.1 * r (s q).1)
  entry : ∀ q, mass (s q) (initial q) ≤ 2 * (s q).2.1
  price : ∀ q, C q ≤ max C₀ (r (s q).1 ^ (1/10 : ℝ))
  small : ∀ q, τ q ≤ 1/2048

namespace PolygonCopies

variable {C₀ : ℝ} {N : ℕ} {Y : AdmittedEnclosure E} (D : PolygonCopies Y C₀ N)

include D in
theorem tuples : PhysicalTuples x C₀ N Y.generators := by
  intro d j u hu
  rw [D.generators] at hu
  obtain ⟨q, rfl, F, hF, _, f, _, hv⟩ := hu
  exact ⟨D.floor q, D.s q, D.μ q, D.shape q, D.chart q, D.initial q, _, _, _, F, f, rfl,
    D.band q, D.entry q, D.price q, D.small q, hF, hv⟩

theorem fixed (q : D.Key) {d : ℕ} {u : x.H.E} (hu : u ∈ (D.copies q).generators d) :
    E.source.level d ((D.s q).1, true) u = u := by
  apply (Y.enclosure d _ u).mpr
  rw [D.generators]
  exact subset_closure (Submodule.subset_span ⟨q, rfl, hu⟩)

end PolygonCopies
end QG.Scalar.Integration.RegisteredEmission
