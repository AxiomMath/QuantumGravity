import QG.Scalar.Integration.Emission.RegisteredPolygonCopies
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonFocusSeparation

/-! Polygon data before choosing the radial source or registering a field.
The chart uses the actual countable allocation at the key. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Canonical.PolygonView

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants}

structure RawCopies (x : Realized c) (IZ : Iso x.H x.H) (C₀ : ℝ) (N : ℕ) where
  Key : Type
  s : Key → ScalarModel.BH.IdleLaw.Setting
  μ : Key → Measure Mat3
  uniform : ∀ q, uniformFrames (μ q)
  chart : ∀ q, Chart (s q) (μ q) QG.Scalar.Microscopic.PhysicalPolygonMirror.shape
  physical : ∀ q, ∃ (ι : Type) (_ : Countable ι)
    (P : QG.Scalar.Microscopic.PhysicalPolygonArmPatches.Allocation ι QG.Scalar.Microscopic.PhysicalPolygonPoles.positivePatch)
    (i : ι) (hw : QG.Scalar.Microscopic.PhysicalPolygonRows.Windows (s q)),
    chart q = QG.Scalar.Microscopic.PhysicalPolygonCarrier.chart P i hw (uniform q)
  separate : Pairwise fun q q' => QG.Scalar.Microscopic.PhysicalPolygonFocusSeparation.Separated (chart q) (chart q')
  packed : ∀ q, Packed (s q)
  mesh : ∀ q, Mesh (s q)
  shapes : ∀ q, Shapes (chart q) (packed q)
  initial : Key → ℕ
  τ : Key → ℝ
  C : Key → ℝ
  copies : ∀ q, Canonical.EmissionSpace.Copies QG.Scalar.Binding.radiusCalibration (initial q)
    (τ q) (C q) (mesh q) (shapes q) IZ
  floor : ∀ q, N ≤ (s q).1
  band : ∀ q, (s q).2.1 ∈ Icc (0.45 * r (s q).1) (2.1 * r (s q).1)
  entry : ∀ q, mass (s q) (initial q) ≤ 2 * (s q).2.1
  price : ∀ q, C q ≤ max C₀ (r (s q).1 ^ (1/10 : ℝ))
  small : ∀ q, τ q ≤ 1/2048

namespace RawCopies

variable {x : Realized c} {IZ : Iso x.H x.H} {C₀ : ℝ} {N : ℕ} (D : RawCopies x IZ C₀ N)

def slots (d j : ℕ) : Set x.H.E :=
  {u | ∃ q, (D.s q).1 = j ∧ u ∈ QG.Scalar.Microscopic.PhysicalAdmittedColours.elementary (D.copies q) d}

def waves (d j : ℕ) : Set x.H.E :=
  {u | ∃ q, (D.s q).1 = j ∧ u ∈ (D.copies q).generators d}

theorem ordered (q : D.Key) :
    QG.Scalar.Microscopic.PhysicalPolygonRead.OrderedCoordinates (x := x) (D.chart q) := by
  obtain ⟨ι, _, P, i, hw, e⟩ := D.physical q
  rw [e]
  apply QG.Scalar.Microscopic.PhysicalPolygonReconstruction.orderedCoordinates_of_density
  intro odd
  exact (QG.Scalar.Microscopic.PhysicalPolygonCentredMeasure.density_measurable.comp
    (show Measurable Row.shape from measurable_id.snd.snd.snd.fst)).aemeasurable

theorem readsTT (q : D.Key) : QG.Scalar.Microscopic.PhysicalPolygonOccupationScreen.ReadsTT (D.chart q) := by
  obtain ⟨ι, _, P, i, hw, e⟩ := D.physical q
  rw [e]
  exact QG.Scalar.Microscopic.PhysicalPolygonFocusSeparation.carrier_readsTT P i hw (D.uniform q)

theorem pole (q : D.Key) : (D.chart q).pole = QG.Scalar.Microscopic.PhysicalPolygonPoles.pole := by
  obtain ⟨ι, _, P, i, hw, e⟩ := D.physical q
  rw [e]
  rfl

theorem tuples : PhysicalTuples x C₀ N D.waves := by
  rintro d j u ⟨q, rfl, F, hF, _, f, _, hv⟩
  exact ⟨D.floor q, D.s q, D.μ q, _, D.chart q, D.initial q, _, _, _, F, f, rfl,
    D.band q, D.entry q, D.price q, D.small q, hF, hv⟩

end RawCopies
end QG.Scalar.Integration.RegisteredEmission
