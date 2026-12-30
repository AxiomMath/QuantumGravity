import QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularMesh
import QG.Scalar.Geometry.Flow.CutFlow

/-! Order-six apertures of the actual tapered inverse-shear mesh. The
centres can be different transported entrances. The strict margin is a
premise for the full prepared input. The stationarity statement for
`Stage.radialData` concerns a recentered spherical scalar projection.
The previous single-entrance premise in the compact fit has no bound
for the full prepared translates. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH QG.Canonical.BH.RegularFlow
  QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open ScalarModel.BH (Schedule units)

set_option synthInstance.maxSize 2048

/-- The exact Fourier distance to any smooth entrance is continuous in
the complete coherent coordinate vector, after inverse shear, taper and
dilation. This uses the physical component-sum norm. -/
theorem regularEnergyPrepared_xNorm_continuous {s : Schedule} {j : ℕ} (S : Stage s j)
    {lo hi L : ℝ} (A : RegularEnergyAnnularCubic units lo hi)
    (hL : L ∈ Icc (1 / 4 : ℝ) 4) (m : ℕ) {w : Amp} (hw : X m w) :
    let y := fun p : EuclideanSpace ℂ (Fin S.modes.d) => dilatedEnergy L
      (regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse A)
        (S.project (S.modes.vector p)))
    Continuous (fun p => xNorm m (y p - w)) := by
  intro y
  obtain ⟨hy, hcoord⟩ := regularEnergyAnnularInverse_mesh_coordinates S A hL
  have he (p : EuclideanSpace ℂ (Fin S.modes.d)) :
      phaseXTwo (coordinates m (y p) - coordinates m w) = xNorm m (y p - w) := by
    rw [← coordinates_sub (hy p m) hw, phaseXTwo, ← xNorm_sq (x_sub (hy p m) hw),
      Real.sqrt_sq (xNorm_nonneg _ _)]
  simp_rw [← he]
  exact phaseXTwo_continuous.comp ((hcoord m).continuous.sub continuous_const)

/-- A pointwise strict margin on a compact set of the original coherent
coordinates suffices for a finite collection of open order-six charts.
Each inner chart has closure in an outer chart at the same entrance. -/
theorem regularEnergyPrepared_finite_apertures {ι : Type*}
    {s : Schedule} {j : ℕ} (S : Stage s j)
    {lo hi L : ℝ} (A : RegularEnergyAnnularCubic units lo hi)
    (hL : L ∈ Icc (1 / 4 : ℝ) 4)
    (centre : ι → Amp) (hcentre : ∀ i, X 6 (centre i))
    (innerRadius outerRadius : ι → ℝ) (hRadius : ∀ i, innerRadius i < outerRadius i)
    {K : Set (EuclideanSpace ℂ (Fin S.modes.d))} (hK : IsCompact K) :
    let y := fun p : EuclideanSpace ℂ (Fin S.modes.d) => dilatedEnergy L
      (regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse A)
        (S.project (S.modes.vector p)))
    (∀ p ∈ K, ∃ i, xNorm 6 (y p - centre i) < innerRadius i) →
    ∃ F : Finset ι, ∃ innerChart outerChart : ι → Set (EuclideanSpace ℂ (Fin S.modes.d)),
      K ⊆ ⋃ i ∈ F, innerChart i ∧
      ∀ i, IsOpen (innerChart i) ∧ IsOpen (outerChart i) ∧
        closure (innerChart i) ⊆ outerChart i ∧
        ∀ p ∈ outerChart i,
          SmoothEnergy (y p) ∧ xNorm 6 (y p - centre i) < outerRadius i := by
  intro y hMargin
  let distance (i : ι) (p : EuclideanSpace ℂ (Fin S.modes.d)) := xNorm 6 (y p - centre i)
  let U (i : ι) := {p | distance i p < innerRadius i}
  let V (i : ι) := {p | distance i p < outerRadius i}
  have hcont (i : ι) : Continuous (distance i) :=
    regularEnergyPrepared_xNorm_continuous S A hL 6 (hcentre i)
  have hU (i : ι) : IsOpen (U i) := isOpen_lt (hcont i) continuous_const
  have hV (i : ι) : IsOpen (V i) := isOpen_lt (hcont i) continuous_const
  have hCover : K ⊆ ⋃ i, U i := fun p hp => mem_iUnion.mpr (hMargin p hp)
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover U hU hCover
  refine ⟨F, U, V, hF, fun i => ⟨hU i, hV i, ?_, ?_⟩⟩
  · have hClosure : closure (U i) ⊆ {p | distance i p ≤ innerRadius i} :=
      closure_minimal (fun p hp => show distance i p ≤ innerRadius i from le_of_lt hp) (isClosed_le (hcont i) continuous_const)
    exact fun p hp => (show distance i p ≤ innerRadius i from hClosure hp).trans_lt (hRadius i)
  · exact fun p hp => ⟨(regularEnergyAnnularInverse_mesh_coordinates S A hL).1 p, hp⟩

end QG.Scalar.Fields
