import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalNormalizedFilling
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryFillingRank
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingLevelReads
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighBodyInstalled

/-! The rounded Bose code on the original high levels of the selected opening. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalStationaryLevelFilling

open BodyPlacement (nearestScale markerBand)
open PhysicalFillingGeometry (scale)
open PhysicalFillingOpening (HighLevel FillingAxes)
open PhysicalFillingLevelReads (Input)
open PhysicalNormalizedFilling (install install_filling install_restore_inner_eq_zero)
open PhysicalLocalizedFillingPrice (windowWidth momentumBudget)
open PhysicalCopyTrueMarker (referenceRadius referenceScale)
open PhysicalMaskedFillingInterior (markerRegion_measurable)
open PhysicalHighBodyInstalled (FillingInput)
open QG.Scalar.Binding.PressureFillingAttainedCode (attainedCoefficients)
open QG.Scalar.Records (ket_inner)
open private Input.filling_outside from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingLevelReads

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
  {s : IdleLaw.Setting} {m τ rate count exteriorRadius : ℝ} {bound : ℕ → ℝ}

/-- The physical data and the finite mesh dimensions remain available
for both the translated Gram and the interior position graph. -/
structure Level (p : Body.Calibration b) (m τ rate count exteriorRadius : ℝ)
    (bound : ℕ → ℝ) (d : ℕ) where
  input : Input x p m τ rate count exteriorRadius bound
  marker_norm : ‖input.marker‖ = 1
  guard : referenceRadius input.q τ ≤ (20 * referenceScale input.q ^ (3 / 4 : ℝ))⁻¹
  room : windowWidth m τ ≤ momentumBudget input.q τ
  separation : Disjoint (Body.filling (nearestScale m)) (markerBand (nearestScale m))
  rank : d ≤ Module.finrank ℂ input.shell.coefficients

variable {d : ℕ} (L : Level (x := x) p m τ rate count exteriorRadius bound d)

/-- Use the first mesh number of attained coordinates of the same shell. -/
def Level.coefficients : (Dits d).E →ₗᵢ[ℂ] L.input.shell.coefficients := by
  let : FiniteDimensional ℂ L.input.shell.coefficients := L.input.shell.finite
  exact attainedCoefficients L.rank

def Level.column (j : Fin d) : x.H.E := L.input.column (L.coefficients (ket j))

private def Level.embedding : L.input.shell.coefficients →ₗᵢ[ℂ] x.H.E :=
  install L.input.shell L.input.bands.pos (markerRegion_measurable m) L.input.marker_in
    (Input.filling_outside L.input) L.input.marker_wave L.input.marker_off L.guard L.room

theorem Level.column_eq_install (j : Fin d) : L.column j = L.embedding (L.coefficients (ket j)) := rfl

/-- Each local physical vector is itself a canonical filling. -/
theorem Level.filling {C : ℝ} (hC : max 2 count ≤ C) (hm : 1 ≤ m) (hτ : 0 < τ)
    (hτ' : τ ≤ 1 / 8) (j : Fin d) : BodyPlacement.Filling x p m τ C (L.column j) := by
  rw [L.column_eq_install]
  exact install_filling L.input.shell L.input.bands.pos (markerRegion_measurable m) L.input.marker_in
    (Input.filling_outside L.input) L.input.marker_wave L.input.marker_off L.guard L.room hC hm hτ hτ'
    L.input.scale_eq L.separation _ (by rw [L.coefficients.norm_map]; exact (EuclideanSpace.basisFun (Fin d) ℂ).norm_eq_one j)

theorem Level.gram (j k : Fin d) : ⟪L.column j, L.column k⟫_ℂ = if j = k then 1 else 0 := by
  rw [L.column_eq_install, L.column_eq_install, L.embedding.inner_map_map, L.coefficients.inner_map_map]
  by_cases h : j = k <;> simpa only [h, ite_true, ite_false, ite_eq_right] using (ket_inner j k)

theorem Level.restore_inner_eq_zero {j k : Fin d} (h : j ≠ k) (X Y : Space3) :
    ⟪restore x 0 X (L.column j), restore x 0 Y (L.column k)⟫_ℂ = 0 := by
  rw [L.column_eq_install j, L.column_eq_install k]
  exact install_restore_inner_eq_zero L.input.shell L.input.bands.pos (markerRegion_measurable m)
    L.input.marker_in (Input.filling_outside L.input) L.input.marker_wave L.input.marker_off L.guard L.room
    _ _ (by rw [L.coefficients.inner_map_map, ket_inner, ite_eq_right h]) X Y

/-- The same installed columns have the coherent synthesis used in the
interior bound, with the original independent shell and marker reads. -/
theorem Level.interiorInput : Nonempty (FillingInput L.column p m τ rate count exteriorRadius bound) := by
  apply FillingInput.of_columns L.input.shell L.input.q L.input.bands L.input.scale_eq
    L.input.marker L.marker_norm L.input.marker_wave L.input.marker_off L.input.marker_in L.separation
    (fun j => L.coefficients (ket j))
  · rw [orthonormal_iff_ite]
    intro j k
    rw [L.coefficients.inner_map_map]
    by_cases h : j = k <;> simpa only [h, ite_true, ite_false, ite_eq_right] using (ket_inner j k)
  · exact orthonormal_iff_ite.mpr L.gram
  · intro j
    exact ⟨(Input.filling_outside L.input) _, rfl⟩

variable {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F}
  {P : QG.Canonical.BH.IdleLaw.Opening B s}

/-- Assemble the original mesh columns using the independently restored
orthogonality across distinct levels. -/
structure MeshFilling (p : Body.Calibration b) (P : QG.Canonical.BH.IdleLaw.Opening B s)
    (τ C rate count exteriorRadius : ℝ) (bound : ℕ → ℝ) where
  level : ∀ i : HighLevel s,
    Level (x := x) p (mass s i.1) τ rate count exteriorRadius bound (dimension P.d i.1)
  count_le : max 2 count ≤ C
  mass_ge_one : ∀ i : HighLevel s, 1 ≤ mass s i.1
  narrow : 0 < τ ∧ τ ≤ 1/8
  cross_level : ∀ (i i' : HighLevel s), i ≠ i' → ∀ j j' (X Y : Space3),
    ⟪restore x 0 X ((level i).column j), restore x 0 Y ((level i').column j')⟫_ℂ = 0

variable {C : ℝ} (M : MeshFilling p P τ C rate count exteriorRadius bound)

private theorem restore_origin (v : x.H.E) : restore x 0 0 v = v := by
  apply QG.Scalar.Scattering.wave_extensionality x.F
  intro n
  filter_upwards [PhysicalRecoilMomentum.restore_wave_momentum (x := x) 0 v n] with k hk
  funext j
  rw [hk j]
  simp [cis]

/-- The canonical column Gram for a fixed opening uses the literal
normalized filling and the retained attained shell digits. -/
def MeshFilling.axes : FillingAxes p P τ C where
  column i := (M.level i).column
  filling i := (M.level i).filling M.count_le (M.mass_ge_one i) M.narrow.1 M.narrow.2
  same i := (M.level i).gram
  distinct i i' h j j' := by
    simpa only [restore_origin] using M.cross_level i i' h j j' 0 0

theorem MeshFilling.restore_inner_eq_zero {i i' : HighLevel s}
    {j : Fin (dimension P.d i.1)} {j' : Fin (dimension P.d i'.1)}
    (h : (i, j.val) ≠ (i', j'.val)) (X Y : Space3) :
    ⟪restore x 0 X (M.axes.column i j), restore x 0 Y (M.axes.column i' j')⟫_ℂ = 0 := by
  by_cases hi : i = i'
  · subst i'
    exact (M.level i).restore_inner_eq_zero (fun hj => h (by rw [hj])) X Y
  · exact M.cross_level i i' hi j j' X Y

end QG.Scalar.Microscopic.PhysicalStationaryLevelFilling
