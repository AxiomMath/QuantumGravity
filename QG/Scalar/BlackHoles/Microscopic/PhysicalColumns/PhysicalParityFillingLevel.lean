import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalDoubleMarkerDigits

/-! The parity-selected physical filling on a single compressed level. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalInstalledParityFilling

open BodyPlacement (Filling Supported nearestScale)
open PhysicalFillingLevelReads (Input)
open PhysicalStationaryLevelFilling (Level)
open PhysicalDoubleMarkerMount (Room parityColumn columnIso columnIso_apply)
open PhysicalSecondaryMarker (Triple)
open PhysicalFillingParityRank (Compression)
open QG.Scalar.Binding
open QG.Scalar.Records (ket_inner)
open private joinOn from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingMarkerLaw
open private primary_measurable_pos from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalDoubleMarkerMount

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
  {m τ rate count ext : ℝ} {bound : ℕ → ℝ} {d : ℕ}

/-- Keep the compressed level, its common phase, and the literal secondary join. -/
structure MountedLevel (p : Body.Calibration b) (m τ rate count ext : ℝ)
    (bound : ℕ → ℝ) (d : ℕ) where
  compressed : Level (x := x) p m τ rate count ext bound d
  even : Bool
  phase : ∀ u : (Dits d).E,
    x.θ.boundary.symmetry.sign (compressed.input.shell.install (compressed.coefficients u)) =
      RowSign.eigenvalue even • compressed.input.shell.install (compressed.coefficients u)
  room : Room compressed.input
  secondary : Triple x (nearestScale m) τ

variable (V : MountedLevel (x := x) p m τ rate count ext bound d)

def MountedLevel.vector (j : Fin d) : x.H.E :=
  parityColumn V.compressed.input V.room V.secondary V.even (V.compressed.coefficients (ket j))

def MountedLevel.degree : ℕ :=
  V.compressed.input.shell.degree + 3 + if V.even then 3 else 0

theorem MountedLevel.even_column (h : V.even = true) (j : Fin d) :
    V.vector j = PhysicalDoubleMarkerMount.column V.compressed.input V.room V.secondary
      (V.compressed.coefficients (ket j)) := by
  rw [MountedLevel.vector, parityColumn, ite_eq_left h, columnIso_apply]

theorem MountedLevel.odd_column (h : V.even = false) (j : Fin d) :
    V.vector j = V.compressed.column j := by
  simp only [MountedLevel.vector, h, PhysicalDoubleMarkerMount.parityColumn_odd, Level.column]

theorem MountedLevel.fixed (j : Fin d) : x.θ.boundary.symmetry.sign (V.vector j) = V.vector j :=
  PhysicalDoubleMarkerMount.parityColumn_fixed _ V.room V.secondary _ _ (V.phase (ket j))

theorem MountedLevel.gram (j k : Fin d) :
    ⟪V.vector j, V.vector k⟫_ℂ = if j = k then 1 else 0 := by
  by_cases h : V.even = true
  · rw [V.even_column h, V.even_column h, ← columnIso_apply, ← columnIso_apply,
      (columnIso _ _ _).inner_map_map, V.compressed.coefficients.inner_map_map, ket_inner]
    by_cases hj : j = k <;> simp [hj]
  · have h' : V.even = false := Bool.eq_false_of_not_eq_true h
    rw [V.odd_column h', V.odd_column h']
    exact V.compressed.gram j k

theorem MountedLevel.filling {C : ℝ} (hCount : max 2 (count + 3) ≤ C)
    (hm : 1 ≤ m) (ha : 1 ≤ nearestScale m) (hτ : 0 < τ) (hτ' : τ ≤ 1/8) (j : Fin d) :
    Filling x p m τ C (V.vector j) := by
  by_cases h : V.even = true
  · rw [V.even_column h]
    exact PhysicalDoubleMarkerMount.column_filling _ V.room V.secondary hm ha hτ hCount _
      ((V.compressed.coefficients.norm_map _).trans ((EuclideanSpace.basisFun (Fin d) ℂ).norm_eq_one j))
  · have h' : V.even = false := Bool.eq_false_of_not_eq_true h
    rw [V.odd_column h']
    exact V.compressed.filling (le_trans (max_le_max le_rfl (by linarith)) hCount) hm hτ hτ' j

theorem MountedLevel.degree_le (hm : 1 ≤ m) : (V.degree : ℝ) ≤ (count+3)*m^2 := by
  have hN := V.compressed.input.shell.count_with_marker
  have hm2 : 1 ≤ m^2 := one_le_pow₀ hm
  unfold MountedLevel.degree
  by_cases h : V.even = true
  · simp only [ite_eq_left h, Nat.cast_add, Nat.cast_ofNat]
    nlinarith only [hN, hm2]
  · simp only [ite_eq_right h, add_zero, Nat.cast_add, Nat.cast_ofNat]
    nlinarith only [hN, hm2]

open PhysicalDoubleMarkerMount (secondary_measurable fill_outside secondary_inside residual
  residual_norm residual_outside residual_momentum primary_inside)

private def residualIso (A : Input x p m τ rate count ext bound)
    (S : Triple x (nearestScale m) τ) : A.shell.coefficients →ₗᵢ[ℂ] x.H.E where
  toLinearMap := (joinOn secondary_measurable A.shell.install.toContinuousLinearMap
    (fill_outside A) (secondary_inside S)).toLinearMap
  norm_map' := residual_norm A S

/-- The cut sees the flat primary marginal in both restorations, after the unit
secondary join has already preserved the compressed coefficient inner product. -/
theorem double_restore_inner_eq_zero (A : Input x p m τ rate count ext bound)
    (R : Room A) (S : Triple x (nearestScale m) τ) (u v : A.shell.coefficients)
    (h : ⟪u,v⟫_ℂ = 0) (X Y : Space3) :
    ⟪restore x 0 X (PhysicalDoubleMarkerMount.column A R S u),
      restore x 0 Y (PhysicalDoubleMarkerMount.column A R S v)⟫_ℂ = 0 := by
  let : FiniteDimensional ℂ A.shell.coefficients := A.shell.finite
  let : CompleteSpace A.shell.coefficients := FiniteDimensional.complete ℂ _
  let E := residualIso A S
  have hPair := PhysicalFillingMarkerLaw.restored_join_pair A.bands.pos τ R.guard
    (primary_measurable_pos A) (primary_inside A R) A.marker_wave A.marker_off
    E.toContinuousLinearMap (residual_outside A R S) (residual_momentum A R S) X Y u v
  change _ = _ * ⟪E u, E v⟫_ℂ at hPair
  rw [E.inner_map_map, h, mul_zero] at hPair
  have hZero :
      ⟪restore x 0 X (PhysicalFillingCentreCut.cut x (PhysicalLocalizedFillingPrice.momentumBudget A.q τ)
        (PhysicalDoubleMarkerMount.marked A R S u)),
      restore x 0 Y (PhysicalFillingCentreCut.cut x (PhysicalLocalizedFillingPrice.momentumBudget A.q τ)
        (PhysicalDoubleMarkerMount.marked A R S v))⟫_ℂ = 0 := hPair
  unfold PhysicalDoubleMarkerMount.column
  rw [map_smul, map_smul, inner_smul_left, inner_smul_right, hZero, mul_zero, mul_zero]

theorem MountedLevel.restore_inner_eq_zero {j k : Fin d} (h : j ≠ k) (X Y : Space3) :
    ⟪restore x 0 X (V.vector j), restore x 0 Y (V.vector k)⟫_ℂ = 0 := by
  by_cases he : V.even = true
  · rw [V.even_column he, V.even_column he]
    apply double_restore_inner_eq_zero
    rw [V.compressed.coefficients.inner_map_map, ket_inner, ite_eq_right h]
  · have hf : V.even = false := Bool.eq_false_of_not_eq_true he
    rw [V.odd_column hf, V.odd_column hf]
    exact V.compressed.restore_inner_eq_zero h X Y

/-- The same selector and coefficients supplied to the original mesh level. -/
def MountedLevel.ofCompression {s : IdleLaw.Setting} {i : ℕ} {D : Mesh s}
    {L : Level (x := x) p (mass s i) τ rate count ext bound (dimension D i)}
    (C : Compression L.input.shell) {rate' : ℝ}
    (hm : 0 < mass s i) (hMesh : D.rate ≤ rate')
    (hRate : rate' * mass s i ^ 2 + Real.log 2 ≤ rate * mass s i ^ 2)
    (hDim : 0 < Module.finrank ℂ L.input.shell.coefficients) (hBound : ∀ j, 0 ≤ bound j)
    (R : Room (C.toLevel hm hMesh hRate hDim hBound).input)
    (S : Triple x (nearestScale (mass s i)) τ) :
    MountedLevel (x := x) p (mass s i) τ rate' count ext (fun j => Real.sqrt 2 * bound j)
      (dimension D i) :=
  ⟨C.toLevel hm hMesh hRate hDim hBound, C.even,
    C.level_digits_phase hm hMesh hRate hDim hBound, R, S⟩

end QG.Scalar.Microscopic.PhysicalInstalledParityFilling
