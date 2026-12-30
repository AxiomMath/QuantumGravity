import QG.Scalar.Integration.Splitting.RegisteredSpeciesCompression
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterDyadicSlabs

/-! The two-species conversion blocks in the common dyadic slab and boundary installation. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSpeciesBlocks

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering
open RegisteredSpeciesCompression RegisteredConversionRow RegisteredSplitting
open Scattering.RadialRegistration (base)
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private outer_energy_project_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount
open private speciesRow_zero_after_projection from QG.Scalar.Integration.Splitting.RegisteredSpeciesCompression

set_option autoImplicit false

private abbrev energy (c : Constants) : Spectrum completedHilbert := (base c).F.energy

private abbrev I := rareReturn_outerDyadicSlab
private abbrev J := rareReturn_outerDyadicBoundaryWindow

/-- The slab and the two boundary compressions at a cut use the same exclusive upper index. -/
def last (c : Constants) (B : ℝ) (first j : ℕ) : ℕ :=
  (exists_last c (2 * rareReturn_outerDyadicBoundary B j) first).choose

theorem last_spec (c : Constants) (B : ℝ) (first j : ℕ) :
    first < last c B first j ∧
      ∀ k ≥ last c B first j, 2 * rareReturn_outerDyadicBoundary B j < c.mass * r k / 4 :=
  (exists_last c (2 * rareReturn_outerDyadicBoundary B j) first).choose_spec

variable (D : PairDyads) (c : Constants) (s : Schedule) (stage : ℕ → ℕ) {a : ℝ} (ha : 0 < a)
variable (L : ℕ → Op completedHilbert) (B : ℝ) (first : ℕ)

/-- The generator on the slab at index `j`. -/
def Kslab (j : ℕ) : Op completedHilbert :=
  compression D c s stage ha L (I B j) first (last c B first j)

/-- The full generator on the boundary window at index `j`. -/
def Kfull (j : ℕ) : Op completedHilbert :=
  compression D c s stage ha L (J B j) first (last c B first j)

/-- The generator on the boundary window with the two neighboring slab pieces kept diagonal. -/
def Kdiag (j : ℕ) : Op completedHilbert :=
  compression D c s stage ha L (J B j ∩ I B j) first (last c B first j) +
    compression D c s stage ha L (J B j ∩ I B (j + 1)) first (last c B first j)

/-- One term of the original two-species conversion sum compressed to the indicated energy set. -/
def compressedTerm (A : Set ℝ) (k : ℕ) : Op completedHilbert :=
  if first ≤ k then (energy c).P A * speciesRow D c s stage ha L k * (energy c).P A
  else 0

private theorem slab_upper (hB : 0 < B) (j : ℕ) :
    I B j ⊆ Iic (2 * rareReturn_outerDyadicBoundary B j) := by
  cases j with
  | zero =>
    intro e he
    change e < B at he
    change e ≤ 2 * rareReturn_outerDyadicBoundary B 0
    simp only [rareReturn_outerDyadicBoundary, pow_zero, mul_one]
    linarith
  | succ j =>
    intro e he
    exact he.2.le.trans (le_mul_of_one_le_left
      (by unfold rareReturn_outerDyadicBoundary; positivity) (by norm_num))

private theorem boundary_upper (hB : 0 < B) (j : ℕ) :
    J B j ⊆ Iic (2 * rareReturn_outerDyadicBoundary B j) := by
  intro e he
  have hEdge : 0 ≤ rareReturn_outerDyadicBoundary B j := by
    unfold rareReturn_outerDyadicBoundary
    positivity
  exact he.2.trans (by linarith)

theorem slab_hasSum (hB : 0 < B) (j : ℕ) :
    HasSum (compressedTerm D c s stage ha L first (I B j)) (Kslab D c s stage ha L B first j) :=
  compression_hasSum D s stage ha L ((rareReturn_outerDyadicSlab_laws hB).1 j)
    (slab_upper B hB j) first (last c B first j) (last_spec c B first j).2

theorem full_hasSum (hB : 0 < B) (j : ℕ) :
    HasSum (compressedTerm D c s stage ha L first (J B j)) (Kfull D c s stage ha L B first j) :=
  compression_hasSum D s stage ha L ((rareReturn_outerDyadicBoundaryWindow_laws hB).1 j)
    (boundary_upper B hB j) first (last c B first j) (last_spec c B first j).2

/-- Both diagonal pieces are exact sums with the same cutoff as the full window. -/
theorem diag_piece_hasSum (hB : 0 < B) (j i : ℕ) :
    HasSum (compressedTerm D c s stage ha L first (J B j ∩ I B i))
      (compression D c s stage ha L (J B j ∩ I B i) first (last c B first j)) :=
  compression_hasSum D s stage ha L
    (((rareReturn_outerDyadicBoundaryWindow_laws hB).1 j).inter
      ((rareReturn_outerDyadicSlab_laws hB).1 i))
    (inter_subset_left.trans (boundary_upper B hB j))
    first (last c B first j) (last_spec c B first j).2

theorem diag_hasSum (hB : 0 < B) (j : ℕ) :
    HasSum (fun k => compressedTerm D c s stage ha L first (J B j ∩ I B j) k +
      compressedTerm D c s stage ha L first (J B j ∩ I B (j + 1)) k)
      (Kdiag D c s stage ha L B first j) :=
  (diag_piece_hasSum D c s stage ha L B first hB j j).add
    (diag_piece_hasSum D c s stage ha L B first hB j (j + 1))

private theorem compression_laws (hL : ∀ j, IsSelfAdjoint (L j))
    {A U : Set ℝ} (hA : MeasurableSet A) (hU : MeasurableSet U) (hAU : A ⊆ U) (stop : ℕ) :
    let K := compression D c s stage ha L A first stop
    let P := (energy c).P U
    IsSelfAdjoint K ∧ P * K * P = K ∧
      (∀ (v : completedHilbert.E), finiteCount (base c) 4 v → K v = 0) ∧ (∀ v, HighLegs c v → K v = 0) := by
  have hSelf : IsSelfAdjoint (compression D c s stage ha L A first stop) := by
    simpa only [Complex.ofReal_one, one_smul] using
      signedCompression_selfAdjoint D c s stage ha L hL hA first stop 1
  have hLeft : (energy c).P U * (energy c).P A = (energy c).P A := by
    rw [← (energy c).inter _ _ hU hA, inter_eq_right.mpr hAU]
  have hRight : (energy c).P A * (energy c).P U = (energy c).P A := by
    rw [← (energy c).inter _ _ hA hU, inter_eq_left.mpr hAU]
  have hSupport : (energy c).P U * compression D c s stage ha L A first stop * (energy c).P U =
      compression D c s stage ha L A first stop := by
    simp only [compression, mul_assoc]
    rw [hRight, ← mul_assoc ((energy c).P U) ((energy c).P A), hLeft]
  refine ⟨hSelf, hSupport, ?_, ?_⟩
  · intro v hv
    rw [compression_apply, Finset.sum_eq_zero, map_zero]
    intro k _
    exact row_zero_of_finiteCount s stage k (L k) _
      (outer_energy_project_finiteCount (x := base c) hA hv)
  · intro v hv
    rw [compression_apply, Finset.sum_eq_zero, map_zero]
    intro k _
    exact row_zero_of_highLegs s stage k (L k) _ (hv.energyProjection hA)

theorem slab_laws (hL : ∀ j, IsSelfAdjoint (L j)) (hB : 0 < B) :
    ∀ j, let K := Kslab D c s stage ha L B first j
    let P := (energy c).P (I B j)
    IsSelfAdjoint K ∧ P * K * P = K ∧
      (∀ (v : completedHilbert.E), finiteCount (base c) 4 v → K v = 0) ∧ (∀ v, HighLegs c v → K v = 0) := by
  intro j
  have hI := (rareReturn_outerDyadicSlab_laws hB).1 j
  exact compression_laws D c s stage ha L first hL hI hI Subset.rfl (last c B first j)

theorem full_laws (hL : ∀ j, IsSelfAdjoint (L j)) (hB : 0 < B) :
    ∀ j, let K := Kfull D c s stage ha L B first j
    let P := (energy c).P (J B j)
    IsSelfAdjoint K ∧ P * K * P = K ∧
      (∀ (v : completedHilbert.E), finiteCount (base c) 4 v → K v = 0) ∧ (∀ v, HighLegs c v → K v = 0) := by
  intro j
  have hJ := (rareReturn_outerDyadicBoundaryWindow_laws hB).1 j
  exact compression_laws D c s stage ha L first hL hJ hJ Subset.rfl (last c B first j)

theorem diag_laws (hL : ∀ j, IsSelfAdjoint (L j)) (hB : 0 < B) :
    ∀ j, let K := Kdiag D c s stage ha L B first j
    let P := (energy c).P (J B j)
    IsSelfAdjoint K ∧ P * K * P = K ∧
      (∀ (v : completedHilbert.E), finiteCount (base c) 4 v → K v = 0) ∧ (∀ v, HighLegs c v → K v = 0) := by
  intro j
  have hJ := (rareReturn_outerDyadicBoundaryWindow_laws hB).1 j
  have hI := (rareReturn_outerDyadicSlab_laws hB).1
  obtain ⟨hl, hls, hlc, hlh⟩ :=
    compression_laws D c s stage ha L first hL (hJ.inter (hI j)) hJ inter_subset_left
      (last c B first j)
  obtain ⟨hr, hrs, hrc, hrh⟩ :=
    compression_laws D c s stage ha L first hL (hJ.inter (hI (j + 1))) hJ inter_subset_left
      (last c B first j)
  refine ⟨hl.add hr, ?_, ?_, ?_⟩
  · dsimp only [Kdiag]
    rw [mul_add, add_mul, hls, hrs]
  · intro v hv
    simp only [Kdiag, add_apply, hlc v hv, hrc v hv, add_zero]
  · intro v hv
    simp only [Kdiag, add_apply, hlh v hv, hrh v hv, add_zero]

/-- Every row vanishes on the initial slab because its upper endpoint is below the first floor. -/
theorem initial_zero (hB : B ∈ Ioo 0 (c.mass * r first / 4)) :
    ∀ v, Kslab D c s stage ha L B first 0 v = 0 := by
  intro v
  rw [Kslab, compression_apply, Finset.sum_eq_zero, map_zero]
  intro k hk
  have hScale : r first ≤ r k :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.mem_Ico.mp hk).1
  have hFloor : c.mass * r first / 4 ≤ c.mass * r k / 4 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hScale (mass_pos c).le) (by norm_num)
  exact speciesRow_zero_after_projection D s stage ha L measurableSet_Iio Iio_subset_Iic_self
    (hB.2.trans_le hFloor) v

end QG.Scalar.Integration.RegisteredSpeciesBlocks
