import QG.Scalar.Integration.Experiments.RegisteredNewtonRays
import QG.Scalar.Integration.Splitting.RegisteredSpeciesEnds

/-! Energy support of the conversion factor in the selected physical word. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering Witness
open QG.Scalar.Integration QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSpeciesBlocks
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries QG.Scalar.Integration.RegisteredSpeciesCompression
open Scattering.RadialRegistration (base)
open private Installed.readback from QG.Scalar.Integration.Splitting.RegisteredSpeciesEnds
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

private theorem unitary_eq_of_spectral_parts {H : Hilbert} (E : Spectrum H) (I : ℕ → Set ℝ)
    (hI : ∀ j, MeasurableSet (I j)) (hDisjoint : Pairwise fun i j => Disjoint (I i) (I j))
    {U V : Unitary H H} (hOn : ∀ j v, U (E.P (I j) v) = V (E.P (I j) v))
    (hOff : ∀ v, U (E.P (⋃ j, I j)ᶜ v) = V (E.P (⋃ j, I j)ᶜ v)) : U = V := by
  apply LinearIsometryEquiv.ext
  intro v
  have hSum := E.add I hI hDisjoint v
  have hOnUnion : U (E.P (⋃ j, I j) v) = V (E.P (⋃ j, I j) v) :=
    ((hSum.mapL (unitaryOp U)).congr_fun fun j => (hOn j v).symm).unique
      (hSum.mapL (unitaryOp V))
  rw [← outer_projection_compl E (MeasurableSet.iUnion hI) v]
  simp only [map_add, hOnUnion, hOff v]

private theorem installed_conversion_bands {D : PairDyads} {c : Constants} {s : Schedule}
    {stage : ℕ → ℕ} {a : ℝ} {ha : 0 < a} {L : ℕ → Op completedHilbert} {B : ℝ} {first : ℕ}
    {V : Unitary completedHilbert completedHilbert}
    (h : Installed D c s stage ha L B first V) (hB : B ∈ Ioo 0 (c.mass * r first / 4))
    (self : ∀ j, IsSelfAdjoint (L j)) : OuterBands c B 3 V := by
  let A := Kslab D c s stage ha L B first
  let F := Kfull D c s stage ha L B first
  let P := Kdiag D c s stage ha L B first
  let t := -1 / c.hbar
  obtain ⟨G, U, C, hStone, hGraph, hOff, hOn, hLow, hTransfer, _, _, hFour, hHigh⟩ :=
    outerDyadic_of_bounded (c := c) hB.1 A F P (slab_laws D c s stage ha L B first self hB.1)
      (full_laws D c s stage ha L B first self hB.1)
      (diag_laws D c s stage ha L B first self hB.1)
      (fun v _ => initial_zero D c s stage ha L B first hB v) t
  let W := C.trans (U t)
  have hW : Installed D c s stage ha L B first W := ⟨G, U, C, hStone, rfl, hGraph, hOff, hOn⟩
  obtain ⟨U₁, C₁, hV, hSlab₁, hOff₁, hOn₁, _, _⟩ := Installed.readback h hB.1 self
  obtain ⟨U₂, C₂, hW', hSlab₂, hOff₂, hOn₂, _, _⟩ := Installed.readback hW hB.1 self
  let E : Spectrum completedHilbert := (base c).F.energy
  obtain ⟨hI, hDisjointI, hCover, _⟩ := rareReturn_outerDyadicSlab_laws hB.1
  obtain ⟨hJ, hDisjointJ, _, _⟩ := rareReturn_outerDyadicBoundaryWindow_laws hB.1
  have hSlab : U₁ = U₂ := by
    refine unitary_eq_of_spectral_parts E _ hI hDisjointI
      (fun j v => (hSlab₁ j v).trans (hSlab₂ j v).symm) ?_
    intro v
    have hEmpty : E.P (∅ : Set ℝ) v = 0 := (lawZero E MeasurableSet.empty v).mp measure_empty
    simp only [hCover, compl_univ, hEmpty, map_zero]
  have hBoundary : C₁ = C₂ :=
    unitary_eq_of_spectral_parts E _ hJ hDisjointJ
      (fun j v => (hOn₁ j v).trans (hOn₂ j v).symm)
      (fun v => (hOff₁ v).trans (hOff₂ v).symm)
  have hEq : V = W := by rw [hV, hSlab, hBoundary, ← hW']
  rw [hEq]
  exact ⟨by norm_num, hLow, hTransfer, hFour, hHigh⟩

/-- On all sufficiently late first dyads the conversion in the physical word
has the factor-three band price in both directions. -/
theorem physical_conversion_bands (c : Constants) (visible : ℕ) :
    ∀ᶠ first : ℕ in atTop, ∀ {A : CollisionData} (S : RadialRegistration.Selection c A)
      {n j₀ : ℕ} {η δ : ℝ} {cube : WickVertexCubeFamily n}
      {Z : Choice c cube 25 η j₀ S.design.windows}
      {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
      {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule}
      {D D' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
      (word : PhysicalWord S Y motion s first D D' shell),
      OuterBands c (c.mass * r visible / 2) 3 word.R.map := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hr.eventually_gt_atTop (2 * r visible)] with first hFirst
  intro A S n j₀ η δ cube Z Y motion s D D' shell word
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hRadius : 0 < r visible := pow_pos (by norm_num) _
  have hB : c.mass * r visible / 2 ∈ Ioo 0 (c.mass * r first / 4) := by
    refine ⟨half_pos (mul_pos hMass hRadius), ?_⟩
    have h := mul_lt_mul_of_pos_left hFirst hMass
    change c.mass * r visible / 2 < c.mass * r first / 4
    linarith only [h]
  exact installed_conversion_bands word.conversion hB
    (fun j => IsSelfAdjoint.of_nonneg (nearbyLift_nonneg (speciesBand_measurable c j) S.design.g (D' j) c))

end QG.Scalar.Dynamics.Einstein
