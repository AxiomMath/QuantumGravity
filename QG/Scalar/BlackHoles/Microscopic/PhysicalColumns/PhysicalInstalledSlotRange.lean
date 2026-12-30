import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedSlotSpectralSupport
import QG.Scalar.Integration.Placement.RegisteredFocusedPlacement

/-! The literal signed stationary column on the sampled rows of the installed slot. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Boson
open QG.Canonical.BH.IdleLaw (Opening Feed Live places)
open scoped Classical Topology

namespace QG.Scalar.Microscopic.PhysicalInstalledSlotRange

open QG.Canonical.PolygonView QG.Scalar.Integration
open PhysicalPolygonRead (orderedWave OrderedEq orderedMomentumEq_of_rows coordinatesOnly)
open PhysicalPolygonEmbedding
open PhysicalPolygonEmbeddingAssembly (SelectedAt)
open PhysicalPolygonJointWave (selectedRealized selectedRealized_wave)
open PhysicalPolygonOccupationScreen (Admitted)
open PhysicalPolygonPackedColumn (branch)
open PhysicalPolygonResidualSupport (Windows)
open PhysicalPolygonSlotGram (SlotProfile)
open PhysicalStationaryOpening (Family)
open PhysicalOrderedSlotRealization (literalColumn literalColumn_wave literalColumn_eq_zero_iff
  part_fixed_iff coefficient_mem_range_iff_part)
open PhysicalOrderedSlotSpectralSupport (literalColumn_occupied)
open private sectionOf stationaryOrdered from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedFocusedRange
open private branch_support from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedSlotSpectralSupport
open private lab_ae_of_shell total_at from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEmbeddingAssembly
open private allPermuted from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEmbedding
open private rawBranch from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonLinearity

set_option autoImplicit false
set_option maxHeartbeats 1400000

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {s : QG.ScalarModel.BH.IdleLaw.Setting} {P : Opening B s}
  {b : Radius} {p : Body.Calibration b}

/-- A finite sum from a single installed slot has a packed preimage,
and a strong limit of such sums still belongs to that slot. An exact
preimage gives a constant one-column approximation. -/
theorem packedSlotApproximation_iff_range (K : PhysicalPolygonReadData P)
    (z : Slot) (target : x.H.E) :
    Nonempty (PackedSlotApproximation K z target) ↔
      target ∈ range (K.insertion.slotInsertion z) := by
  constructor
  · rintro ⟨A⟩
    exact (part_fixed_iff K z target).mp A.part_fixed
  · rintro ⟨u, rfl⟩
    refine ⟨{ terms := fun _ => 1, packed := fun _ _ => u, tendsto_sum := ?_ }⟩
    simpa only [Fin.sum_univ_one] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => K.insertion.slotInsertion z u)
        atTop (𝓝 (K.insertion.slotInsertion z u)))

section Stationary

variable (A : Family B) (key : Live B) (G : Feed p (A.table.atKey key))
  (v : x.H.E) (hw : Windows key.val G.bodies.C)

local notation "O" => (A.table.atKey key)
local notation "coef" => (fun z => registeredStationaryCoefficient A key G z v)
local notation "column" => (literalColumn A key G v hw)

include hw in
private theorem literalColumn_ordered_sector (z : Slot) (odd : Bool) (n : ℕ) :
    ∀ᵐ a ∂rows (O).frame.μ odd, a ∈ (O).polygonChart.domain odd →
    ∀ᵐ k : Shell n ∂volume, ∀ j τ,
      (orderedWave odd n (column z) ((O).polygonChart.momenta a) k j τ ≠ 0 →
        SelectedAt (P := O) odd n a k j τ) ∧
      (O).polygonChart.factor c odd n a •
        orderedWave odd n (column z) ((O).polygonChart.momenta a) k j τ =
      if (O).polygonChart.armAt a.shape = arm z then
        (O).polygonChart.profile odd a τ • x.F.wave n (coef z (coordinatesOnly a)) k j else 0 := by
  let X := selectedRealized x
  let V := sectionOf O
  let U := coef z
  let g := polygonCoefficient (O).polygonChart c odd n (x := X) z (V U)
  let raw := rawBranch (O).polygonChart X z V odd n U
  let allowed := Admitted (O).polygonChart c
  have hraw : OrderedCarrier (allowed odd n) raw := stationaryOrdered A key G v hw z odd n
  have hJ := registeredStationaryJacobian_measurable A key
  have hWave := lab_ae_of_shell hJ (literalColumn_wave A key G v hw z (16 + scalarCount odd + n))
  have hOther := lab_ae_of_shell hJ (branch_support A key G v hw z (!odd) (16 + scalarCount odd + n))
  have hPerm := lab_ae_of_shell hJ (allPermuted hraw)
  have hRead := polygonSector_read (O).polygonChart c odd n hraw (hJ odd)
  have screen := PhysicalPolygonOccupationScreen.screen (A.readsTT key) (A.scalarClockBand key)
  filter_upwards [hWave, hOther, hPerm, hRead, screen.sample odd n] with a ha ho hp hr hs hd
  have hSelectedWave := selectedRealized_wave x n (V U (coordinatesOnly a))
  filter_upwards [ha hd, ho hd, hp hd, hr hd, hs hd, hSelectedWave] with k hWave hOther hPerm hRead hSample hSelectedWave j τ
  let q := insertMomenta c odd ((O).polygonChart.momenta a) k
  let σ := insertSpins odd τ j
  obtain ⟨hAligned, hParity, hSelected⟩ := hSample j τ
  have hOtherZero : shiftedSectors (branch (O).polygonChart X z V (!odd) U)
      (16 + scalarCount odd + n) q σ = 0 :=
    not_ne_iff.mp fun hn => hParity (hOther σ hn)
  have hOrdered : orderedWave odd n (column z) ((O).polygonChart.momenta a) k j τ =
      polygonSector (O).polygonChart c odd n g q σ := by
    calc
      _ = PhysicalPolygonPackedColumn.total (O).polygonChart X z V
          (16 + scalarCount odd + n) U q σ := congrFun hWave σ
      _ = _ := total_at (O).polygonChart X z V U odd n q σ hOtherZero
  have hCoef : g σ (a,k) = if (O).polygonChart.armAt a.shape = arm z then
      (O).polygonChart.profile odd a τ • x.F.wave n (U (coordinatesOnly a)) k j else 0 := by
    calc
      _ = if (O).polygonChart.armAt a.shape = arm z then
          ((O).polygonChart.profile odd a τ : ℂ) * X.F.wave n (V U (coordinatesOnly a)) k j else 0 :=
        polygonCoefficient_insert (O).polygonChart c odd n (x := X) z (V U) a k τ j
      _ = _ := by rw [congrFun hSelectedWave j]; rfl
  by_cases hAdmitted : allowed odd n q σ
  · exact ⟨fun _ => hSelected hAdmitted, by rw [hOrdered]; exact (hRead σ hAdmitted).trans hCoef⟩
  · have hZero (π : Equiv.Perm (Fin (16 + scalarCount odd + n))) :
        raw (q ∘ π) (σ ∘ π) = 0 :=
      not_ne_iff.mp fun hn => hAdmitted (hAligned π ((hPerm π).1 _ hn))
    have hSector : polygonSector (O).polygonChart c odd n g q σ = 0 := by
      change symmetricCarrier raw q σ = 0
      simp [symmetricCarrier, symmetrize, hZero]
    have hZeroCoef : g σ (a,k) = 0 := by
      have h := hZero 1
      change orderedRaw (O).polygonChart c odd n (g σ) q = 0 at h
      rw [orderedRaw_insert (O).polygonChart c odd n hd] at h
      have hWeight : Real.sqrt (laboratoryWeight (O).polygonChart c odd a).toReal ≠ 0 := by
        have hFactor := (PhysicalPolygonRead.chart_factor_pos (c := c) (O).polygonChart hd n).ne'
        rw [polygon_factor_eq (O).polygonChart c odd n hd] at hFactor
        exact (mul_ne_zero_iff.mp hFactor).2
      exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (Complex.ofReal_ne_zero.mpr hWeight))
    rw [hOrdered, hSector, ← hCoef, hZeroCoef, smul_zero]
    exact ⟨fun h => (h rfl).elim, rfl⟩

/-- Both original row laws recover the actual signed coefficient on the
literal Fock vector, with its selected legs and off-arm zero. -/
theorem literalColumn_ordered (z : Slot) (odd : Bool) :
    ∀ᵐ a ∂rows (O).frame.μ odd, a ∈ (O).polygonChart.domain odd →
    ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ j τ,
      (orderedWave odd n (column z) ((O).polygonChart.momenta a) k j τ ≠ 0 →
        SelectedAt (P := O) odd n a k j τ) ∧
      (O).polygonChart.factor c odd n a •
        orderedWave odd n (column z) ((O).polygonChart.momenta a) k j τ =
      if (O).polygonChart.armAt a.shape = arm z then
        (O).polygonChart.profile odd a τ • x.F.wave n (coef z (coordinatesOnly a)) k j else 0 := by
  filter_upwards [ae_all_iff.mpr (literalColumn_ordered_sector A key G v hw z odd)] with a ha hd n
  exact ha n hd

variable (K : PhysicalPolygonReadData (A.table.atKey key))
  (profiles : ∀ z, SlotProfile K.insertion
    (fun odd n => Admitted (A.table.atKey key).polygonChart c odd n) z)

include profiles in
/-- A comparison to one actual packed vector on the two measured ordered
branches suffices for membership in the installed coefficient range. -/
theorem coefficient_mem_range_iff_ordered (z : Slot) :
    coef z ∈ range (K.insertion.read z) ↔
      ∃ u : (K.insertion.space z).E,
        OrderedEq (O).polygonChart (K.insertion.slotInsertion z u) (column z) := by
  rw [coefficient_mem_range_iff_part A key G v hw K profiles, part_fixed_iff]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    rw [hu]
    exact fun _ => ae_of_all _ fun _ _ _ => ae_of_all _ fun _ _ _ => rfl
  · rintro ⟨u, hu⟩
    refine ⟨u, K.coordinates.determines _ _ ?_ (literalColumn_occupied A key G v hw z)
      (orderedMomentumEq_of_rows (O).polygonChart hu)⟩
    rw [← K.embedding.packedPut]
    exact K.embedding.occupied z _

/-- The zero case requires no comparison of ordered rows. -/
theorem approximation_of_coefficient_zero (z : Slot) (hz : coef z = 0) :
    Nonempty (PackedSlotApproximation K z (column z)) := by
  have hZero := (literalColumn_eq_zero_iff A key G v hw z).mpr hz
  apply (packedSlotApproximation_iff_range K z (column z)).mpr
  exact ⟨0, (map_zero _).trans hZero.symm⟩

include profiles in
/-- Exact coefficient comparison supplies the strong approximation on the literal
stationary column without modifying its support. -/
theorem coefficient_mem_range_iff_approximation (z : Slot) :
    coef z ∈ range (K.insertion.read z) ↔
      Nonempty (PackedSlotApproximation K z (column z)) := by
  rw [coefficient_mem_range_iff_part A key G v hw K profiles,
    packedSlotApproximation_iff_range, part_fixed_iff]

include profiles in
/-- The comparison to installed packed vectors is only needed on the
nonzero stationary slots. The resulting output has the original places
equation and the literal Hilbert sum. -/
theorem focusedPlacement_of_ordered_comparisons
    (compares : ∀ z, coef z ≠ 0 → ∃ u : (K.insertion.space z).E,
      OrderedEq (O).polygonChart (K.insertion.slotInsertion z u) (column z)) :
    ∃ out : x.H.E, places G K.read v out ∧ (∀ z, K.read.part z out = column z) ∧
      HasSum column out := by
  apply registeredFocusedPlacement_of_packed_limits A key G v hw K profiles
  intro z _
  by_cases hz : coef z = 0
  · exact approximation_of_coefficient_zero A key G v hw K z hz
  · exact (coefficient_mem_range_iff_approximation A key G v hw K profiles z).mp
      ((coefficient_mem_range_iff_ordered A key G v hw K profiles z).mpr (compares z hz))

end Stationary

end QG.Scalar.Microscopic.PhysicalInstalledSlotRange
