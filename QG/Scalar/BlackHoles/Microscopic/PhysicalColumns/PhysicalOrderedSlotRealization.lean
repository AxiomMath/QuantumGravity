import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedFocusedRange

/-! Installed slot projections of the literal signed stationary Fock columns. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Boson
open QG.Canonical.BH.IdleLaw (Opening Feed Live places)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalOrderedSlotRealization

open QG.Canonical.PolygonView
open QG.Scalar.Integration
open PhysicalPolygonEmbeddingAssembly (PackedWave packed_put_of_ordered)
open PhysicalPolygonOccupationScreen (Admitted)
open PhysicalPolygonRowClosure (includePacked)
open PhysicalPolygonSlotGram (SlotProfile)
open PhysicalStationaryOpening (Family)
open PhysicalOrderedFocusedRange (literalSector PackedSlotColumn packedSlotColumn_of_profile
  exists_literalColumn view_slotInsertion slot_read_eq_iff)
open PhysicalPolygonResidualSupport (Windows)

set_option autoImplicit false
set_option maxHeartbeats 1200000

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {s : QG.ScalarModel.BH.IdleLaw.Setting} {P : Opening B s}
  {radius : Radius} {cal : Body.Calibration radius}

section Packed

variable (K : PhysicalPolygonReadData P)

/-- The canonical part uses the adjoint of the actual slot insertion. -/
theorem part_eq_slotInsertion (z : Slot) (v : x.H.E) :
    K.read.part z v = K.insertion.slotInsertion z
      ((K.insertion.put.toContinuousLinearMap.adjoint v) z) :=
  K.insertion.part_apply z v

/-- The installed read is unchanged on its own canonical packed part. -/
theorem view_part (z : Slot) (v : x.H.E) :
    K.read.view z (K.read.part z v) = K.read.view z v := by
  rw [part_eq_slotInsertion]
  change K.insertion.view z (K.insertion.slotInsertion z _) = _
  rw [view_slotInsertion]
  rfl

/-- Fixed vectors of the canonical packed part are precisely its installed columns. -/
theorem part_fixed_iff (z : Slot) (v : x.H.E) :
    K.read.part z v = v ↔ v ∈ range (K.insertion.slotInsertion z) := by
  constructor
  · intro h
    exact ⟨_, (part_eq_slotInsertion K z v).symm.trans h⟩
  · rintro ⟨u, rfl⟩
    change K.insertion.slotInsertion z
      ((K.insertion.slotInsertion z).toContinuousLinearMap.adjoint
        (K.insertion.slotInsertion z u)) = _
    exact congrArg (K.insertion.slotInsertion z)
      (DFunLike.congr_fun (K.insertion.slotInsertion z).adjoint_comp_self u)

/-- The physical embedding's two sample equations already imply the
occupied ordered identity on each of its original packed slots. -/
theorem packedWave_installed : PackedWave K.insertion := by
  constructor
  · intro z u
    rw [← K.embedding.packedPut]
    exact K.embedding.occupied z _
  · intro odd z u
    let u' := K.embedding.includePacked z u
    have hPut : K.embedding.put z u' = K.insertion.slotInsertion z u :=
      K.embedding.packedPut z u
    have hRead : K.embedding.read z u' = K.insertion.read z u :=
      K.embedding.packedRead z u
    have hOn := K.embedding.coefficient odd z u'
    have hOff := K.embedding.offArm odd z u'
    rw [hPut, hRead] at hOn
    rw [hPut] at hOff
    filter_upwards [hOn, hOff] with a hOn hOff hd n
    by_cases hArm : P.polygonChart.armAt a.shape = arm z
    · simpa only [ite_eq_left hArm] using hOn hd hArm n
    · filter_upwards [hOff hd hArm n] with k hk j τ
      rw [ite_eq_right hArm, hk j τ, smul_zero]

end Packed

section Stationary

variable (A : Family B) (key : Live B) (G : Feed cal (A.table.atKey key))
  (v : x.H.E) (hw : Windows key.val G.bodies.C)

local notation "coef" => (fun z => registeredStationaryCoefficient A key G z v)

/-- The actual signed coefficient with both ordered occupation branches
installed in the original Fock carrier. -/
def literalColumn (z : Slot) : x.H.E :=
  (exists_literalColumn A key G v hw z).exists.choose

theorem literalColumn_wave (z : Slot) (N : ℕ) :
    x.F.wave N (literalColumn A key G v hw z) =ᵐ[volume] literalSector z (coef z) N :=
  (exists_literalColumn A key G v hw z).exists.choose_spec.1 N

theorem literalColumn_norm_sq (z : Slot) :
    ‖literalColumn A key G v hw z‖ ^ 2 = ‖coef z‖ ^ 2 :=
  (exists_literalColumn A key G v hw z).exists.choose_spec.2

theorem literalColumn_eq_zero_iff (z : Slot) :
    literalColumn A key G v hw z = 0 ↔ coef z = 0 := by
  have hn := literalColumn_norm_sq A key G v hw z
  rw [sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at hn
  rw [← norm_eq_zero, hn, norm_eq_zero]

theorem literalColumn_invalid_resident (i : Fin 2) (m k : ℕ)
    (h : ¬ (0 < m ∧ k < dimension (A.table.atKey key).d m)) :
    literalColumn A key G v hw (.resident i m k) = 0 :=
  (literalColumn_eq_zero_iff A key G v hw _).2
    (registeredStationaryCoefficient_resident_zero A key G v i m k h)

theorem literalColumn_late_departure (i : Fin 3) (t : ℕ) (h : (r key.val.1) ^ 3 < t) :
    literalColumn A key G v hw (.departed i (some t)) = 0 :=
  (literalColumn_eq_zero_iff A key G v hw _).2
    (registeredStationaryCoefficient_departed_zero A key G v i t h)

variable (K : PhysicalPolygonReadData (A.table.atKey key))
  (profiles : ∀ z, SlotProfile K.insertion (fun odd n => Admitted (A.table.atKey key).polygonChart c odd n) z)

/-- The closed-row physical profile and the already installed packed slot
coincide on the included packed vector. The physical coefficient and
off-arm equations give the put comparison by occupied Fock reconstruction. -/
theorem packedPut_installed (z : Slot) (u : (K.insertion.space z).E) :
    (profiles z).put (includePacked K.insertion z u) = K.insertion.slotInsertion z u :=
  packed_put_of_ordered _ K.insertion profiles (registeredStationaryJacobian_measurable A key)
    (PhysicalPolygonOccupationScreen.screen (A.readsTT key) (A.scalarClockBand key))
    (packedWave_installed K) z u

include profiles

theorem packedSlotColumn_installed (z : Slot) (u : (K.insertion.space z).E) :
    PackedSlotColumn K.insertion z u :=
  packedSlotColumn_of_profile K.insertion z (profiles z) u (packedPut_installed A key K profiles z u)

private theorem view_slot_eq_iff_column (z : Slot) (u : (K.insertion.space z).E) :
    K.read.view z (K.insertion.slotInsertion z u) = coef z ↔
      K.insertion.slotInsertion z u = literalColumn A key G v hw z := by
  rw [slot_read_eq_iff A key G v hw K z u (packedSlotColumn_installed A key K profiles z u)]
  constructor
  · intro h
    exact QG.Scalar.Scattering.wave_extensionality x.F
      (fun N => (h N).trans (literalColumn_wave A key G v hw z N).symm)
  · intro h
    rw [h]
    exact literalColumn_wave A key G v hw z

/-- Range membership reduces to the single fixed-vector law for the literal
Fock column under the already installed canonical part. -/
theorem coefficient_mem_range_iff_part (z : Slot) :
    coef z ∈ range (K.insertion.read z) ↔
      K.read.part z (literalColumn A key G v hw z) = literalColumn A key G v hw z := by
  rw [part_fixed_iff]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, (view_slot_eq_iff_column A key G v hw K profiles z u).1 ?_⟩
    change K.insertion.view z (K.insertion.slotInsertion z u) = _
    rwa [view_slotInsertion]
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    have h := (view_slot_eq_iff_column A key G v hw K profiles z u).2 hu
    change K.insertion.view z (K.insertion.slotInsertion z u) = _ at h
    rwa [view_slotInsertion] at h

/-- The actual part of a proposed output is the literal Fock column
exactly when the installed part reads the original signed coefficient. -/
theorem view_eq_iff_part_eq (z : Slot) (out : x.H.E) :
    K.read.view z out = coef z ↔ K.read.part z out = literalColumn A key G v hw z := by
  calc
    _ ↔ K.read.view z (K.read.part z out) = coef z := by rw [view_part]
    _ ↔ _ := by
      rw [part_eq_slotInsertion]
      exact view_slot_eq_iff_column A key G v hw K profiles z _

/-- A proposed output obeys the stationary placement equation precisely
when it is focused and its actual canonical parts are the literal columns. -/
theorem places_iff_part_eq (out : x.H.E) :
    places G K.read v out ↔
      K.read.focus out = out ∧ ∀ z, K.read.part z out = literalColumn A key G v hw z := by
  rw [registeredStationaryPlaces_iff]
  exact and_congr_right fun _ => forall_congr' fun z => view_eq_iff_part_eq A key G v hw K profiles z out

/-- Any focused stationary output is the sum of the literal columns in the
original Hilbert space. -/
theorem literalColumns_sum_of_places {out : x.H.E} (h : places G K.read v out) :
    HasSum (literalColumn A key G v hw) out := by
  obtain ⟨hFocus, hPart⟩ := (places_iff_part_eq A key G v hw K profiles out).1 h
  have hs : HasSum (fun z => K.read.part z out) (K.read.focus out) := K.insertion.parts_sum out
  rw [hFocus] at hs
  exact hs.congr_fun fun z => (hPart z).symm

/-- The fixed-vector test on literal nonzero columns is sufficient for
existence. Zero columns require no physical comparison. -/
theorem exists_places_iff_part_fixed :
    (∃ out : x.H.E, places G K.read v out) ↔
      ∀ z, coef z ≠ 0 →
        K.read.part z (literalColumn A key G v hw z) = literalColumn A key G v hw z := by
  rw [registeredStationaryPlaces_exists_iff]
  have hSum := PhysicalOrderedFocusedRange.coefficient_summable A key G v
  constructor
  · intro h z _
    exact (coefficient_mem_range_iff_part A key G v hw K profiles z).1 (h.1 z)
  · intro h
    refine ⟨fun z => (coefficient_mem_range_iff_part A key G v hw K profiles z).2 ?_, hSum⟩
    by_cases hz : coef z = 0
    · rw [(literalColumn_eq_zero_iff A key G v hw z).2 hz, map_zero]
    · exact h z hz

/-- The support test retains both resident axes, the undated spent slots,
and the spent slots through the original cubic date cutoff. -/
theorem exists_places_iff_supported_parts :
    (∃ out : x.H.E, places G K.read v out) ↔
      ∀ z : Slot, (match z with
        | .resident _ m k => 0 < m ∧ k < dimension (A.table.atKey key).d m
        | .departed _ none => True
        | .departed _ (some t) => (t : ℝ) ≤ (r key.val.1) ^ 3) →
      K.read.part z (literalColumn A key G v hw z) = literalColumn A key G v hw z := by
  rw [exists_places_iff_part_fixed A key G v hw K profiles]
  constructor
  · intro h z _
    by_cases hz : coef z = 0
    · rw [(literalColumn_eq_zero_iff A key G v hw z).2 hz, map_zero]
    · exact h z hz
  · intro h z hz
    apply h z
    cases z with
    | resident i m k =>
      by_contra hInvalid
      exact hz (registeredStationaryCoefficient_resident_zero A key G v i m k hInvalid)
    | departed i d =>
      cases d with
      | none => trivial
      | some t =>
        by_contra hLate
        exact hz (registeredStationaryCoefficient_departed_zero A key G v i t (lt_of_not_ge hLate))

end Stationary

end QG.Scalar.Microscopic.PhysicalOrderedSlotRealization
