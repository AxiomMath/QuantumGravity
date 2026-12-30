import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedSlotRealization

/-! Spectral and number cuts of the literal signed slot on the original Fock space. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalOrderedSlotSpectralSupport

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Boson
open QG.Canonical.BH.IdleLaw (Opening Feed Live)
open QG.Canonical.PolygonView
open QG.Scalar.Integration (PhysicalPolygonReadData registeredStationaryCoefficient)
open PhysicalOrderedFocusedRange (literalSector)
open PhysicalOrderedSlotRealization (literalColumn literalColumn_wave literalColumn_norm_sq
  part_eq_slotInsertion)
open PhysicalPolygonEmbedding
open PhysicalPolygonEmbeddingAssembly (ShiftedSupport)
open PhysicalPolygonOccupationScreen (Admitted hTag prefixMomenta scalarIndex ttIndex)
open PhysicalPolygonPackedColumn (branch)
open PhysicalPolygonRead (IsOccupied carrierCharge rowCharge jointCut jointCut_wave baseCharge
  coordinatesOnly)
open PhysicalPolygonResidualSupport (Windows)
open PhysicalStationaryOpening (Family)
open private coefficientHilbert sectionOf stationaryOrdered from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedFocusedRange
open private shiftedSectors_support support_occupied from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEmbeddingAssembly
open private clockCard_perm from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonBranchSupport
open private scalarIndex_isSome scalarIndex_true prefixClock_set from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonOccupationScreen
open private splitCoordinates prefixCoordinates splitTuple from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonReconstruction
open private orderedRow_pull from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCarrier
open private selectedWave_zero from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonSlotGram
open private carrierCharge_perm from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRead

set_option autoImplicit false
set_option maxHeartbeats 1200000

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {radius : Radius} {cal : Body.Calibration radius}
  (A : Family B) (key : Live B) (G : Feed cal (A.table.atKey key))
  (v : x.H.E) (hw : Windows key.val G.bodies.C)

include hw in
private theorem branch_support (z : Slot) (odd : Bool) (N : ℕ) :
    let P := A.table.atKey key
    ∀ᵐ p : Shell N ∂volume, ∀ σ,
      shiftedSectors (branch P.polygonChart (PhysicalPolygonJointWave.selectedRealized x)
        z (sectionOf P) odd (registeredStationaryCoefficient A key G z v)) N p σ ≠ 0 →
      ShiftedSupport (16 + scalarCount odd) (Admitted P.polygonChart c odd) p σ :=
  shiftedSectors_support (fun n => stationaryOrdered A key G v hw z odd n) N

/-- Every nonzero Fock sample comes from one of the two ordered physical
prefixes, up to permutation of the original particles. -/
theorem literalColumn_support (z : Slot) (N : ℕ) :
    ∀ᵐ p : Shell N ∂volume, ∀ σ, x.F.wave N (literalColumn A key G v hw z) p σ ≠ 0 →
      ∃ odd, ShiftedSupport (16 + scalarCount odd)
        (Admitted (A.table.atKey key).polygonChart c odd) p σ := by
  let P := A.table.atKey key
  let X := PhysicalPolygonJointWave.selectedRealized x
  let u := registeredStationaryCoefficient A key G z v
  filter_upwards [literalColumn_wave A key G v hw z N, branch_support A key G v hw z false N,
    branch_support A key G v hw z true N] with p hp he ho σ hn
  have h := congrFun hp σ
  change x.F.wave N (literalColumn A key G v hw z) p σ =
    shiftedSectors (branch P.polygonChart X z (sectionOf P) false u) N p σ +
    shiftedSectors (branch P.polygonChart X z (sectionOf P) true u) N p σ at h
  rw [h] at hn
  by_cases he0 : shiftedSectors (branch P.polygonChart X z (sectionOf P) false u) N p σ = 0
  · exact ⟨true, ho σ (fun ht0 => hn (by rw [he0, ht0, add_zero]))⟩
  · exact ⟨false, he σ he0⟩

/-- The recoil and occupation windows place the whole literal signed column
in the occupied symmetric Fock carrier. -/
theorem literalColumn_occupied (z : Slot) :
    IsOccupied (A.table.atKey key).polygonChart (literalColumn A key G v hw z) := by
  intro N
  filter_upwards [literalColumn_support A key G v hw z N] with p hp σ hv
  obtain ⟨odd, ho⟩ := hp σ hv
  exact support_occupied (PhysicalPolygonOccupationScreen.occupied
    (A.table.atKey key).polygonChart c odd) ho

/-- The canonical detector's clock-count condition at the opening radius
holds on every nonzero sample of the literal column. -/
theorem literalColumn_goodClock (z : Slot) (N : ℕ) :
    ∀ᵐ p : Shell N ∂volume, ∀ σ, x.F.wave N (literalColumn A key G v hw z) p σ ≠ 0 →
      goodClock c (r key.val.1) p σ := by
  filter_upwards [literalColumn_occupied A key G v hw z N] with p hp σ hv
  obtain ⟨i, l, a, _, hLeg, hScalar, hIndices⟩ := hp σ hv
  let I := clockParticles c (r key.val.1) p σ
  have scalar (k : Fin N) (hk : l = some k) : σ k = sc := by
    subst l
    exact hScalar.1
  have idx (k : Fin N) : k ∈ I ↔ k ∈ range i ∨ l = some k :=
    Set.ext_iff.mp hIndices k
  have hTT : I.filter (fun k => σ k ≠ sc) = Finset.univ.map i := by
    ext k
    rw [Finset.mem_filter, idx, Finset.mem_map]
    constructor
    · rintro ⟨⟨j, rfl⟩ | hl, hSpin⟩
      · exact ⟨j, Finset.mem_univ _, rfl⟩
      · exact (hSpin (scalar k hl)).elim
    · rintro ⟨j, _, rfl⟩
      exact ⟨Or.inl ⟨j, rfl⟩, (hLeg j).1⟩
  have hScalarIndex (k : Fin N) (hk : k ∈ I.filter fun k => σ k = sc) : l = some k := by
    obtain ⟨hi, hSpin⟩ := Finset.mem_filter.mp hk
    rcases (idx k).1 hi with ⟨j, rfl⟩ | h
    · exact ((hLeg j).1 hSpin).elim
    · exact h
  change (I.filter fun k => σ k ≠ sc).card = 16 ∧ (I.filter fun k => σ k = sc).card ≤ 1
  refine ⟨by rw [hTT, Finset.card_map, Finset.card_univ, Fintype.card_fin], ?_⟩
  exact Finset.card_le_one_iff.mpr fun hk hk' =>
    Option.some.inj ((hScalarIndex _ hk).symm.trans (hScalarIndex _ hk'))

/-- The Fock number is at least sixteen. The selected clock count is sixteen
or seventeen, with the same scalar bit as the admitted ordered prefix. -/
theorem literalColumn_clockCount (z : Slot) (N : ℕ) :
    ∀ᵐ p : Shell N ∂volume, ∀ σ, x.F.wave N (literalColumn A key G v hw z) p σ ≠ 0 →
      ∃ (odd : Bool) (n : ℕ), N = 16 + scalarCount odd + n ∧
        (clockParticles c (r key.val.1) p σ).card = 16 + scalarCount odd := by
  filter_upwards [literalColumn_support A key G v hw z N] with p hp σ hv
  obtain ⟨odd, n, e, π, hπ⟩ := hp σ hv
  subst N
  refine ⟨odd, n, rfl, ?_⟩
  rw [← clockCard_perm c (r key.val.1) p σ π]
  exact hTag (A.table.atKey key).polygonChart c odd n hπ

theorem literalColumn_number_floor (z : Slot) :
    x.F.number.P (Ici (16 : ℝ)) (literalColumn A key G v hw z) = literalColumn A key G v hw z := by
  let u := literalColumn A key G v hw z
  apply QG.Scalar.Scattering.wave_extensionality x.F
  intro N
  filter_upwards [x.F.count (Ici (16 : ℝ)) measurableSet_Ici N u,
    literalColumn_clockCount A key G v hw z N] with p hN hp
  change x.F.wave N (x.F.number.P (Ici (16 : ℝ)) u) p = x.F.wave N u p
  rw [hN]
  by_cases h : (N : ℝ) ∈ Ici (16 : ℝ)
  · simp only [h, ite_true]
  · have hz : x.F.wave N u p = 0 := by
      funext σ
      by_contra he
      obtain ⟨odd, n, hCount, _⟩ := hp σ he
      exact h (show (16 : ℝ) ≤ N by exact_mod_cast (show 16 ≤ N by omega))
    simp [h, hz]

/-- The chart's physical energy and momentum windows for the true clock
charge, including its scalar leg when present. -/
def clockWindow (s : QG.ScalarModel.BH.IdleLaw.Setting) : Set Four :=
  Icc (reserve s / 2) (2 * reserve s) ×ˢ {p : Space3 | ‖p‖ ≤ r s.1 ^ (3 / 4 : ℝ)}

theorem clockWindow_measurable (s : QG.ScalarModel.BH.IdleLaw.Setting) : MeasurableSet (clockWindow s) :=
  measurableSet_Icc.prod (measurableSet_le continuous_norm.measurable measurable_const)

theorem literalColumn_clockWindow (z : Slot) (N : ℕ) :
    ∀ᵐ p : Shell N ∂volume, ∀ σ, x.F.wave N (literalColumn A key G v hw z) p σ ≠ 0 →
      carrierCharge (c := c) (s := key.val) p σ ∈ clockWindow key.val := by
  filter_upwards [literalColumn_occupied A key G v hw z N] with p hp σ hv
  obtain ⟨i, l, a, hDom, hLeg, hScalar, hIndices⟩ := hp σ hv
  rw [PhysicalPolygonRead.chart_charge_of_indices (A.table.atKey key).polygonChart
    i l hDom hLeg (by cases l <;> exact hScalar) hIndices]
  exact ⟨((A.table.atKey key).polygonChart.regular _ a hDom).2.1,
    ((A.table.atKey key).polygonChart.regular _ a hDom).2.2.1⟩

/-- The exact joint clock projection fixes the literal column for every
measurable event containing the entire physical chart window. -/
theorem literalColumn_jointCut_of_window (z : Slot) {S : Set Four} (hS : MeasurableSet S)
    (hWindow : clockWindow key.val ⊆ S) :
    jointCut (x := x) (s := key.val) hS (literalColumn A key G v hw z) =
      literalColumn A key G v hw z := by
  apply QG.Scalar.Scattering.wave_extensionality x.F
  intro N
  filter_upwards [jointCut_wave (s := key.val) hS N (literalColumn A key G v hw z),
    literalColumn_clockWindow A key G v hw z N] with p hp hwave
  funext σ
  rw [hp]
  by_cases h : carrierCharge (c := c) (s := key.val) p σ ∈ S
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    exact (not_ne_iff.mp fun hz => h (hWindow (hwave σ hz))).symm

/-- With the chart window inside the apparatus charge window, the apparatus
detector requires the total number and energy caps and equality of the two
actual clock-particle sets. The clock-count and charge clauses then follow. -/
theorem literalColumn_detector_iff (z : Slot) (R : ℝ)
    (hWindow : clockWindow key.val ⊆ Icc (0 : ℝ) (R ^ 5) ×ˢ {p : Space3 | ‖p‖ ≤ R ^ 5}) :
    QG.Canonical.BH.IdleLaw.detector R key (literalColumn A key G v hw z) ↔
      ∀ N, ∀ᵐ p : Shell N ∂volume, ∀ σ,
        x.F.wave N (literalColumn A key G v hw z) p σ ≠ 0 →
          (N : ℝ) ≤ R ^ 5 ∧ Body.energy c p ≤ R ^ 5 ∧
          clockParticles c R p σ = clockParticles c (r key.val.1) p σ := by
  constructor
  · intro hd N
    filter_upwards [hd N] with p hp σ h
    obtain ⟨hN, hE, _, hClock, _, _⟩ := hp σ h
    exact ⟨hN, hE, hClock⟩
  · intro hRest N
    filter_upwards [hRest N, literalColumn_goodClock A key G v hw z N,
      literalColumn_clockWindow A key G v hw z N] with p hp hg hW σ h
    obtain ⟨hN, hE, hClock⟩ := hp σ h
    have hGood : goodClock c R p σ := by unfold goodClock; rw [hClock]; exact hg σ h
    have hCharge := hWindow (hW σ h)
    change carrierE c (r key.val.1) p σ ∈ Icc (0 : ℝ) (R ^ 5) ∧
      ‖carrierP c (r key.val.1) p σ‖ ≤ R ^ 5 at hCharge
    have hCE : carrierE c R p σ = carrierE c (r key.val.1) p σ := by unfold carrierE; rw [hClock]
    have hCP : carrierP c R p σ = carrierP c (r key.val.1) p σ := by unfold carrierP; rw [hClock]
    rw [← hCE, ← hCP] at hCharge
    exact ⟨hN, hE, hGood, hClock, hCharge.1, hCharge.2⟩

private theorem ordered_charge {s : QG.ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3}
    {shape : Shape41 → Order} (C : Chart s μ shape) (odd : Bool) (n : ℕ)
    {p : Shell (16 + scalarCount odd + n)} {σ : Spins (16 + scalarCount odd + n)}
    (h : Admitted C c odd n p σ) :
    carrierCharge (c := c) (s := s) p σ = rowCharge (orderedRow C c odd n p).1 := by
  obtain ⟨a, ha, he⟩ := h.image
  have hPrefix : (splitCoordinates c odd n p).1 = prefixMomenta c odd n p := by
    cases odd <;> rfl
  have hRead : (orderedRow C c odd n p).1 = a := by
    change C.read odd (splitCoordinates c odd n p).1 = a
    rw [hPrefix, ← he, C.recovers ha]
  rw [hRead]
  refine PhysicalPolygonRead.chart_charge_of_indices C (ttIndex odd n) (scalarIndex odd n)
    (by simpa only [scalarIndex_isSome] using ha)
    (fun i => ⟨h.tt i, (congrFun (congrArg Prod.fst he) i).symm⟩) ?_ ?_
  · cases odd
    · change a.scalar = 0
      exact congrArg Prod.snd he
    · exact ⟨h.scalar _ (scalarIndex_true n), (congrArg Prod.snd he).symm⟩
  · rw [h.clock, prefixClock_set]

private theorem branch_charge_shifted {s : QG.ScalarModel.BH.IdleLaw.Setting} {S : Set Four}
    {d : ℕ} {f₀ : (n : ℕ) → Sector (d+n)}
    (hf : ∀ n, ∀ᵐ p ∂volume, ∀ σ,
      f₀ n p σ ≠ 0 → carrierCharge (c := c) (s := s) p σ ∈ S) (N : ℕ) :
    ∀ᵐ p ∂volume, ∀ σ, shiftedSectors f₀ N p σ ≠ 0 →
      carrierCharge (c := c) (s := s) p σ ∈ S := by
  unfold shiftedSectors
  by_cases hd : d ≤ N
  · rw [dite_eq_left hd]
    have transport (m N : ℕ) (e : m = N) (u : Sector m)
        (hu : ∀ᵐ p ∂volume, ∀ σ, u p σ ≠ 0 → carrierCharge (c := c) (s := s) p σ ∈ S) :
        ∀ᵐ p ∂volume, ∀ σ, (cast (congrArg Sector e) u) p σ ≠ 0 →
          carrierCharge (c := c) (s := s) p σ ∈ S := by
      subst N
      exact hu
    exact transport _ _ (Nat.add_sub_of_le hd) _ (hf (N-d))
  · simp [hd]

section RowSupport

local notation "coef" => (fun z => registeredStationaryCoefficient A key G z v)

include hw in
private theorem branch_charge_of_row_support (z : Slot) {S : Set Four}
    (hRow : ∀ᵐ q ∂QG.Canonical.BH.IdleLaw.polygonMeasure (A.table.atKey key).frame.μ,
      coef z q ≠ 0 → baseCharge q ∈ S) (odd : Bool) (n : ℕ) :
    let P := A.table.atKey key
    ∀ᵐ p : Shell (16 + scalarCount odd + n) ∂volume, ∀ σ,
      branch P.polygonChart (PhysicalPolygonJointWave.selectedRealized x)
        z (sectionOf P) odd (coef z) n p σ ≠ 0 →
      carrierCharge (c := c) (s := key.val) p σ ∈ S := by
  let P := A.table.atKey key
  let C := P.polygonChart
  let X := PhysicalPolygonJointWave.selectedRealized x
  let raw : Sector (16 + scalarCount odd + n) := fun p σ =>
    orderedRaw C c odd n (polygonCoefficient C c odd n (x := X) z (coef z) σ) p
  have support : ∀ᵐ p ∂volume, ∀ σ, raw p σ ≠ 0 →
      carrierCharge (c := c) (s := key.val) p σ ∈ S := by
    have hRows := (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure (Shell n)))).ae hRow
    have hPull := orderedRow_pull (P := P) odd n
      (QG.Scalar.Integration.registeredStationaryJacobian_measurable A key odd) hRows
    filter_upwards [hPull, (stationaryOrdered A key G v hw z odd n).support] with p hp ha σ hn
    have hi : p ∈ orderedImage C c odd n := by
      by_contra hOutside
      exact hn (by simp [raw, orderedRaw, hOutside])
    have hNonzero : coef z (coordinatesOnly (orderedRow C c odd n p).1) ≠ 0 := by
      intro hz
      apply hn
      have hZero (q : Shell n) (j : Spins n) : X.F.wave n 0 q j = 0 := selectedWave_zero n q j
      let b := orderedRow C c odd n p
      have hCoef : polygonCoefficient C c odd n (x := X) z (coef z) σ b = 0 := by
        unfold polygonCoefficient
        split
        · apply Finset.sum_eq_zero
          intro j _
          split
          · rw [show coef z (coordinatesOnly b.1) = 0 from hz]
            exact mul_eq_zero.mpr (Or.inr (hZero b.2 j.2))
          · rfl
        · rfl
      change orderedRaw C c odd n (polygonCoefficient C c odd n (x := X) z (coef z) σ) p = 0
      rw [orderedRaw, ite_eq_left hi]
      exact mul_eq_zero.mpr (Or.inr hCoef)
    have hc := (hp hi).2 hNonzero
    rw [ordered_charge C odd n (ha σ hn)]
    exact hc
  have hPerm := ae_all_iff.mpr (fun π : Equiv.Perm (Fin (16 + scalarCount odd + n)) =>
    (QG.Boson.shell_perm_preserving π).quasiMeasurePreserving.ae support)
  filter_upwards [hPerm] with p hp σ hBranch
  change symmetricCarrier raw p σ ≠ 0 at hBranch
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin (16 + scalarCount odd + n)), raw (p ∘ π) (σ ∘ π) ≠ 0 := by
    by_contra hzero
    push Not at hzero
    exact hBranch (by simp [symmetricCarrier, symmetrize, hzero])
  rw [← carrierCharge_perm π p σ]
  exact hp π (σ ∘ π) hπ

/-- Any measurable charge event supporting the original signed coefficient
fixes its literal Fock column, even when narrower than the chart window. -/
theorem literalColumn_jointCut_of_row_support (z : Slot) {S : Set Four} (hS : MeasurableSet S)
    (hRow : ∀ᵐ q ∂QG.Canonical.BH.IdleLaw.polygonMeasure (A.table.atKey key).frame.μ,
      coef z q ≠ 0 → baseCharge q ∈ S) :
    jointCut (x := x) (s := key.val) hS (literalColumn A key G v hw z) =
      literalColumn A key G v hw z := by
  let P := A.table.atKey key
  let X := PhysicalPolygonJointWave.selectedRealized x
  let u := literalColumn A key G v hw z
  apply QG.Scalar.Scattering.wave_extensionality x.F
  intro N
  have hs (odd : Bool) := branch_charge_shifted (f₀ := branch P.polygonChart X z (sectionOf P) odd (coef z))
    (branch_charge_of_row_support A key G v hw z hRow odd) N
  filter_upwards [literalColumn_wave A key G v hw z N, jointCut_wave (s := key.val) hS N u,
    hs false, hs true] with p hwave hcut he ho
  funext σ
  change x.F.wave N (jointCut (s := key.val) hS u) p σ = x.F.wave N u p σ
  rw [hcut]
  by_cases h : carrierCharge (c := c) (s := key.val) p σ ∈ S
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    have he0 := not_ne_iff.mp fun hn => h (he σ hn)
    have ho0 := not_ne_iff.mp fun hn => h (ho σ hn)
    have hWave := congrFun hwave σ
    change x.F.wave N u p σ =
      shiftedSectors (branch P.polygonChart X z (sectionOf P) false (coef z)) N p σ +
      shiftedSectors (branch P.polygonChart X z (sectionOf P) true (coef z)) N p σ at hWave
    rw [hWave, he0, ho0, add_zero]

end RowSupport

section InstalledSlot

variable (K : PhysicalPolygonReadData (A.table.atKey key))

/-- The exact read norm is the norm retained by the canonical slot projection,
for any vector in the original Fock Hilbert space. -/
theorem read_norm_eq_part_norm (z : Slot) (u : x.H.E) :
    ‖K.read.view z u‖ = ‖K.read.part z u‖ := by
  rw [part_eq_slotInsertion]
  change ‖K.insertion.read z ((K.insertion.put.toContinuousLinearMap.adjoint u) z)‖ =
    ‖K.insertion.slotInsertion z ((K.insertion.put.toContinuousLinearMap.adjoint u) z)‖
  rw [(K.insertion.read z).norm_map, (K.insertion.slotInsertion z).norm_map]

/-- After the independent physical cuts, the remaining error is exactly
the squared norm lost by the actual installed slot read. -/
theorem literalColumn_slot_defect_sq (z : Slot) :
    ‖literalColumn A key G v hw z - K.read.part z (literalColumn A key G v hw z)‖ ^ 2 =
      ‖registeredStationaryCoefficient A key G z v‖ ^ 2 -
        ‖K.read.view z (literalColumn A key G v hw z)‖ ^ 2 := by
  let u := literalColumn A key G v hw z
  let T := K.insertion.slotInsertion z
  let a := T.toContinuousLinearMap.adjoint u
  have hPart : K.read.part z u = T a := rfl
  have hl : T.toContinuousLinearMap.adjoint (T a) = a :=
    DFunLike.congr_fun T.adjoint_comp_self a
  have ha : T.toContinuousLinearMap.adjoint (u - T a) = 0 := by
    rw [map_sub, hl, show T.toContinuousLinearMap.adjoint u = a from rfl, sub_self]
  have horth : ⟪u - T a, T a⟫_ℂ = 0 := by
    change ⟪u - T a, T.toContinuousLinearMap a⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_left T.toContinuousLinearMap a (u - T a), ha,
      inner_zero_left]
  have hnorm := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [sub_add_cancel] at hnorm
  change ‖u - K.read.part z u‖ ^ 2 =
    ‖registeredStationaryCoefficient A key G z v‖ ^ 2 - ‖K.read.view z u‖ ^ 2
  rw [read_norm_eq_part_norm A key K, hPart, ← literalColumn_norm_sq A key G v hw z]
  exact (eq_sub_iff_add_eq).2 (by simpa only [pow_two] using hnorm.symm)

/-- Vanishing of the remaining slot defect is equivalent to exact norm
preservation by the installed read. This compares the same literal column. -/
theorem literalColumn_fixed_iff_read_norm (z : Slot) :
    K.read.part z (literalColumn A key G v hw z) = literalColumn A key G v hw z ↔
      ‖K.read.view z (literalColumn A key G v hw z)‖ =
        ‖registeredStationaryCoefficient A key G z v‖ := by
  let u := literalColumn A key G v hw z
  change K.read.part z u = u ↔ ‖K.read.view z u‖ = ‖registeredStationaryCoefficient A key G z v‖
  have hDefect := literalColumn_slot_defect_sq A key G v hw K z
  change ‖u - K.read.part z u‖ ^ 2 =
    ‖registeredStationaryCoefficient A key G z v‖ ^ 2 - ‖K.read.view z u‖ ^ 2 at hDefect
  constructor
  · intro h
    rw [h, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hDefect
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_eq_zero.mp hDefect.symm).symm
  · intro h
    rw [h, sub_self, pow_eq_zero_iff (by decide : 2 ≠ 0), norm_eq_zero, sub_eq_zero]
      at hDefect
    exact hDefect.symm

end InstalledSlot

end QG.Scalar.Microscopic.PhysicalOrderedSlotSpectralSupport
