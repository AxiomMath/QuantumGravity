import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerBodyEnergy
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitContact

/-! Realize a symmetric charged address matrix on the original slot
spectator and the augmented body Hilbert space. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Recognition
open scoped Classical InnerProductSpace ENNReal ComplexConjugate

namespace QG.Scalar.Microscopic

open private partnerBodyColumn from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerBodySum
open private contactMatrixUnitary contactMatrixUnitary_single from QG.Scalar.BlackHoles.Microscopic.Partners.VisitContact

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
variable {s : IdleLaw.Setting} {d : Mesh s} {g : Gates F d}
variable {μ : Measure Mat3} {D : PartnerFrame.Data s μ}

abbrev PartnerSlotIndex (d : Mesh s) (D : PartnerFrame.Data s μ) :=
  PartnerBodyIndex d D × PartnerWalk.Occupation

/-- The address retains the body level, the reflected row, the current
slot occupation and the carried partner label. -/
def partnerSlotAddress (i : PartnerSlotIndex d D) : PartnerWalk.Address d D :=
  ⟨⟨i.1.1, i.1.2.1, i.2⟩, i.1.2.2.val⟩

private def partnerSlotIndex (a : PartnerWalk.Address d D)
    (h : PartnerWalk.legal s a.level a.partner) : PartnerSlotIndex d D :=
  (⟨a.level, a.row, ⟨a.partner,h⟩⟩, a.word)

variable (Y : Walk x H g)

/-- Place the complete physical slot decomposition on a legal body row. -/
def partnerSlotColumn (i : PartnerSlotIndex d D) : Iso Y.slot.rem (partnerBodyHilbert x d D) :=
  (partnerBodyColumn x d D i.1).comp (Y.slot.V i.2)

private theorem partnerSlotColumn_address (a : PartnerWalk.Address d D)
    (h : PartnerWalk.legal s a.level a.partner) (v : Y.slot.rem.E) :
    PartnerWalk.atAddress Y (partnerBody x d D) a v =
      partnerSlotColumn Y (partnerSlotIndex a h) v := by
  simp only [PartnerWalk.atAddress, partnerBody, dite_eq_left h]
  rfl

private theorem partnerSlotColumn_orthogonal :
    OrthogonalFamily ℂ (fun _ : PartnerSlotIndex d D => Y.slot.rem.E) (partnerSlotColumn Y) := by
  intro i j h v u
  obtain ⟨⟨m,a,p,hp⟩,ν⟩ := i
  obtain ⟨⟨n,b,q,hq⟩,τ⟩ := j
  by_cases he : (m,a.val,p) = (n,b.val,q)
  · obtain ⟨rfl, hab, rfl⟩ := by simpa only [Prod.mk.injEq] using he
    have hb := Fin.ext hab
    subst b
    change ⟪partnerBodyColumn x d D ⟨m,a,⟨p,hp⟩⟩ (Y.slot.V ν v),
      partnerBodyColumn x d D ⟨m,a,⟨p,hp⟩⟩ (Y.slot.V τ u)⟫_ℂ = 0
    rw [LinearIsometry.inner_map_map]
    exact Y.slot.orthogonal ν τ (fun e => h (by subst τ; rfl)) v u
  · have hbody := partnerBody_separate x d D m n a b p q he (Y.slot.V ν v) (Y.slot.V τ u)
    simp only [partnerBody, dite_eq_left hp, dite_eq_left hq] at hbody
    exact hbody

private theorem partnerSlotColumn_hilbertSum :
    IsHilbertSum ℂ (fun _ : PartnerSlotIndex d D => Y.slot.rem.E) (partnerSlotColumn Y) := by
  refine IsHilbertSum.mk (partnerSlotColumn_orthogonal Y) ?_
  let Z := (⨆ i : PartnerSlotIndex d D,
    LinearMap.range (partnerSlotColumn Y i).toLinearMap).topologicalClosure
  change ⊤ ≤ Z
  have hbody (i : PartnerBodyIndex d D) (v : x.H.E) : partnerBodyColumn x d D i v ∈ Z := by
    let A := partnerBodyColumn x d D i
    have hspan : Submodule.span ℂ (⋃ ν, Set.range (Y.slot.V ν)) ≤ Z.comap A.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro w hw
      rcases Set.mem_iUnion.mp hw with ⟨ν, u, rfl⟩
      exact Submodule.le_topologicalClosure _
        (Submodule.mem_iSup_of_mem (i, ν) (LinearMap.mem_range_self _ u))
    apply closure_minimal hspan ((Submodule.isClosed_topologicalClosure _).preimage A.continuous)
    rw [Y.slot.total.closure_eq]
    trivial
  have hspan : Submodule.span ℂ (⋃ m, ⋃ j, ⋃ a, Set.range (partnerBody x d D m j a)) ≤ Z := by
    apply Submodule.span_le.mpr
    rintro v hv
    rcases Set.mem_iUnion.mp hv with ⟨m, hv⟩
    rcases Set.mem_iUnion.mp hv with ⟨j, hv⟩
    rcases Set.mem_iUnion.mp hv with ⟨a, w, rfl⟩
    by_cases ha : PartnerWalk.legal s m a
    · rw [partnerBody, dite_eq_left ha]
      exact hbody ⟨m,j,⟨a,ha⟩⟩ w
    · simp [partnerBody_invalid x d D m j a ha]
  intro v _
  apply closure_minimal hspan (Submodule.isClosed_topologicalClosure _)
  rw [(partnerBody_dense x d D).closure_eq]
  trivial

/-- Coordinate equivalence using all legal body rows and the complete
physical slot decomposition. -/
def partnerSlotCoordinates :
    (partnerBodyHilbert x d D).E ≃ₗᵢ[ℂ] lp (fun _ : PartnerSlotIndex d D => Y.slot.rem.E) 2 :=
  (partnerSlotColumn_hilbertSum Y).linearIsometryEquiv

theorem partnerSlotCoordinates_column (i : PartnerSlotIndex d D) (v : Y.slot.rem.E) :
    partnerSlotCoordinates Y (partnerSlotColumn Y i v) = lp.single 2 i v := by
  rw [← (partnerSlotColumn_hilbertSum Y).linearIsometryEquiv_symm_apply_single v]
  exact (partnerSlotCoordinates Y).apply_symm_apply _

/-- One symmetric matrix on the legal addresses, with orthonormal
columns and exact charge conservation. -/
structure PartnerContactMatrix (d : Mesh s) (D : PartnerFrame.Data s μ) where
  entry : PartnerWalk.Address d D → PartnerWalk.Address d D → ℂ
  symmetric : ∀ a b, entry a b = entry b a
  charge : ∀ a b, entry a b ≠ 0 → a.price = b.price
  columns : ∀ i j : PartnerSlotIndex d D, HasSum
    (fun k : PartnerSlotIndex d D =>
      conj (entry (partnerSlotAddress k) (partnerSlotAddress i)) *
        entry (partnerSlotAddress k) (partnerSlotAddress j)) (if i = j then 1 else 0)

variable (M : PartnerContactMatrix d D)

private def partnerMatrixUnitary :
    (lp (fun _ : PartnerSlotIndex d D => Y.slot.rem.E) 2) ≃ₗᵢ[ℂ]
      lp (fun _ : PartnerSlotIndex d D => Y.slot.rem.E) 2 :=
  contactMatrixUnitary (ι := PartnerSlotIndex d D) (H := Y.slot.rem) (fun i j => M.entry (partnerSlotAddress i) (partnerSlotAddress j))
    (fun i j => by
      by_cases h : i = j
      · simpa only [ite_eq_left h] using M.columns i j
      · simpa only [ite_eq_right h] using M.columns i j)
    (fun i j => M.symmetric (partnerSlotAddress i) (partnerSlotAddress j))

private theorem partnerMatrixUnitary_single (i j : PartnerSlotIndex d D) (v : Y.slot.rem.E) :
    partnerMatrixUnitary Y M (lp.single 2 j v) i =
      M.entry (partnerSlotAddress i) (partnerSlotAddress j) • v := by
  unfold partnerMatrixUnitary
  rw [contactMatrixUnitary_single]

/-- The full reversible contact, including every legal occupied slot
and the original unchanged spectator. -/
def partnerContactUnitary : Unitary (partnerBodyHilbert x d D) (partnerBodyHilbert x d D) :=
  ((partnerSlotCoordinates Y).trans (partnerMatrixUnitary Y M)).trans (partnerSlotCoordinates Y).symm

theorem partnerContactUnitary_column (i : PartnerSlotIndex d D) (v : Y.slot.rem.E) :
    HasSum (fun j : PartnerSlotIndex d D => M.entry (partnerSlotAddress j) (partnerSlotAddress i) •
      partnerSlotColumn Y j v) (partnerContactUnitary Y M (partnerSlotColumn Y i v)) := by
  rw [partnerContactUnitary]
  change HasSum _ ((partnerSlotCoordinates Y).symm
    (partnerMatrixUnitary Y M (partnerSlotCoordinates Y (partnerSlotColumn Y i v))))
  rw [partnerSlotCoordinates_column]
  have h := (partnerSlotCoordinates Y).symm.toLinearIsometry.toContinuousLinearMap.hasSum
    (lp.hasSum_single ENNReal.ofNat_ne_top (partnerMatrixUnitary Y M (lp.single 2 i v)))
  refine h.congr_fun fun j => ?_
  rw [partnerMatrixUnitary_single]
  change _ = (partnerSlotCoordinates Y).symm
    (lp.single 2 j (M.entry (partnerSlotAddress j) (partnerSlotAddress i) • v))
  rw [← partnerSlotCoordinates_column Y j, LinearIsometryEquiv.symm_apply_apply, map_smul]

private theorem partnerContactUnitary_inner (i j : PartnerSlotIndex d D) (v u : Y.slot.rem.E) :
    ⟪partnerSlotColumn Y i v, partnerContactUnitary Y M (partnerSlotColumn Y j u)⟫_ℂ =
      M.entry (partnerSlotAddress i) (partnerSlotAddress j) * ⟪v,u⟫_ℂ := by
  change ⟪partnerSlotColumn Y i v, (partnerSlotCoordinates Y).symm
    (partnerMatrixUnitary Y M (partnerSlotCoordinates Y (partnerSlotColumn Y j u)))⟫_ℂ = _
  rw [← (partnerSlotCoordinates Y).inner_map_map, LinearIsometryEquiv.apply_symm_apply,
    partnerSlotCoordinates_column, partnerSlotCoordinates_column, lp.inner_single_left]
  rw [partnerMatrixUnitary_single, inner_smul_right]

theorem partnerContactUnitary_matrix (a b : PartnerWalk.Address d D)
    (ha : PartnerWalk.legal s a.level a.partner) (hb : PartnerWalk.legal s b.level b.partner)
    (v u : Y.slot.rem.E) :
    ⟪PartnerWalk.atAddress Y (partnerBody x d D) a v,
      partnerContactUnitary Y M (PartnerWalk.atAddress Y (partnerBody x d D) b u)⟫_ℂ =
      M.entry a b * ⟪v,u⟫_ℂ := by
  rw [partnerSlotColumn_address Y a ha, partnerSlotColumn_address Y b hb,
    partnerContactUnitary_inner]
  cases a
  cases b
  rfl

theorem partnerContactUnitary_reverse (a b : PartnerWalk.Address d D)
    (ha : PartnerWalk.legal s a.level a.partner) (hb : PartnerWalk.legal s b.level b.partner)
    (v u : Y.slot.rem.E) :
    ⟪PartnerWalk.atAddress Y (partnerBody x d D) a v,
      (partnerContactUnitary Y M).symm (PartnerWalk.atAddress Y (partnerBody x d D) b u)⟫_ℂ =
      conj (M.entry a b) * ⟪v,u⟫_ℂ := by
  rw [← (partnerContactUnitary Y M).inner_map_map, LinearIsometryEquiv.apply_symm_apply,
    ← inner_conj_symm, partnerContactUnitary_matrix Y M b a hb ha, map_mul,
    inner_conj_symm, M.symmetric b a]

private theorem partnerSlotTotal :
    Total (fun z : PartnerSlotIndex d D × Y.slot.rem.E => partnerSlotColumn Y z.1 z.2) := by
  apply (totalSpan _).mpr
  intro v
  let E := partnerSlotCoordinates (D := D) Y
  have hx := E.symm.toLinearIsometry.toContinuousLinearMap.hasSum
    (lp.hasSum_single ENNReal.ofNat_ne_top (E v))
  have hx' : HasSum (fun i => partnerSlotColumn Y i (E v i)) v := by
    change HasSum (fun i => E.symm (lp.single 2 i (E v i))) (E.symm (E v)) at hx
    simpa only [← partnerSlotCoordinates_column Y, LinearIsometryEquiv.symm_apply_apply, E] using hx
  refine mem_closure_of_tendsto hx' (Eventually.of_forall fun f => Submodule.sum_mem _ fun i _ => ?_)
  exact Submodule.subset_span ⟨(i,E v i), rfl⟩

variable (energy : Spectrum (partnerBodyHilbert x d D))
variable (cut : ℝ → Set ℝ → Op Y.slot.rem)

/-- A grid event reduces to a cut of the shared spectator, translated
by the exact price of the occupied address. -/
def PartnerSpectatorCut : Prop :=
  ∀ i : PartnerSlotIndex d D, ∀ A, MeasurableSet A → ∀ v,
    energy.P A (partnerSlotColumn Y i v) =
      partnerSlotColumn Y i (cut (partnerSlotAddress i).price A v)

theorem partnerContact_commutes (hcut : PartnerSpectatorCut Y energy cut)
    {A : Set ℝ} (hA : MeasurableSet A) :
    Commute (unitaryOp (partnerContactUnitary Y M)) (energy.P A) := by
  apply onTotal (partnerSlotTotal (D := D) Y)
  rintro ⟨i, v⟩
  change partnerContactUnitary Y M (energy.P A (partnerSlotColumn Y i v)) =
    energy.P A (partnerContactUnitary Y M (partnerSlotColumn Y i v))
  rw [hcut i A hA v]
  apply (partnerContactUnitary_column Y M i (cut (partnerSlotAddress i).price A v)).unique
  refine ((energy.P A).hasSum (partnerContactUnitary_column Y M i v)).congr_fun ?_
  intro j
  rw [map_smul, hcut j A hA v]
  by_cases h : M.entry (partnerSlotAddress j) (partnerSlotAddress i) = 0
  · simp [h]
  · rw [M.charge _ _ h]

/-- Install the two directions, all physical slot matrix entries and
the exact augmented charge commutant on the same unitary. -/
def partnerContact (hcut : PartnerSpectatorCut Y energy cut) :
    PartnerWalk.Contact Y (partnerBody x d D) energy where
  map := partnerContactUnitary Y M
  coefficients := M.entry
  symmetric := M.symmetric
  charge := M.charge
  preservesEnergy := fun _ hA => partnerContact_commutes Y M energy cut hcut hA
  matrix := partnerContactUnitary_matrix Y M
  reverse := partnerContactUnitary_reverse Y M

end QG.Scalar.Microscopic
