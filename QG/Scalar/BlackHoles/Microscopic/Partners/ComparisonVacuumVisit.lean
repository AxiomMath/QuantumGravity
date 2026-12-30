import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroTrace

/-! The literal finite chamber of the ordinary comparison gate. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Microscopic.ComparisonVacuum

open StationaryFirstZeroTrace (passedWord)
open private cavityWords_finite from QG.Scalar.BlackHoles.Microscopic.Residence.CavityCapacity
open private index_ge_of_mem from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryReached
open private ContactIndex contactCoefficient contactCoefficient_hasSum
  contactCoefficient_symmetric contactInclusion contactInclusion_total contactMatrixUnitary
  contactMatrixUnitary_single from QG.Scalar.BlackHoles.Microscopic.Partners.VisitContact
open private vacuum_valid from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates
open private slotWord_index_pos from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPhysicalDrain

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

private def bins (d : Mesh s) (M : ℕ) : Finset Bin :=
  d.list.product ((Finset.range (M + 1)).filter fun l => 0 < l)

private theorem bins_pos {M : ℕ} {b : Bin} (h : b ∈ bins d M) : 0 < b.2 :=
  (Finset.mem_filter.mp (Finset.mem_product.mp h).2).2

/-- All reached body rows at or below the opening level. -/
abbrev Row (d : Mesh s) (M : ℕ) :=
  Σ m : {m : Fin (M + 1) // m.val ∈ stationaryUsed d}, Fin (dimension d m.val.val)

instance (M : ℕ) : Fintype (Row d M) := inferInstanceAs (Fintype (Σ m :
  {m : Fin (M + 1) // m.val ∈ stationaryUsed d}, Fin (dimension d m.val.val)))

def level {M : ℕ} (a : Row d M) : ℕ := a.1.val.val

def row {M : ℕ} (a : Row d M) : Fin (dimension d (level a)) := a.2

/-- The finite alphabet contains every nonzero vacuum entry out of a reached row. -/
abbrev Edge (d : Mesh s) (M : ℕ) := Row d M × CavityWords (bins d M) M

instance (M : ℕ) : Fintype (Edge d M) :=
  let _ : Finite (CavityWords (bins d M) M) := cavityWords_finite (fun _ hi => bins_pos hi)
  let _ : Fintype (CavityWords (bins d M) M) := Fintype.ofFinite _
  inferInstanceAs (Fintype (Row d M × CavityWords (bins d M) M))

def word {M : ℕ} (e : Edge d M) : VisitSlotWord :=
  ⟨e.2.val, fun _ hi => bins_pos (e.2.property.1 hi)⟩

private def contactIndex {M : ℕ} (e : Edge d M) : ContactIndex d :=
  (⟨level e.1, row e.1⟩, word e)

private theorem contactIndex_injective (M : ℕ) : Function.Injective (contactIndex (d := d) (M := M)) := by
  rintro ⟨⟨⟨⟨m,hm⟩,hu⟩,j⟩,ν⟩ ⟨⟨⟨⟨n,hn⟩,hv⟩,k⟩,ω⟩ h
  have hl := congrArg (fun a : ContactIndex d => a.1.1) h
  change m = n at hl
  subst n
  have hj := congrArg (fun a : ContactIndex d => a.1.2.val) h
  change j.val = k.val at hj
  have hj' := Fin.ext hj
  subst k
  have he := congrArg (fun a : ContactIndex d => a.2.val) h
  exact Prod.ext rfl (Subtype.ext he)

private def address (e : ContactIndex d) : IdleLaw.Address := (e.1.1,e.1.2.val,e.2.val)

variable (G : StationaryContactData d) (A : Allocation d) (E : ExteriorFallbackMargins d)

abbrev gate := stationaryGatesWithExterior (F := F) G A E

/-- The actual complex vacuum-column entry, with no probabilistic averaging. -/
def coefficient {M : ℕ} (a : Row d M) (e : Edge d M) : ℂ :=
  (gate (F := F) G A E).C (address (contactIndex e)) (level a,(row a).val,0)

private theorem terminal_monopole {m : ℕ} {ν : IdleLaw.Word} (ht : terminal d m ν)
    {i : Bin} (hi : i ∈ ν.support) : i.1 = monopole := by
  by_contra h
  obtain ⟨_,a,b,_,rfl⟩ := ht
  apply Finsupp.mem_support_iff.mp hi
  simp only [Finsupp.finsetSum_apply,Finsupp.add_apply]
  apply Finset.sum_eq_zero
  intro j _
  have h₁ : (monopole,a j) ≠ i := fun he => h (congrArg Prod.fst he).symm
  have h₂ : (monopole,b j) ≠ i := fun he => h (congrArg Prod.fst he).symm
  simp [Finsupp.single_eq_of_ne h₁.symm,Finsupp.single_eq_of_ne h₂.symm]

private theorem reached_modes {m : ℕ} (hm : m ∈ stationaryUsed d)
    {ν : VisitSlotWord} (hc : 0 < transition (gate (F := F) G A E) m ν.val)
    {i : Bin} (hi : i ∈ ν.val.support) : i.1 ∈ d.list := by
  rcases hm with hm | hm | hm | hm
  · have hz := (stationaryTransition_charge hc).1
    have hp := (ν.property i hi).trans_le (index_ge_of_mem hi)
    omega
  · have hp := (stationaryTransition_ordinary (Or.inl hm) hc).2 hi
    have hlist : listed d m i := (A.bands m i).mp hp
    exact (by simpa only [ite_eq_left hm] using hlist.2 : i.1 ∈ d.list ∧ _).1
  · have hp := (stationaryTransition_ordinary (Or.inr hm) hc).2 hi
    have hlist : listed d m i := (A.bands m i).mp hp
    by_cases hh : main d m
    · exact (by simpa only [ite_eq_left hh] using hlist.2 : i.1 ∈ d.list ∧ _).1
    · have hmode : i.1 = monopole := (by
        simpa only [ite_eq_right hh] using hlist.2 : lowRange d m ∧ i.1 = monopole ∧ _).2.1
      exact hmode.symm ▸ d.allowed.1.1
  · have hν : ν.val ≠ 0 := Finsupp.support_nonempty_iff.mp ⟨i,hi⟩
    rw [terminal_monopole (stationaryTransition_terminal hm hc hν) hi]
    exact d.allowed.1.1

private theorem edge_support
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    {M : ℕ} (a : Row d M) (e : ContactIndex d)
    (hc : (gate (F := F) G A E).C (address e) (level a,(row a).val,0) ≠ 0) :
    e ∈ range (contactIndex (d := d) (M := M)) := by
  obtain ⟨⟨n,j⟩,ν⟩ := e
  obtain ⟨ht,hn⟩ := stationaryTransition_of_coefficient (row a) j hc
  have ha : level a ≤ M := Nat.le_of_lt_succ a.1.val.isLt
  change n = level a - index ν.val at hn
  have hu : n ∈ stationaryUsed d := by
    rw [hn]
    exact stationaryUsed_step G.spacing_pos G.total_pos.le hsep a.1.property ht
  have hnm : n ≤ M := hn.trans_le ((Nat.sub_le _ _).trans ha)
  have hc' := (stationaryTransition_charge ht).1.trans ha
  have hpart : part ν.val (bins d M) := by
    intro i hi
    apply Finset.mem_product.mpr
    refine ⟨reached_modes G A E a.1.property ht hi, Finset.mem_filter.mpr ⟨?_,ν.property i hi⟩⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((index_ge_of_mem hi).trans hc'))
  exact ⟨(⟨⟨⟨n,Nat.lt_succ_of_le hnm⟩,hu⟩,j⟩,
    ⟨ν.val,hpart,hc'⟩),rfl⟩

/-- A nonzero comparison amplitude preserves the literal rounded price. -/
theorem debit {M : ℕ} (a : Row d M) (e : Edge d M)
    (he : coefficient (F := F) G A E a e ≠ 0) :
    level e.1 + index (word e).val = level a :=
  ((gate (F := F) G A E).charge _ _ (vacuum_valid d (level a) (row a)) _ he).1

/-- At level zero every nonzero visit is the vacuum word. -/
theorem ground_word {M : ℕ} (a : Row d M) (e : Edge d M)
    (he : coefficient (F := F) G A E a e ≠ 0) (ha : level a = 0) :
    word e = visitVacuumWord := by
  by_contra h
  have hi := slotWord_index_pos (ν := word e) h
  have hd := debit G A E a e he
  omega

/-- Entering the zero level from a positive reached row is exactly the
terminal resonance. An ordinary visit cannot spend its whole level. -/
theorem terminal_of_ground {M : ℕ} (a : Row d M) (e : Edge d M)
    (he : coefficient (F := F) G A E a e ≠ 0) (ha : 0 < level a)
    (hz : level e.1 = 0) :
    boundary d (level a) ∧ terminal d (level a) (word e).val := by
  have ht : 0 < transition (gate (F := F) G A E) (level a) (word e).val :=
    (stationaryTransition_of_coefficient (row a) (row e.1) he).1
  have hd := debit G A E a e he
  have hu : level a ∈ stationaryUsed d := a.1.property
  have ho (h : main d (level a) ∨ lowRange d (level a)) : False := by
    have ho := (stationaryTransition_ordinary h ht).1
    omega
  rcases hu with h0 | hm | hl | hb
  · omega
  · exact (ho (Or.inl hm)).elim
  · exact (ho (Or.inr hl)).elim
  · refine ⟨hb,stationaryTransition_terminal hb ht ?_⟩
    intro hv
    simp only [hv,index,Finsupp.sum_zero_index,add_zero] at hd
    omega

/-- A nonempty word emitted from the terminal range immediately clears the body. -/
theorem ground_of_terminal_word {M : ℕ} (a : Row d M) (e : Edge d M)
    (he : coefficient (F := F) G A E a e ≠ 0) (ha : boundary d (level a))
    (hw : word e ≠ visitVacuumWord) : level e.1 = 0 := by
  have ht : 0 < transition (gate (F := F) G A E) (level a) (word e).val :=
    (stationaryTransition_of_coefficient (row a) (row e.1) he).1
  have hd := debit G A E a e he
  have hν : (word e).val ≠ 0 := fun hh => hw (Subtype.ext hh)
  have hlast := (stationaryTransition_terminal ha ht hν).1
  omega

section Fock

variable {c : Constants} (x : Realized c) (H : Harmonics)

private abbrev S := visitPhysicalSlot x H d G.spacing_pos
private abbrev U := visitStep x H d G.spacing_pos (gate (F := F) G A E)

private theorem column_hasSum (M : ℕ) (a : Row d M) (v : (S G x H).rem.E) :
    HasSum (fun e : ContactIndex d => (gate (F := F) G A E).C
      (address e) (level a,(row a).val,0) • contactInclusion (S G x H) e v)
      (visitContact (gate (F := F) G A E) (S G x H)
        (visitBody d x.H (level a) (row a) ((S G x H).V visitVacuumWord v))) := by
  let W := (contactInclusion_total (d := d) (S G x H)).linearIsometryEquiv
  let C := gate (F := F) G A E
  let U := contactMatrixUnitary (H := (S G x H).rem) (contactCoefficient C)
    (contactCoefficient_hasSum C) (contactCoefficient_symmetric C)
  let b : ContactIndex d := (⟨level a,row a⟩,visitVacuumWord)
  have hw (e : ContactIndex d) (z : (S G x H).rem.E) :
      W.symm (lp.single 2 e z) = contactInclusion (S G x H) e z :=
    (contactInclusion_total (d := d) (S G x H)).linearIsometryEquiv_symm_apply_single z
  change HasSum _ (W.symm (U (W (contactInclusion (S G x H) b v))))
  rw [← hw, W.apply_symm_apply]
  refine (W.symm.toLinearIsometry.toContinuousLinearMap.hasSum
    (lp.hasSum_single ENNReal.ofNat_ne_top (U (lp.single 2 b v)))).congr_fun ?_
  intro e
  change _ = W.symm (lp.single 2 e (U (lp.single 2 b v) e))
  rw [contactMatrixUnitary_single, hw, map_smul]
  rfl

/-- One exact comparison visit on a microscopic row and its fresh
vacuum slot. The sum includes the zero word with its original amplitude. -/
theorem step (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    {M : ℕ} (a : Row d M) (v : (S G x H).rem.E) :
    U (F := F) G A E x H (visitBody d x.H (level a) (row a) ((S G x H).V visitVacuumWord v)) =
      ∑ e : Edge d M, coefficient (F := F) G A E a e •
        visitBody d x.H (level e.1) (row e.1) (passedWord x H G.spacing_pos (word e) v) := by
  have hs := column_hasSum (F := F) G A E x H M a v
  have hs' := ((contactIndex_injective (d := d) M).hasSum_iff (fun e he => by
    rw [show (gate (F := F) G A E).C (address e) (level a,(row a).val,0) = 0 from
      not_not.mp (fun hc => he (edge_support G A E hsep a e hc)), zero_smul])).mpr hs
  have hsum := hs'.tsum_eq
  rw [tsum_fintype] at hsum
  change visitFreeLift d (visitFree d x) (visitContact (gate (F := F) G A E) (S G x H) _) = _
  rw [← hsum, map_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Function.comp_apply, map_smul]
  congr 1
  exact visitFreeLift_body d (visitFree d x) (level e.1) (row e.1) _

end Fock

end QG.Scalar.Microscopic.ComparisonVacuum
