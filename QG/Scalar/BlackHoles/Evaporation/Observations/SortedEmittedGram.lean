import QG.Scalar.BlackHoles.Evaporation.Observations.SortedOldOccupation
import QG.Scalar.BlackHoles.Evaporation.Observations.PartnerCountRead

/-! The physical emitted Gram matrix for the padded terminal tape. -/

noncomputable section

open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.RecordTape
open QG.ScalarModel.BH.IdleLaw (index)
open QG.Canonical QG.Canonical.BH.IdleLaw QG.Recognition

namespace QG.Scalar.Evaporation.SortedEmittedGram

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} {R : ℝ}
  {T : Table B} {P : Tape} {settings : Finset (Live B)}
  {lastOld : Fin P.n} {release : Live B → ℕ → Fin P.n}
  (L : PaddedSort.Layout T R P settings lastOld release)

private abbrev OpeningRecord (s : Live B) :=
  QG.Canonical.BH.IdleLaw.Record (s := s) (T.atKey s)

private structure AcceptedHistory (s : Live B) (a : P.String) where
  record : OpeningRecord (T := T) s
  word_eq : ∀ k, record.emitted k =
    if k < (T.atKey s).noSlots then (L.symbol s a k).1 else 0
  separated : PartnerHistory.Separated (T.atKey s).ports (T.atKey s).noSlots record.emitted
  slot : ℕ
  slot_lt : slot < (T.atKey s).noSlots
  crossing : PartnerWalk.crossing s.val (record.m slot) (record.m (slot + 1))
  row : (T.atKey s).partnerFrame.Index
  label : (L.symbol s a slot).2 = some (L.encode s row)
  unlabeled : ∀ k < (T.atKey s).noSlots, k ≠ slot → (L.symbol s a k).2 = none

private def acceptedHistory (s : Live B) (a : P.String) (ha : L.accepts s a) :
    AcceptedHistory L s a := Classical.choice (show Nonempty (AcceptedHistory L s a) from by
  obtain ⟨_, _, _, hsep, ⟨b, hb, j, hj⟩, m, hm0, hmN, hstep⟩ := ha
  let M := T.atKey s
  change m M.noSlots = 0 at hmN
  let u : OpeningRecord (T := T) s := {
    emitted k := if k < M.noSlots then (L.symbol s a k).1 else 0
    m k := m (min k M.noSlots)
    initial := by simpa only [Nat.zero_min] using hm0
    down k := by
      by_cases hk : k < M.noSlots
      · simpa only [ite_eq_left hk, min_eq_left hk.le, min_eq_left (Nat.succ_le_of_lt hk)] using
          (hstep k hk).2.1
      · have hN : M.noSlots ≤ k := Nat.le_of_not_gt hk
        simp [hk, min_eq_right hN, min_eq_right (hN.trans (Nat.le_succ k)), hmN, index]
    finish := by
      change m (min M.noSlots M.noSlots) = 0
      rwa [min_self]
    allowed k hmk := by
      by_cases hk : k < M.noSlots
      · simpa only [ite_eq_left hk, min_eq_left hk.le] using
          (hstep k hk).2.2.1 (by simpa only [min_eq_left hk.le] using hmk)
      · have hN : M.noSlots ≤ k := Nat.le_of_not_gt hk
        simp [min_eq_right hN, hmN] at hmk }
  have hsep' : PartnerHistory.Separated M.ports M.noSlots u.emitted := by
    intro k hk
    simpa only [u, ite_eq_left hk] using hsep k hk
  have hlabel (k : ℕ) (hk : k < M.noSlots) :
      (L.symbol s a k).2.isSome ↔ PartnerWalk.crossing s.val (u.m k) (u.m (k + 1)) := by
    simpa only [u, min_eq_left hk.le, min_eq_left (Nat.succ_le_of_lt hk), PartnerWalk.crossing] using
      (hstep k hk).2.2.2
  have hbCross := (hlabel b hb).mp (by simp [hj])
  refine ⟨⟨u, fun _ => rfl, hsep', b, hb, hbCross, j, hj, ?_⟩⟩
  intro k hk hne
  cases he : (L.symbol s a k).2 with
  | none => rfl
  | some i =>
    have hkCross := (hlabel k hk).mp (by simp [he])
    exact (hne ((record_partner_firstCrossing T s u).unique ⟨hk, hkCross⟩ ⟨hb, hbCross⟩)).elim)

private theorem coherentTotal : Total (fun v : {v : Amp // Amplitude v} => x.F.expVec v.val) := by
  rw [totalSpan]
  apply x.F.total.mono
  apply Submodule.span_mono
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨⟨v, hv⟩, rfl⟩

private theorem history_vector_eq_of_prefix (s : Live B) {u v : ℕ → QG.ScalarModel.BH.IdleLaw.Word}
    (hu : PartnerHistory.Separated (T.atKey s).ports (T.atKey s).noSlots u)
    (hv : PartnerHistory.Separated (T.atKey s).ports (T.atKey s).noSlots v)
    (h : ∀ k < (T.atKey s).noSlots, u k = v k) {b : ℕ} (hb : b < (T.atKey s).noSlots)
    (j : (T.atKey s).partnerFrame.Index) :
    (T.atKey s).history.vector (T.atKey s).noSlots u b j =
      (T.atKey s).history.vector (T.atKey s).noSlots v b j := by
  let M := T.atKey s
  apply eqByTotal (coherentTotal (x := x))
  rintro ⟨g, hg⟩
  change ⟪x.F.expVec g, M.history.vector M.noSlots u b j⟫_ℂ =
    ⟪x.F.expVec g, M.history.vector M.noSlots v b j⟫_ℂ
  rw [M.history.product _ _ hu _ hb j g hg, M.history.product _ _ hv _ hb j g hg]
  congr 1
  rw [M.history.ordinaryExpansion _ _ hu g hg, M.history.ordinaryExpansion _ _ hv g hg]
  unfold PartnerHistory.ordinaryOverlap
  apply Finset.prod_congr rfl
  intro k hk
  rw [h k (Finset.mem_range.mp hk)]

private theorem emitted_eq_history {s : Live B} {a : P.String} (ha : L.accepts s a)
    (A : AcceptedHistory L s a) :
    L.emitted s a = (T.atKey s).history.vector (T.atKey s).noSlots A.record.emitted A.slot A.row := by
  have hsum : L.emitted s a = (T.atKey s).history.vector (T.atKey s).noSlots
      (fun k => (L.symbol s a k).1) A.slot A.row := by
    unfold PaddedSort.Layout.emitted
    dsimp only
    rw [Finset.sum_eq_single A.slot]
    · rw [Finset.sum_eq_single A.row]
      · rw [ite_eq_left A.label]
      · intro i _ hne
        rw [ite_eq_right]
        rw [A.label]
        exact fun hi => hne ((L.encode s).injective (Option.some.inj hi)).symm
      · simp
    · intro k hk hne
      simp [A.unlabeled k (Finset.mem_range.mp hk) hne]
    · exact fun h => (h (Finset.mem_range.mpr A.slot_lt)).elim
  refine hsum.trans (history_vector_eq_of_prefix s ha.2.2.2.1 A.separated ?_ A.slot_lt A.row)
  intro k hk
  rw [A.word_eq, ite_eq_left hk]

private theorem history_vector_inner_of_ne (s : Live B)
    (u v : OpeningRecord (T := T) s)
    (hu : PartnerHistory.Separated (T.atKey s).ports (T.atKey s).noSlots u.emitted)
    (hv : PartnerHistory.Separated (T.atKey s).ports (T.atKey s).noSlots v.emitted)
    {a b k : ℕ} (ha : a < (T.atKey s).noSlots) (hb : b < (T.atKey s).noSlots)
    (hk : k < (T.atKey s).noSlots) (hne : u.emitted k ≠ v.emitted k)
    (i j : (T.atKey s).partnerFrame.Index) :
    ⟪(T.atKey s).history.vector (T.atKey s).noSlots u.emitted a i,
      (T.atKey s).history.vector (T.atKey s).noSlots v.emitted b j⟫_ℂ = 0 := by
  let M := T.atKey s
  let U := M.history.vector M.noSlots u.emitted a i
  let V := M.history.vector M.noSlots v.emitted b j
  let Q := partnerCountProjection M.history M.noSlots u.emitted a
  let Q' := partnerCountProjection M.history M.noSlots v.emitted b
  have hQ := partnerCountProjection_spec M.history M.noSlots u.emitted a
  have hQ' := partnerCountProjection_spec M.history M.noSlots v.emitted b
  have hU : Q U = U := M.history.countIncludes hQ i
  have hV : Q' V = V := M.history.countIncludes hQ' j
  have hzero : Q V = 0 := by
    rw [← hV]
    have hz := DFunLike.congr_fun (partnerCountProjection_orthogonal T s u v hu hv ha hb hk hne) V
    exact hz
  change ⟪U, V⟫_ℂ = 0
  calc
    ⟪U, V⟫_ℂ = ⟪Q U, V⟫_ℂ := by rw [hU]
    _ = ⟪U, Q V⟫_ℂ := hQ.1.1.isSymmetric _ _
    _ = 0 := by rw [hzero, inner_zero_right]

/-- The active finite symbols determine the emitted physical Gram matrix on
all accepted padded strings at that setting. -/
theorem emittedGram : SortedOldOccupation.EmittedGram L := by
  intro s _ a b ha hb
  let A := acceptedHistory L s a ha
  let B := acceptedHistory L s b hb
  rw [emitted_eq_history L ha A, emitted_eq_history L hb B]
  by_cases h : ∀ k < (T.atKey s).noSlots, (L.symbol s a k).1 = (L.symbol s b k).1
  · have hwords : A.record.emitted = B.record.emitted := by
      funext k
      simp only [A.word_eq, B.word_eq]
      by_cases hk : k < (T.atKey s).noSlots <;> simp [hk, h]
    have hlevels (k : ℕ) : A.record.m k = B.record.m k := by
      induction k with
      | zero => exact A.record.initial.trans B.record.initial.symm
      | succ k ih =>
        have hA := A.record.down k
        have hB := B.record.down k
        rw [congrFun hwords k] at hA
        omega
    have hcross : PartnerWalk.crossing s.val (B.record.m A.slot) (B.record.m (A.slot + 1)) := by
      rw [← hlevels A.slot, ← hlevels (A.slot + 1)]
      exact A.crossing
    have hslot : A.slot = B.slot := (record_partner_firstCrossing T s B.record).unique
      ⟨A.slot_lt, hcross⟩ ⟨B.slot_lt, B.crossing⟩
    have hrow : SortedOldOccupation.SameEmitted L s a b ↔ A.row = B.row := by
      constructor
      · intro he
        have hl := congrArg Prod.snd (he A.slot A.slot_lt)
        rw [A.label, hslot, B.label] at hl
        exact (L.encode s).injective (Option.some.inj hl)
      · intro hr k hk
        apply Prod.ext (h k hk)
        by_cases hka : k = A.slot
        · rw [hka, A.label, hslot, B.label, hr]
        · rw [A.unlabeled k hk hka, B.unlabeled k hk (by rwa [← hslot])]
    rw [hwords, hslot, (T.atKey s).history.orthogonal B.separated B.slot_lt, hrow]
    by_cases hr : A.row = B.row <;> simp [hr]
  · have hsymbols : ¬ SortedOldOccupation.SameEmitted L s a b :=
      fun he => h (fun k hk => congrArg Prod.fst (he k hk))
    push Not at h
    obtain ⟨k, hk, hne⟩ := h
    have hword : A.record.emitted k ≠ B.record.emitted k := by
      simpa only [A.word_eq, B.word_eq, ite_eq_left hk] using hne
    rw [ite_eq_right hsymbols]
    exact history_vector_inner_of_ne s A.record B.record A.separated B.separated
      A.slot_lt B.slot_lt hk hword A.row B.row


end QG.Scalar.Evaporation.SortedEmittedGram
