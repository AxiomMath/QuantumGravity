import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptDates

/-! Assemble complete angular multiplets at the supplied positive radial
tiles. Positivity of the transmission follows from the actual Jost flux. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH

namespace QG.Scalar.Binding

/-- The Jost normalization supplies strictly positive transmission on
every physical mode and every positive frequency. -/
theorem receipt_transmission_pos (F : Barrier) (s : Species) (l : ℕ) (hv : validMode s l)
    {z : ℝ} (hz : 0 < z) : 0 < Γ F s l z := by
  obtain ⟨f, hA, _⟩ := F.solutions s l hv z hz
  have hnorm : ‖f.A‖ ≠ 0 := by
    intro h
    have hflux := f.flux
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hflux
    linarith [sq_nonneg ‖f.B‖]
  rw [Γ, hA]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (inv_ne_zero (norm_ne_zero_iff.mp hnorm)))

/-- The canonical open band around a closed positive radial support. -/
def receiptBand (A B : ℝ) (hA : 0 < A) (hAB : A < B) : Band where
  center := (A + B) / 2
  width := (B - A) / 2
  inside := ⟨by linarith, by linarith⟩

@[simp] theorem receiptBand_A (A B : ℝ) (hA : 0 < A) (hAB : A < B) :
    (receiptBand A B hA hAB).A = A := by
  unfold receiptBand Band.A
  ring

@[simp] theorem receiptBand_B (A B : ℝ) (hA : 0 < A) (hAB : A < B) :
    (receiptBand A B hA hAB).B = B := by
  unfold receiptBand Band.B
  ring

/-- Several tiles can carry the same multiplet; only those tiles have to
avoid overlap. Every tile is then replicated on its full multiplet. -/
structure ReceiptTiles (ι : Type*) where
  spin : ι → Multiplet
  valid : ∀ i, validMode (spin i).1 (spin i).2
  packet : ι → BandPackets
  band : ι → Band
  support : ∀ i, tsupport (packet i).g ⊆ closure (band i).range ∧
    sInf (tsupport (packet i).g) = (band i).A ∧ (band i).B - (band i).A < (band i).A / 50
  apart : Pairwise fun i j => spin i = spin j → Disjoint (tsupport (packet i).g) (tsupport (packet j).g)

namespace ReceiptTiles

variable {ι : Type*} (D : ReceiptTiles ι)

private abbrev Slots := Σ i : ι, Fin (multiplicity (D.spin i))

private def tag (i : D.Slots) : ModeIndex :=
  ⟨(D.spin i.1).1, (D.spin i.1).2, i.2, D.valid i.1⟩

private theorem tag_eq_at_tile {i j : D.Slots} (h₁ : i.1 = j.1)
    (h₂ : D.tag i = D.tag j) : i = j := by
  obtain ⟨k, a⟩ := i
  obtain ⟨l, b⟩ := j
  change k = l at h₁
  subst l
  have h := congrArg (fun m : ModeIndex => m.component.val) h₂
  exact congrArg (Sigma.mk k) (Fin.ext h)

private theorem tag_ext {a b : ModeIndex} (h₁ : a.type = b.type) (h₂ : a.degree = b.degree)
    (h₃ : a.component.val = b.component.val) : a = b := by
  cases a
  cases b
  cases h₁
  cases h₂
  congr 1
  exact Fin.ext h₃

private theorem tag_at_spin (i : D.Slots) (m : ModeIndex) (h : BH.spin (D.tag i) = BH.spin m) :
    ∃ j : D.Slots, j.1 = i.1 ∧ D.tag j = m := by
  have hs : (D.spin i.1).1 = m.type := congrArg Prod.fst h
  have hn : (D.spin i.1).2 = m.degree := congrArg Prod.snd h
  let j : D.Slots := ⟨i.1, Fin.cast (by simp only [BH.multiplicity, hn]) m.component⟩
  exact ⟨j, rfl, tag_ext hs hn rfl⟩

/-- Instantiate the certified span, with full multiplets and disjoint
radial supports for each repeated mode. -/
def span [Fintype ι] [Nonempty ι] (F : Barrier) : Body.Span F := by
  classical
  letI : Nonempty D.Slots := ⟨⟨Classical.choice inferInstance, ⟨0, by unfold BH.multiplicity; omega⟩⟩⟩
  let e := (Fintype.equivFin D.Slots).symm
  refine {
    n := Fintype.card D.Slots
    present := Fintype.card_pos
    tags := D.tag ∘ e
    g := fun i => D.packet (e i).1
    edges := fun i => D.band (e i).1
    supports := ?_
    apart := ?_
    full := ?_ }
  · intro i
    refine ⟨(D.support (e i).1).1, (D.support (e i).1).2.1, (D.support (e i).1).2.2, ?_⟩
    intro z hz
    exact receipt_transmission_pos F _ _ (D.valid (e i).1)
      (lt_trans (sub_pos.mpr (D.band (e i).1).inside.2) hz.1)
  · intro i j hij ht
    have hp : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (D.tag_eq_at_tile h ht))
    exact D.apart hp (congrArg BH.spin ht)
  · intro i m h
    obtain ⟨j, hj, ht⟩ := D.tag_at_spin (e i) m h
    refine ⟨e.symm j, ?_⟩
    simp only [Function.comp_apply, e.apply_symm_apply, ht, hj, and_self]

/-- Each supplied tile appears in the span on every member of its
multiplet, with the same support and packet. -/
theorem span_tile [Fintype ι] [Nonempty ι] (F : Barrier) (i : ι) (m : ModeIndex)
    (h : D.spin i = BH.spin m) :
    ∃ j : Fin (D.span F).n, (D.span F).tags j = m ∧
      (D.span F).g j = D.packet i ∧ (D.span F).edges j = D.band i := by
  let first : D.Slots := ⟨i, ⟨0, by unfold BH.multiplicity; omega⟩⟩
  obtain ⟨k, hk, hm⟩ := D.tag_at_spin first m h
  let e := Fintype.equivFin D.Slots
  refine ⟨e k, ?_⟩
  change D.tag (e.symm (e k)) = m ∧ D.packet (e.symm (e k)).1 = D.packet i ∧
    D.band (e.symm (e k)).1 = D.band i
  rw [Equiv.symm_apply_apply, hm, hk]
  exact ⟨rfl, rfl, rfl⟩

/-- Every span entry uses the packet and band of one supplied tile. -/
theorem span_entry [Fintype ι] [Nonempty ι] (F : Barrier) (j : Fin (D.span F).n) :
    ∃ i : ι, (D.span F).g j = D.packet i ∧ (D.span F).edges j = D.band i := by
  let e := Fintype.equivFin D.Slots
  exact ⟨(e.symm j).1, rfl, rfl⟩

/-- The all-scalar and tensor branches are determined by the actual
multiplet table. -/
theorem span_hasTensor_iff [Fintype ι] [Nonempty ι] (F : Barrier) :
    Body.hasTensor (D.span F) ↔ ∃ i, (D.spin i).1 ≠ .scalar := by
  let e := Fintype.equivFin D.Slots
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨(e.symm i).1, hi⟩
  · rintro ⟨i, hi⟩
    let a : D.Slots := ⟨i, ⟨0, by unfold BH.multiplicity; omega⟩⟩
    refine ⟨e a, ?_⟩
    change (D.spin (e.symm (e a)).1).1 ≠ .scalar
    rw [Equiv.symm_apply_apply]
    exact hi

end ReceiptTiles
end QG.Scalar.Binding
