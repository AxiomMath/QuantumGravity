import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachedRow
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingDigitSupply
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingInactiveRow
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPositionedRowTest

/-! The concrete moving rows at a common allocation floor. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct
open QG.Canonical.BindingRanges (rowSpan)
open scoped Classical InnerProductSpace

set_option maxHeartbeats 1700000

namespace QG.Scalar.Binding.MovingRowSet

open MovingFillingFamilies MovingPhysicalAttachment
open MovingDigitSupply (digits digits_pos stage)

variable {c : Constants} {x : Realized c} {f : Factors x} {b : Radius} {p : Body.Calibration b}
  {M : Body.Assignment f p} {C τ : ℝ}

/-- The same filling-bin family is used on each full scale, including both
mate signs. -/
structure Supply (p : Body.Calibration b) (first : ℕ) (C τ : ℝ) where
  start : 10 ≤ first
  family : ∀ m ≥ first, Family p C τ m (fun _ => digits m)
  margin : ∀ a : Cell, first ≤ a.scaleIndex →
    C * a.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.dyad / 2000

private theorem lower {first m : ℕ} (hm : first ≤ m) (a : ActiveCell m) :
    first ≤ a.val.scaleIndex :=
  a.property.1.symm ▸ hm

private abbrev input (x : Realized c) (first : ℕ) {m : ℕ} (a : ActiveCell m) :=
  (source (N := fun _ : RowCell m => digits m) (first := first) x a (digits_pos m)).E

private def activeAttachment (x : Realized c) {first : ℕ} (S : Supply p first C τ) (a : Cell)
    (h : first ≤ a.scaleIndex ∧ a.band.Nonempty) :
    Iso (MovingCellCoefficients.hilbert a c first (digits a.scaleIndex)) x.H :=
  attach (first := first) x (S.family a.scaleIndex h.1) ⟨a,rfl,h.2⟩ (digits_pos a.scaleIndex)
    (S.margin a h.1) (MovingPhysicalBlocks.raw_blocks x (S.family a.scaleIndex h.1) ⟨a,rfl,h.2⟩
      (digits_pos a.scaleIndex) (S.margin a h.1) (S.start.trans h.1))

/-- The physical attachment can be chosen at the common floor before the
marker assignment or binding map exists. -/
def attachment (x : Realized c) {first : ℕ} (S : Supply p first C τ) (a : Cell) :
    Iso (MovingCellCoefficients.hilbert a c first (digits a.scaleIndex)) x.H :=
  if h : first ≤ a.scaleIndex ∧ a.band.Nonempty then activeAttachment x S a h
  else MovingInactiveRow.attachment x h

/-- The only chart input to row assembly is the primary-marker identity. -/
abbrev Charts (x : Realized c) {first : ℕ} (S : Supply p first C τ) :=
  ∀ m (hm : first ≤ m) (a : ActiveCell m) (v : input x first a) n,
    MovingAttachedRow.ChartFactor x (S.family m hm) a (digits_pos m)
      (S.margin a.val (lower hm a)) v n

/-- The concrete chart uses the same filling family as the attachment. -/
theorem charts (x : Realized c) {first : ℕ} (S : Supply p first C τ)
    (hτ : τ ≤ 1 / 2048)
    (hfloor : ∀ a : Cell, first ≤ a.scaleIndex → 2 + C ≤ a.scale ^ (1 / 10 : ℝ)) :
    Charts x S := by
  intro m hm a v n
  have ha := lower hm a
  exact MovingPositionedRowTest.positioned_factor x (S.family m hm) a (digits_pos m)
    (S.margin a.val ha) (S.start.trans ha) hτ (hfloor a.val ha) v n

/-- Every sufficiently large common floor admits the physical filling
family, the recoil margin and the uniform shifted-row bounds. -/
theorem eventually_supply (p : Body.Calibration b) (hC : 0 < C) (hτ : τ ≤ 1 / 2048) :
    ∃ j : ℕ, ∀ first ≥ j, ∃ S : Supply p first C τ, Charts x S := by
  obtain ⟨j, hj, hfamily, hmargin⟩ := MovingDigitSupply.exists_floor_and_families p hC hτ
  obtain ⟨k, _, hmesh⟩ := MovingCanonicalRow.uniform_floor C
  refine ⟨max j k, ?_⟩
  intro first hfirst
  have hjfirst := (le_max_left j k).trans hfirst
  have hkfirst := (le_max_right j k).trans hfirst
  let S : Supply p first C τ :=
    ⟨hj.trans hjfirst, fun m hm => Classical.choice (hfamily m (hjfirst.trans hm)),
      fun a ha => hmargin a (hjfirst.trans ha)⟩
  exact ⟨S, charts x S hτ fun a ha => hmesh a (hkfirst.trans ha)⟩

def activeRow (S : Supply p M.first C τ) (F : Charts x S) {m : ℕ}
    (hm : M.first ≤ m) (a : ActiveCell m) : Row M a.val C τ :=
  let ha := lower hm a
  let h10 := S.start.trans ha
  let family := S.family m hm
  let margin := S.margin a.val ha
  MovingActiveRow.row M family a (digits_pos m) margin h10 ha fun v =>
    MovingAttachedRow.shiftedRow x family a (digits_pos m) margin h10 v
      (MovingActiveRow.ordered M family a (digits_pos m) margin h10) (F m hm a v)

def row (S : Supply p M.first C τ) (F : Charts x S) (a : Cell) : Row M a C τ :=
  if h : M.first ≤ a.scaleIndex ∧ a.band.Nonempty then
    activeRow S F h.1 (⟨a,rfl,h.2⟩ : ActiveCell a.scaleIndex)
  else MovingInactiveRow.rowWithDigits x M (digits_pos a.scaleIndex) a h

theorem row_eq_active (S : Supply p M.first C τ) (F : Charts x S) {m : ℕ}
    (hm : M.first ≤ m) (a : ActiveCell m) : row S F a.val = activeRow S F hm a := by
  rcases a with ⟨a,h,ha⟩
  subst m
  rw [row, dite_eq_left ⟨hm,ha⟩]

theorem row_eq_inactive (S : Supply p M.first C τ) (F : Charts x S) (a : Cell)
    (h : ¬(M.first ≤ a.scaleIndex ∧ a.band.Nonempty)) :
    row S F a = MovingInactiveRow.rowWithDigits x M (digits_pos a.scaleIndex) a h := by
  rw [row, dite_eq_right h]

/-- Each row has the literal coefficient product, including inactive rows
where that coefficient space is zero. -/
theorem product_eq (S : Supply p M.first C τ) (F : Charts x S) (a : Cell) :
    (row S F a).product = MovingCellSections.product x (digits_pos a.scaleIndex) := by
  unfold row
  split <;> rfl

def state (S : Supply p M.first C τ) (F : Charts x S) (a : Cell)
    (v : (row S F a).product.H.E) : MovingCellCoefficients.State a c M.first (digits a.scaleIndex) :=
  cast (congrArg (fun Q : ProductCoordinates x M.first a => Q.H.E) (product_eq S F a)) v

def fromState (S : Supply p M.first C τ) (F : Charts x S) (a : Cell)
    (v : MovingCellCoefficients.State a c M.first (digits a.scaleIndex)) : (row S F a).product.H.E :=
  cast (congrArg (fun Q : ProductCoordinates x M.first a => Q.H.E) (product_eq S F a)).symm v

@[simp] theorem state_fromState (S : Supply p M.first C τ) (F : Charts x S) (a : Cell)
    (v : MovingCellCoefficients.State a c M.first (digits a.scaleIndex)) :
    state S F a (fromState S F a v) = v := by
  have roundtrip {A B : Type} (h : A = B) (w : B) : cast h (cast h.symm w) = w := by
    subst B
    rfl
  exact roundtrip _ v

theorem attach_state (S : Supply p M.first C τ) (F : Charts x S) (a : Cell)
    (v : (row S F a).product.H.E) : (row S F a).attach v = attachment x S a (state S F a v) := by
  suffices ∀ (e : (row S F a).product = MovingCellSections.product x (digits_pos a.scaleIndex))
      (w : (row S F a).product.H.E), (row S F a).attach w =
        attachment x S a (cast (congrArg (fun Q : ProductCoordinates x M.first a => Q.H.E) e) w) from
    this (product_eq S F a) v
  unfold attachment
  by_cases h : M.first ≤ a.scaleIndex ∧ a.band.Nonempty
  · rw [dite_eq_left h, row_eq_active S F h.1 (⟨a,rfl,h.2⟩ : ActiveCell a.scaleIndex)]
    intro e w
    rfl
  · rw [dite_eq_right h, row_eq_inactive S F a h]
    intro e w
    rfl

/-- Installation uses precisely the earlier physical range, at every
active and inactive cell. -/
theorem range_eq (S : Supply p M.first C τ) (F : Charts x S) (a : Cell) :
    Set.range (row S F a).attach = Set.range (attachment x S a) := by
  by_cases h : M.first ≤ a.scaleIndex ∧ a.band.Nonempty
  · rw [row_eq_active S F h.1 (⟨a,rfl,h.2⟩ : ActiveCell a.scaleIndex)]
    unfold attachment
    rw [dite_eq_left h]
    rfl
  · rw [row_eq_inactive S F a h]
    unfold attachment
    rw [dite_eq_right h]
    rfl

theorem row_digits (S : Supply p M.first C τ) (F : Charts x S) (a : Cell)
    (h : M.first ≤ a.scaleIndex) (hb : a.band.Nonempty) :
    0 < stage a.scaleIndex ∧ (row S F a).product.digits = digits a.scaleIndex := by
  rw [row_eq_active S F h (⟨a,rfl,hb⟩ : ActiveCell a.scaleIndex)]
  exact ⟨Nat.succ_pos _, rfl⟩

private theorem active_inner_apart (S : Supply p M.first C τ) (F : Charts x S) {m : ℕ}
    (hm : M.first ≤ m) {a z : ActiveCell m} (hne : a.val ≠ z.val)
    (u : (activeRow S F hm a).product.H.E) (v : (activeRow S F hm z).product.H.E) :
    ⟪(activeRow S F hm a).attach u, (activeRow S F hm z).attach v⟫_ℂ = 0 := by
  apply MovingCellApart.inner_eq_zero_of_cellEvents (S.family m hm) (a := a) (z := z)
    (fun he => hne (congrArg Subtype.val he))
  · exact fun l => MovingAttachedSupport.wave_cellEvent x (S.family m hm) a
      (digits_pos m) (S.margin a.val (lower hm a)) (Or.inl S.start)
      (MovingActiveRow.ordered M (S.family m hm) a (digits_pos m)
        (S.margin a.val (lower hm a)) (S.start.trans (lower hm a))) l u
  · exact fun l => MovingAttachedSupport.wave_cellEvent x (S.family m hm) z
      (digits_pos m) (S.margin z.val (lower hm z)) (Or.inl S.start)
      (MovingActiveRow.ordered M (S.family m hm) z (digits_pos m)
        (S.margin z.val (lower hm z)) (S.start.trans (lower hm z))) l v

/-- Different cell events in one scale give orthogonal range vectors,
including the opposite hard handedness of mates. -/
theorem sameScale (S : Supply p M.first C τ) (F : Charts x S) {a z : Cell}
    (hne : a ≠ z) (hscale : a.scaleIndex = z.scaleIndex) :
    ∀ u v, ⟪(row S F a).attach u, (row S F z).attach v⟫_ℂ = 0 := by
  by_cases ha : M.first ≤ a.scaleIndex ∧ a.band.Nonempty
  · by_cases hz : M.first ≤ z.scaleIndex ∧ z.band.Nonempty
    · let a' : ActiveCell a.scaleIndex := ⟨a,rfl,ha.2⟩
      let z' : ActiveCell a.scaleIndex := ⟨z,hscale.symm,hz.2⟩
      change ∀ u v, ⟪(row S F a'.val).attach u, (row S F z'.val).attach v⟫_ℂ = 0
      rw [row_eq_active S F ha.1 a', row_eq_active S F ha.1 z']
      exact active_inner_apart S F ha.1 hne
    · rw [row_eq_inactive S F z hz]
      intro u v
      rw [MovingInactiveRow.rowWithDigits_apply_zero, inner_zero_right]
  · rw [row_eq_inactive S F a ha]
    intro u v
    rw [MovingInactiveRow.rowWithDigits_apply_zero, inner_zero_left]

end QG.Scalar.Binding.MovingRowSet
