import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerContact
import QG.Scalar.BlackHoles.Microscopic.Partners.FiniteGateCompletion

/-! Finite charged blocks plug into the full augmented matrix. The
orthogonal unused addresses at each price are fixed. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Matrix ComplexConjugate

namespace QG.Scalar.Microscopic

variable {s : IdleLaw.Setting} {d : Mesh s}
variable {μ : Measure Mat3} {D : PartnerFrame.Data s μ}

private theorem slotAddress_injective :
    Function.Injective (partnerSlotAddress (d := d) (D := D)) := by
  rintro ⟨⟨m,j,a,ha⟩,ν⟩ ⟨⟨n,k,b,hb⟩,τ⟩ h
  cases h
  rfl

private theorem slotAddress_range (a : PartnerWalk.Address d D) :
    a ∈ Set.range partnerSlotAddress ↔ PartnerWalk.legal s a.level a.partner := by
  constructor
  · rintro ⟨i,rfl⟩
    exact i.1.2.2.property
  · intro h
    exact ⟨(⟨a.level, a.row, ⟨a.partner,h⟩⟩, a.word), by cases a; rfl⟩

/-- One finite reciprocal block at each exact augmented price.
Only legal addresses may participate. -/
structure PartnerContactBlocks (d : Mesh s) (D : PartnerFrame.Data s μ) where
  Index : ℝ → Type
  finite : ∀ p, Fintype (Index p)
  label : ∀ p, Index p ↪ PartnerWalk.Address d D
  legal : ∀ p i, PartnerWalk.legal s (label p i).level (label p i).partner
  price : ∀ p i, (label p i).price = p
  gate : ∀ p, Matrix (Index p) (Index p) ℂ
  unitary : ∀ p, let _ := finite p; gate p ∈ Matrix.unitaryGroup (Index p) ℂ
  symmetric : ∀ p, (gate p)ᵀ = gate p

namespace PartnerContactBlocks

variable (B : PartnerContactBlocks d D)

/-- Extend the block by the identity on its unused charge sector. -/
def entry (a b : PartnerWalk.Address d D) : ℂ :=
  if a.price = b.price then extendContact (B.label b.price) (B.gate b.price) a b else 0

theorem entry_at_price {p : ℝ} {a b : PartnerWalk.Address d D}
    (ha : a.price = p) (hb : b.price = p) :
    B.entry a b = extendContact (B.label p) (B.gate p) a b := by
  rw [entry, ite_eq_left (ha.trans hb.symm)]
  exact congrArg (fun q => extendContact (B.label q) (B.gate q) a b) hb

theorem entry_block {p : ℝ} (i j : B.Index p) :
    B.entry (B.label p i) (B.label p j) = B.gate p i j := by
  rw [B.entry_at_price (B.price p i) (B.price p j), extendContact_active]

private theorem entry_ne_price {a b : PartnerWalk.Address d D} (h : B.entry a b ≠ 0) :
    a.price = b.price := by
  by_contra hn
  exact h (ite_eq_right hn)

private theorem entry_symmetric (a b : PartnerWalk.Address d D) :
    B.entry a b = B.entry b a := by
  by_cases h : a.price = b.price
  · rw [B.entry_at_price h rfl, B.entry_at_price rfl h]
    exact extendContact_symmetric _ _ (B.symmetric _) _ _
  · simp [entry, h, Ne.symm h]

private theorem entry_columns_address (a b : PartnerWalk.Address d D) :
    HasSum (fun k => conj (B.entry k a) * B.entry k b) (if a = b then 1 else 0) := by
  by_cases h : a.price = b.price
  · let _ := B.finite b.price
    have hs := extendContact_column_sum (B.label b.price) (B.gate b.price) (B.unitary b.price) b a
    refine hs.congr_fun fun k => ?_
    by_cases hk : k.price = b.price
    · rw [B.entry_at_price hk h, B.entry_at_price hk rfl]
    · have hout : k ∉ Set.range (B.label b.price) := by
        rintro ⟨i,rfl⟩
        exact hk (B.price _ _)
      have hne : k ≠ b := by rintro rfl; exact hk rfl
      have hk' : k.price ≠ a.price := by simpa only [h] using hk
      simp only [entry, ite_eq_right hk', ite_eq_right hk, mul_zero,
        extendContact_outside_left _ _ hout, ite_eq_right hne]
  · have hn : a ≠ b := fun e => h (congrArg PartnerWalk.Address.price e)
    rw [ite_eq_right hn]
    refine hasSum_zero.congr_fun fun k => ?_
    by_cases hk : k.price = a.price
    · simp [entry, hk, h]
    · simp [entry, hk]

private theorem entry_columns (i j : PartnerSlotIndex d D) :
    HasSum (fun k : PartnerSlotIndex d D =>
      conj (B.entry (partnerSlotAddress k) (partnerSlotAddress i)) *
        B.entry (partnerSlotAddress k) (partnerSlotAddress j)) (if i = j then 1 else 0) := by
  have h := B.entry_columns_address (partnerSlotAddress i) (partnerSlotAddress j)
  rw [slotAddress_injective.eq_iff] at h
  have hz (a : PartnerWalk.Address d D) (ha : a ∉ Set.range partnerSlotAddress) :
      conj (B.entry a (partnerSlotAddress i)) * B.entry a (partnerSlotAddress j) = 0 := by
    let p := (partnerSlotAddress i).price
    have hn : a ≠ partnerSlotAddress i := fun e => ha ⟨i,e.symm⟩
    have hout : a ∉ Set.range (B.label p) := by
      rintro ⟨k,rfl⟩
      exact ha ((slotAddress_range _).mpr (B.legal _ _))
    unfold entry
    by_cases he : a.price = p
    · rw [ite_eq_left he, extendContact_outside_left _ _ hout, ite_eq_right hn, map_zero, zero_mul]
    · rw [ite_eq_right he, map_zero, zero_mul]
  have hh := (slotAddress_injective.hasSum_iff hz).mpr h
  by_cases he : i = j
  · simpa only [ite_eq_left he, Function.comp_def] using hh
  · simpa only [ite_eq_right he, Function.comp_def] using hh

/-- The canonical legal-address input for `partnerContact`. -/
def toMatrix : PartnerContactMatrix d D where
  entry := B.entry
  symmetric := B.entry_symmetric
  charge := fun _ _ => B.entry_ne_price
  columns := B.entry_columns

end PartnerContactBlocks

end QG.Scalar.Microscopic
