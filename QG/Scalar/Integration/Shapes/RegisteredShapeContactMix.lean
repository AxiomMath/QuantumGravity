import QG.Scalar.Integration.Shapes.RegisteredShapePartnerWords
import QG.Scalar.Integration.Shapes.RegisteredShapeBodyAction
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerLevelFrame

/-! At a crossing, the carried index becomes an actual packet. Its
matrix is still the one acting on the incoming legal labels. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Scalar.Microscopic
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open private bodyMatrix bodyMatrix_zero bodyMatrix_rows
  from QG.Scalar.Integration.Shapes.RegisteredShapeBodyAction
open private partnerSlotColumn_address from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerContact

set_option autoImplicit false
set_option maxHeartbeats 420000

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
    {s : IdleLaw.Setting} {d : Mesh s} {g : Gates F d}
    {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
    {Y : Walk x H g} {P : PartnerPorts.Data x H F d D}
    {V : Unitary x.H x.H} {M : D.Index → D.Index → ℂ}

private theorem legal_sum {ι E : Type} [Fintype ι] [AddCommMonoid E] (m : ℕ)
    (f : Option ι → E) (hz : ∀ l, ¬PartnerWalk.legal s m l → f l = 0) :
    (∑ l : {a : Option ι // PartnerWalk.legal s m a}, f l.val) = ∑ l, f l := by
  have h := Fintype.sum_subtype_add_sum_subtype (PartnerWalk.legal s m) f
  have he : (∑ l : {a : Option ι // ¬PartnerWalk.legal s m a}, f l.val) = 0 :=
    Finset.sum_eq_zero fun i _ => hz i.val i.property
  rwa [he, add_zero] at h

private theorem legal_rows
    (rows : ∀ a b, ∑ l, M a l * conj (M b l) = if a = b then 1 else 0) (m : ℕ)
    (a b : {j : Option D.Index // PartnerWalk.legal s m j}) :
    (∑ l : {j : Option D.Index // PartnerWalk.legal s m j},
      bodyMatrix M a.val l.val * conj (bodyMatrix M b.val l.val)) = if a = b then 1 else 0 := by
  have he := legal_sum (s := s) m (fun l => bodyMatrix M a.val l * conj (bodyMatrix M b.val l))
    (fun l hl => by rw [bodyMatrix_zero (s := s) M m a.val l
      (fun h => hl (h.mp a.property)), zero_mul])
  rw [he, bodyMatrix_rows M rows]
  simp only [Subtype.ext_iff]

variable {T : Unitary (partnerBodyHilbert x d D) (partnerBodyHilbert x d D)}
    (vacant : ∀ m j v, T (partnerBody x d D m j none v) = partnerBody x d D m j none (V v))
    (carried : ∀ m j i v, T (partnerBody x d D m j (some i) v) =
      ∑ l, M l i • partnerBody x d D m j (some l) (V v))
    (coherent : ∀ a, Amplitude a → ∃ b, Amplitude b ∧ V (x.F.expVec a) = x.F.expVec b ∧
      ∀ k, frequency c k ∉ PartnerSplit.partnerBand P → b k = a k)
    (packet : ∀ i, V (P.packet 0 i) = ∑ l, M l i • P.packet 0 l)

include vacant carried in
private theorem mix_vacuum {v w : Y.slot.rem.E}
    (move : V (Y.slot.V PartnerWalk.vacuumWord v) = Y.slot.V PartnerWalk.vacuumWord w)
    (m : ℕ) (j : Fin (dimension d m))
    (a : {i : Option D.Index // PartnerWalk.legal s m i}) :
    T (partnerSlotColumn Y (partnerLevelVacuum (j,a)) v) =
      ∑ b : {i : Option D.Index // PartnerWalk.legal s m i},
        bodyMatrix M b.val a.val • partnerSlotColumn Y (partnerLevelVacuum (j,b)) w := by
  have eq (l : {i : Option D.Index // PartnerWalk.legal s m i}) (u : Y.slot.rem.E) :
      partnerSlotColumn Y (partnerLevelVacuum (j,l)) u =
        partnerBody x d D m j l.val (Y.slot.V PartnerWalk.vacuumWord u) :=
    (partnerSlotColumn_address Y (PartnerWalk.emptyAddress m j l.val) l.property u).symm
  simp_rw [eq]
  rw [legal_sum (s := s) m (fun b =>
    bodyMatrix M b a.val • partnerBody x d D m j b (Y.slot.V PartnerWalk.vacuumWord w))
    (fun b hb => by rw [bodyMatrix_zero (s := s) M m b a.val
      (fun h => hb (h.mpr a.property)), zero_smul])]
  cases ha : a.val <;> simp [Fintype.sum_option, bodyMatrix, vacant, carried, move]

include vacant carried coherent packet in
private theorem mix_output {v w : Y.slot.rem.E}
    (move : V (Y.slot.V PartnerWalk.vacuumWord v) = Y.slot.V PartnerWalk.vacuumWord w)
    (m : ℕ) (e : PartnerWalk.Edge d) (sep : PartnerWalk.disjointLines P e.word.val)
    (a : {i : Option D.Index // PartnerWalk.legal s m i}) :
    T (PartnerWalk.output Y P (partnerBody x d D) m a.val e v) =
      ∑ b : {i : Option D.Index // PartnerWalk.legal s m i},
        bodyMatrix M b.val a.val • PartnerWalk.output Y P (partnerBody x d D) m b.val e w := by
  obtain ⟨hw, happ⟩ := partner_words coherent packet move e.word sep
  rw [legal_sum (s := s) m (fun b =>
    bodyMatrix M b a.val • PartnerWalk.output Y P (partnerBody x d D) m b e w)
    (fun b hb => by rw [bodyMatrix_zero (s := s) M m b a.val
      (fun h => hb (h.mpr a.property)), zero_smul])]
  by_cases hc : PartnerWalk.crossing s m e.level
  · cases ha : a.val <;> simp [PartnerWalk.output, hc, Fintype.sum_option, bodyMatrix,
      vacant, happ, map_sum]
  · cases ha : a.val <;> simp [PartnerWalk.output, hc, Fintype.sum_option, bodyMatrix,
      vacant, carried, hw]

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
