import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerGateEmbedding
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerLevelAction

/-! Reindex the finite labelled vacuum action as the raw strong sum
over every ordinary body edge. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical ComplexConjugate InnerProductSpace Matrix

namespace QG.Scalar.Microscopic

open private gateEdge from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerGateEmbedding
open private partnerSlotColumn_address from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerContact

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
variable {s : IdleLaw.Setting} {d : Mesh s} {g : Gates F d}
variable {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
variable (P : PartnerPorts.Data x H F d D) {m : ℕ}

private def emptyEdge (k : Fin (dimension d m)) : PartnerWalk.Edge d :=
  ⟨m,k,PartnerWalk.vacuumWord⟩

private theorem edgeAddress_injective :
    Function.Injective (PartnerWalk.Edge.address (d := d)) := by
  rintro ⟨m,i,w⟩ ⟨n,j,v⟩ h
  have he : (m,i.val,w.val) = (n,j.val,v.val) := h
  rcases Prod.mk.inj he with ⟨rfl,h⟩
  rcases Prod.mk.inj h with ⟨hi,hw⟩
  cases Fin.ext hi
  cases Subtype.ext hw
  rfl

variable {κ : Type} [Fintype κ] [DecidableEq κ]
variable (address : κ ↪ IdleLaw.Address) (valid : ∀ j, acceptable d m (address j))
variable (hnon : ∀ j, (address j).2.2 ≠ 0)

private def rawEdgeEmbedding : Fin (dimension d m) ⊕ κ ↪ PartnerWalk.Edge d where
  toFun := Sum.elim emptyEdge (gateEdge address valid)
  inj' := by
    intro a b h
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (Fin.ext (congrArg (fun e : PartnerWalk.Edge d => e.row.val) h))
    · exact (hnon b (congrArg (fun e : PartnerWalk.Edge d => e.word.val) h).symm).elim
    · exact (hnon a (congrArg (fun e : PartnerWalk.Edge d => e.word.val) h)).elim
    · exact congrArg Sum.inr (address.injective (congrArg PartnerWalk.Edge.address h))

variable (separated : ∀ k, PartnerWalk.crossing s m (address k).1 →
  PartnerWalk.disjointLines P (address k).2.2)
variable (M : Matrix (Fin (dimension d m) ⊕ κ) (Fin (dimension d m) ⊕ κ) ℂ)
variable (hU : M ∈ Matrix.unitaryGroup (Fin (dimension d m) ⊕ κ) ℂ) (hS : Mᵀ = M)
variable (hactive : ∀ k, ∃ j : Fin (dimension d m), g.C (address k) (m,j.val,0) ≠ 0)

private abbrev rawLevel :=
  partnerGateOfAddress P address valid separated M hU hS hnon hactive

private theorem output_emptyEdge (Y : Walk x H g) (a : Option D.Index)
    (k : Fin (dimension d m)) (v : Y.slot.rem.E) :
    PartnerWalk.output Y P (partnerBody x d D) m a (emptyEdge k) v =
      PartnerWalk.atAddress Y (partnerBody x d D) (PartnerWalk.emptyAddress m k a) v := by
  exact ite_eq_right fun h : PartnerWalk.crossing s m m => h.1.not_ge h.2

/-- A raw gate read on its occupied outgoing axes becomes the strong
vacuum-column law, including the entire Hilbert spectator. -/
theorem partnerGateOfAddress_raw_vacuum_sum (Y : Walk x H g)
    (j : Fin (dimension d m)) (a : Option D.Index) (ha : PartnerWalk.legal s m a)
    (v : Y.slot.rem.E)
    (read : ∀ k : Fin (dimension d m) ⊕ κ,
      M k (.inl j) = g.C ((rawEdgeEmbedding address valid hnon k).address) (m,j.val,0))
    (support : ∀ e : PartnerWalk.Edge d, g.C e.address (m,j.val,0) ≠ 0 →
      e ∈ Set.range (rawEdgeEmbedding address valid hnon)) :
    let L := rawLevel P address valid hnon separated M hU hS hactive
    let _ := L.finite
    let _ := L.finite
    let i : PartnerLevelRows d D m := (j,⟨a,ha⟩)
    HasSum (fun e : PartnerWalk.Edge d => g.C e.address (m,j.val,0) •
      PartnerWalk.output Y P (partnerBody x d D) m a e v)
      ((∑ k : PartnerLevelRows d D m, L.gate (.inl k) (.inl i) •
        partnerSlotColumn Y (partnerLevelVacuum k) v) +
        ∑ k : L.Out, L.gate (.inr k) (.inl i) •
          PartnerWalk.output Y P (partnerBody x d D) m (L.output k).carried (L.output k).edge v) := by
  dsimp only
  let lbl : {b : Option D.Index // PartnerWalk.legal s m b} := ⟨a,ha⟩
  let R := rawEdgeEmbedding address valid hnon
  let T (e : PartnerWalk.Edge d) :=
    g.C e.address (m,j.val,0) • PartnerWalk.output Y P (partnerBody x d D) m a e v
  have hsum : HasSum T (∑ k, T (R k)) := by
    have h := (hasSum_extend_zero R.injective).mpr (hasSum_fintype (T ∘ R))
    refine h.congr_fun fun e => ?_
    by_cases he : e ∈ Set.range R
    · obtain ⟨k,rfl⟩ := he
      exact (R.injective.extend_apply (T ∘ R) 0 k).symm
    · rw [Function.extend_apply' (f := R) _ _ _ he]
      have hz : g.C e.address (m,j.val,0) = 0 := not_not.mp (mt (support e) he)
      change g.C e.address (m,j.val,0) • _ = 0
      rw [hz, zero_smul]
  have hVac (k : Fin (dimension d m)) :
      T (R (.inl k)) = M (.inl k) (.inl j) •
        partnerSlotColumn Y (partnerLevelVacuum (k,lbl)) v := by
    have hcoeff : g.C (emptyEdge k).address (m,j.val,0) = M (.inl k) (.inl j) :=
      (read (.inl k)).symm
    change g.C (emptyEdge k).address (m,j.val,0) •
      PartnerWalk.output Y P (partnerBody x d D) m a (emptyEdge k) v = _
    exact congrArg₂ (· • ·) hcoeff
      ((output_emptyEdge P Y a k v).trans (partnerSlotColumn_address Y _ ha v))
  have hOut (k : κ) :
      T (R (.inr k)) = M (.inr k) (.inl j) •
        PartnerWalk.output Y P (partnerBody x d D) m a (gateEdge address valid k) v := by
    exact congrArg (fun z : ℂ => z •
      PartnerWalk.output Y P (partnerBody x d D) m a (gateEdge address valid k) v)
      (read (.inr k)).symm
  rw [Fintype.sum_sum_type] at hsum
  simp only [hVac, hOut] at hsum
  convert hsum using 1
  · rw [Fintype.sum_prod_type]
    simp_rw [partnerGateOfAddress_vacuum P address valid separated M hU hS hnon hactive,
      ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    congr 1
    let L := rawLevel P address valid hnon separated M hU hS hactive
    let _ := L.finite
    let f : κ × {b : Option D.Index // PartnerWalk.legal s m b} →
        (partnerBodyHilbert x d D).E := fun k =>
      L.gate (.inr k) (.inl (j,lbl)) •
        PartnerWalk.output Y P (partnerBody x d D) m (L.output k).carried (L.output k).edge v
    change (∑ k ∈ @Finset.univ L.Out L.finite, f k) = _
    have hu : @Finset.univ L.Out L.finite =
        (Finset.univ : Finset (κ × {b : Option D.Index // PartnerWalk.legal s m b})) := by
      ext k
      exact ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩
    calc
      _ = ∑ k : κ × {b : Option D.Index // PartnerWalk.legal s m b}, f k :=
        Finset.sum_congr hu fun _ _ => rfl
      _ = ∑ k : κ, ∑ b : {b : Option D.Index // PartnerWalk.legal s m b}, f (k,b) :=
        Fintype.sum_prod_type f
      _ = _ := by
        dsimp only [f, L, rawLevel]
        simp_rw [partnerGateOfAddress_nonempty P address valid separated M hU hS hnon hactive,
          ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rfl


end QG.Scalar.Microscopic
