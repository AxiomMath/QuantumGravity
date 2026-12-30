import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorPartner

/-! Factor the actual stationary contact frame into finite rows and
legal carried labels without changing any outgoing edge. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Scalar.Microscopic
open scoped Classical Matrix

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open private gateEdge from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerGateEmbedding
open private exteriorPartnerLevel from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorPartner

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} {d : Mesh s} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
  {P : PartnerPorts.Data x H F d D} {g : Gates F d} {m : ℕ}

/-- The vacuum and outgoing frame indices are the unlabelled rows
paired with a legal carried label, with the same matrix on each label. -/
def LevelLabels (L : PartnerLevelGate P g m) : Prop :=
  let Λ := {a : Option D.Index // PartnerWalk.legal s m a}
  ∃ (κ : Type) (_ : Fintype κ) (a : κ → PartnerWalk.Edge d)
    (q : ((Fin (dimension d m) ⊕ κ) × Λ) ≃ (PartnerLevelRows d D m ⊕ L.Out))
    (M : (Fin (dimension d m) ⊕ κ) → (Fin (dimension d m) ⊕ κ) → ℂ),
    (∀ i l, q (.inl i,l) = .inl (i,l)) ∧
    (∀ j l, ∃ k, q (.inr j,l) = .inr k ∧ (L.output k).edge = a j ∧
      (L.output k).carried = l.val) ∧
    (∀ i j l t, L.gate (q (i,l)) (q (j,t)) = if l = t then M i j else 0)

private theorem levelLabels_ofAddress {κ : Type} [Fintype κ] [DecidableEq κ]
    (address : κ ↪ IdleLaw.Address) (valid : ∀ j, acceptable d m (address j))
    (separated : ∀ j, PartnerWalk.crossing s m (address j).1 →
      PartnerWalk.disjointLines P (address j).2.2)
    (M : Matrix (Fin (dimension d m) ⊕ κ) (Fin (dimension d m) ⊕ κ) ℂ)
    (hU : M ∈ Matrix.unitaryGroup (Fin (dimension d m) ⊕ κ) ℂ) (hS : Mᵀ = M)
    (hnon : ∀ j, (address j).2.2 ≠ 0)
    (hactive : ∀ j, ∃ k : Fin (dimension d m), g.C (address j) (m,k.val,0) ≠ 0) :
    LevelLabels (partnerGateOfAddress P address valid separated M hU hS hnon hactive) := by
  let Λ := {a : Option D.Index // PartnerWalk.legal s m a}
  let q := Equiv.sumProdDistrib (Fin (dimension d m)) κ Λ
  refine ⟨κ, inferInstance, gateEdge address valid, q, M, fun _ _ => rfl, ?_, ?_⟩
  · intro j l
    exact ⟨(j, l), rfl, rfl, rfl⟩
  · intro i j l t
    change stationaryLabeledContact Λ M (q.symm (q (i,l))) (q.symm (q (j,t))) = _
    simpa only [Equiv.symm_apply_apply] using stationaryLabeledContact_read M i j l t

variable (G : StationaryContactData d) (A : Allocation d)

private theorem stationaryGroundLabels : LevelLabels (stationaryPartnerGroundLevel P G A (F := F)) := by
  let Λ := {a : Option D.Index // PartnerWalk.legal s 0 a}
  let outgoing : Fin 0 × Λ ≃ Fin 0 :=
    ⟨Prod.fst, Fin.elim0, fun p => p.1.elim0, fun i => i.elim0⟩
  let q := (Equiv.sumProdDistrib (Fin (dimension d 0)) (Fin 0) Λ).trans
    (Equiv.sumCongr (Equiv.refl _) outgoing)
  let M : Matrix (Fin (dimension d 0) ⊕ Fin 0) (Fin (dimension d 0) ⊕ Fin 0) ℂ := 1
  refine ⟨Fin 0, inferInstance, Fin.elim0, q, M, fun _ _ => rfl, fun j => j.elim0, ?_⟩
  rintro (i | i) (j | j) l t
  · change (1 : Matrix (PartnerLevelRows d D 0 ⊕ Fin 0) (PartnerLevelRows d D 0 ⊕ Fin 0) ℂ)
      (.inl (i,l)) (.inl (j,t)) = if l = t then M (.inl i) (.inl j) else 0
    by_cases hl : l = t <;> simp [M, Matrix.one_apply, hl]
  · exact j.elim0
  · exact i.elim0
  · exact i.elim0

private theorem stationaryPartnerLabels
    (separated : ∀ m (j : Fin (dimension d m)) (a : IdleLaw.Address),
      PartnerWalk.crossing s m a.1 → (stationaryGates G A F).C a (m,j.val,0) ≠ 0 →
      PartnerWalk.disjointLines P a.2.2)
    (τ : ℕ → ℝ) (hτ : ∀ m, τ m ∈ Set.Icc 0 1) (m : ℕ) :
    LevelLabels (stationaryPartnerLevels P G A separated τ hτ m) := by
  unfold stationaryPartnerLevels
  split
  · unfold stationaryPartnerOrdinaryLevel
    apply levelLabels_ofAddress
  · split
    · unfold stationaryPartnerTerminalLevel
      apply levelLabels_ofAddress
    · split
      · unfold stationaryPartnerFallbackLevel
        apply levelLabels_ofAddress
      · rename_i hm
        have hz := Nat.eq_zero_of_not_pos hm
        subst m
        exact stationaryGroundLabels (P := P) G A

variable (B : StationaryPartnerDesign P) (E : ExteriorFallbackMargins d)
  (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7/2 : ℝ) * spacing s ≤ threshold s)

/-- All exterior-completed stationary contact blocks preserve the same
legal carried label on the actual vacuum and outgoing frames. -/
theorem stationaryExterior_level_labels
    (τ : ℕ → ℝ) (hτ : ∀ m, τ m ∈ Set.Icc 0 1) (m : ℕ) :
    LevelLabels (stationaryExteriorPartnerLevels G A B E hmargin τ hτ m) := by
  unfold stationaryExteriorPartnerLevels
  split
  · unfold exteriorPartnerLevel
    apply levelLabels_ofAddress
  · exact stationaryPartnerLabels G A
      (stationaryPartnerCrossing_disjoint P G A B.lengthPositive B.ordinaryPorts
        B.partnerLower B.partnerUpper) τ hτ m

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
