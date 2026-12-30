import QG.Scalar.Integration.Shapes.RegisteredShapeContactMix
import QG.Scalar.Integration.Shapes.RegisteredShapeContactLabels
import QG.Scalar.Integration.Shapes.RegisteredShapeContactExtension

/-! The finite contact acts on the address and the partner action on
the label of that same address. Both preserve the original level span. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Scalar.Microscopic
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open private bodyMatrix from QG.Scalar.Integration.Shapes.RegisteredShapeBodyAction
open private mix_vacuum mix_output legal_rows from QG.Scalar.Integration.Shapes.RegisteredShapeContactMix

set_option autoImplicit false
set_option maxHeartbeats 600000

private theorem label_commute {K : Hilbert} {ι Λ ν : Type} [Fintype ι] [Fintype Λ]
    (C T : Unitary K K) (A : ι → ι → ℂ) (N : Λ → Λ → ℂ) (W : ι → Λ → ν → K.E)
    (gate : ∀ i a v, C (W i a v) = ∑ j, A j i • W j a v)
    {v w : ν} (move : ∀ i a, T (W i a v) = ∑ b, N b a • W i b w) (i : ι) (a : Λ) :
    T (C (W i a v)) = C (T (W i a v)) := by
  simp only [gate, move, map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

private theorem label_orthogonal {K : Hilbert} {Λ ν : Type} [Fintype Λ] [DecidableEq Λ]
    (T : Unitary K K) (N : Λ → Λ → ℂ) (W : Λ → ν → K.E)
    (rows : ∀ a b, (∑ l, N a l * conj (N b l)) = if a = b then 1 else 0)
    {v w : ν} (move : ∀ a, T (W a v) = ∑ b, N b a • W b w)
    {u : K.E} (hu : ∀ a, ⟪W a v, u⟫_ℂ = 0) (a : Λ) :
    ⟪W a w, T u⟫_ℂ = 0 := by
  have inv : (∑ b, conj (N a b) • T (W b v)) = W a w := by
    simp only [move, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, mul_comm (conj (N a _)), rows]
    simp [ite_smul]
  rw [← inv, sum_inner]
  simp only [inner_smul_left, T.inner_map_map, hu, mul_zero, Finset.sum_const_zero]

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
    {s : IdleLaw.Setting} {d : Mesh s} {g : Gates F d}
    {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
    {Y : Walk x H g} {P : PartnerPorts.Data x H F d D}
    {V : Unitary x.H x.H} {M : D.Index → D.Index → ℂ}

variable {T : Unitary (partnerBodyHilbert x d D) (partnerBodyHilbert x d D)}
    (vacant : ∀ m j v, T (partnerBody x d D m j none v) = partnerBody x d D m j none (V v))
    (carried : ∀ m j i v, T (partnerBody x d D m j (some i) v) =
      ∑ l, M l i • partnerBody x d D m j (some l) (V v))
    (coherent : ∀ a, Amplitude a → ∃ b, Amplitude b ∧ V (x.F.expVec a) = x.F.expVec b ∧
      ∀ k, frequency c k ∉ PartnerSplit.partnerBand P → b k = a k)
    (packet : ∀ i, V (P.packet 0 i) = ∑ l, M l i • P.packet 0 l)

include vacant carried coherent packet in
/-- The contact commutes on every frame column and the partner action
takes the orthogonal complement of this level into itself. -/
theorem contact_level_action
    (rows : ∀ a b, ∑ l, M a l * conj (M b l) = if a = b then 1 else 0)
    (spectator : ∀ v : Y.slot.rem.E,
      (∃ w, V (Y.slot.V PartnerWalk.vacuumWord v) = Y.slot.V PartnerWalk.vacuumWord w) ∧
      (∃ w, V.symm (Y.slot.V PartnerWalk.vacuumWord v) = Y.slot.V PartnerWalk.vacuumWord w))
    (hs : 0 < spacing s) (v₀ : Y.slot.rem.E) (hv₀ : Y.slot.V PartnerWalk.vacuumWord v₀ = x.F.o)
    {m : ℕ} (L : PartnerLevelGate P g m) (labels : LevelLabels L)
    (separated : ∀ j, PartnerWalk.disjointLines P (L.output j).edge.word.val)
    (C : Unitary (partnerBodyHilbert x d D) (partnerBodyHilbert x d D))
    (gate : ∀ i v, let _ := L.finite
      C (levelColumn Y hs L i v) = ∑ j, L.gate j i • levelColumn Y hs L j v) :
    (∀ i v, T (C (levelColumn Y hs L i v)) = C (T (levelColumn Y hs L i v))) ∧
    ∀ u, (∀ i v, ⟪levelColumn Y hs L i v, u⟫_ℂ = 0) →
      ∀ i v, ⟪levelColumn Y hs L i v, T u⟫_ℂ = 0 := by
  let Λ := {a : Option D.Index // PartnerWalk.legal s m a}
  let N (b a : Λ) := bodyMatrix M b.val a.val
  obtain ⟨κ, fin, edge, q, A, qin, qout, matrix⟩ := labels
  let ι := Fin (dimension d m) ⊕ κ
  let W (i : ι) (a : Λ) := levelColumn Y hs L (q (i,a))
  let _ := L.finite
  have hC (i : ι) (a : Λ) (v : Y.slot.rem.E) :
      C (W i a v) = ∑ j, A j i • W j a v := by
    unfold W
    rw [gate, ← Equiv.sum_comp q, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    simp only [matrix, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hT {v w : Y.slot.rem.E}
      (hv : V (Y.slot.V PartnerWalk.vacuumWord v) = Y.slot.V PartnerWalk.vacuumWord w)
      (i : ι) (a : Λ) :
      T (W i a v) = ∑ b, N b a • W i b w := by
    cases i with
    | inl i =>
      simp only [W, qin, levelColumn, partnerLevelFrame_vacuum Y L.output hs]
      exact mix_vacuum vacant carried hv m i a
    | inr j =>
      have he (b : Λ) (u : Y.slot.rem.E) : W (.inr j) b u =
          PartnerWalk.output Y P (partnerBody x d D) m b.val (edge j) u := by
        obtain ⟨k, hq, hk, hl⟩ := qout j b
        unfold W levelColumn
        rw [hq, partnerLevelFrame_output Y L.output hs v₀ hv₀, hk, hl]
      obtain ⟨k, _, hk, _⟩ := qout j a
      have hsep := separated k
      rw [hk] at hsep
      simp_rw [he]
      exact mix_output vacant carried coherent packet hv m (edge j) hsep a
  constructor
  · intro r v
    obtain ⟨⟨i,a⟩, rfl⟩ := q.surjective r
    obtain ⟨w, hw⟩ := (spectator v).1
    exact label_commute C T A N W hC (hT hw) i a
  · intro u hu r w
    obtain ⟨⟨i,a⟩, rfl⟩ := q.surjective r
    obtain ⟨v, hv⟩ := (spectator w).2
    have hw : V (Y.slot.V PartnerWalk.vacuumWord v) = Y.slot.V PartnerWalk.vacuumWord w := by
      rw [← hv, V.apply_symm_apply]
    exact label_orthogonal T N (W i) (legal_rows rows m) (hT hw i)
      (fun b => hu (q (i,b)) v) a

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
