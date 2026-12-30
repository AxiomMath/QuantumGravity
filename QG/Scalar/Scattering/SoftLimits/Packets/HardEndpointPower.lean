import QG.Scalar.Scattering.SoftLimits.Packets.HardDiagramCuts

/-! Apply the hard cuts to a description by active endpoint bijections. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel

open private incidentLines sum_incidentLines_card from QG.Scalar.Scattering.SoftLimits.Packets.HardDiagramCuts

private theorem owned_sum {A B T W : Type*} [Fintype A] [Fintype B] [DecidableEq T] [AddCommMonoid W]
    (a : A → T) (b : B → T) (t : T) (f : A → W) (g : B → W) :
    (∑ i : {i : A ⊕ B // Sum.elim a b i = t}, Sum.elim f g i.val) =
      (∑ i ∈ Finset.univ.filter (fun i => a i = t), f i) +
        ∑ i ∈ Finset.univ.filter (fun i => b i = t), g i := by
  let e := Equiv.subtypeSum (p := fun i : A ⊕ B => Sum.elim a b i = t)
  rw [← e.symm.sum_comp, Fintype.sum_sum_type]
  congr 1
  · change (∑ i : {i // a i = t}, f i.val) = _
    symm
    exact Finset.sum_subtype _ (fun i => by simp) f
  · change (∑ i : {i // b i = t}, g i.val) = _
    symm
    exact Finset.sum_subtype _ (fun i => by simp) g

private theorem sum_elim_one {A B : Type*} (i : A ⊕ B) :
    Sum.elim (fun _ => (1 : ℕ)) (fun _ => 1) i = 1 := by cases i <;> rfl

/-- With the active slots in bijection with the external and internal
endpoints, every surviving multi-vertex term reaches the hard error order. -/
theorem hard_ordered_endpoint_power {r s v : ℕ} {E : Type*} [Fintype E]
    {P : Set (Shell r)} {Q : Set (Shell s)} (h : Hard P Q)
    {p : Shell r} {q : Shell s} (hp : p ∈ P) (hq : q ∈ Q)
    (hsum : ∑ a, signedLegs p q a = 0)
    (hinOwner : Fin r → Fin v) (houtOwner : Fin s → Fin v) (src dst : E → Fin v)
    (ℓ : E → Four) (horder : ∀ e, src e < dst e)
    (hnull : ∀ e, minkowski (ℓ e) (ℓ e) = 0)
    {I O : Fin v → ℕ} (hI : ∀ t, 2 ≤ I t) (hO : ∀ t, 2 ≤ O t)
    (inSlots : ∀ t, Fin (I t) ≃ {i : Fin r ⊕ E // Sum.elim hinOwner dst i = t})
    (outSlots : ∀ t, Fin (O t) ≃ {i : Fin s ⊕ E // Sum.elim houtOwner src i = t})
    (hbal : ∀ t,
      (∑ i : Fin (I t), Sum.elim (fun i => nullVec (p i)) ℓ (inSlots t i).val) =
        ∑ i : Fin (O t), Sum.elim (fun i => nullVec (q i)) ℓ (outSlots t i).val)
    (hv : 2 ≤ v) :
    (r : ℤ) + s ≤ ∑ t, ((I t : ℤ) + O t - 2) := by
  let owner := Sum.elim hinOwner houtOwner
  have hin (t : Fin v) : I t =
      (Finset.univ.filter (fun i => hinOwner i = t)).card +
        (Finset.univ.filter (fun e => dst e = t)).card := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
      Fintype.card_fin, sum_elim_one, Nat.cast_id] using
      ((inSlots t).sum_comp (fun i => Sum.elim (fun _ => (1 : ℕ)) (fun _ => 1) i.val)).trans
        (owned_sum hinOwner dst t (fun _ => (1 : ℕ)) (fun _ => (1 : ℕ)))
  have hout (t : Fin v) : O t =
      (Finset.univ.filter (fun i => houtOwner i = t)).card +
        (Finset.univ.filter (fun e => src e = t)).card := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
      Fintype.card_fin, sum_elim_one, Nat.cast_id] using
      ((outSlots t).sum_comp (fun i => Sum.elim (fun _ => (1 : ℕ)) (fun _ => 1) i.val)).trans
        (owned_sum houtOwner src t (fun _ => (1 : ℕ)) (fun _ => (1 : ℕ)))
  have hconserve (t : Fin v) :
      (∑ i ∈ Finset.univ.filter (fun i => owner i = t), signedLegs p q i) +
        (∑ e ∈ Finset.univ.filter (fun e => dst e = t), ℓ e) =
          ∑ e ∈ Finset.univ.filter (fun e => src e = t), ℓ e := by
    have hb := ((inSlots t).sum_comp (fun i =>
      Sum.elim (fun i => nullVec (p i)) ℓ i.val)).symm.trans ((hbal t).trans
      ((outSlots t).sum_comp (fun i => Sum.elim (fun i => nullVec (q i)) ℓ i.val)))
    rw [owned_sum hinOwner dst t, owned_sum houtOwner src t] at hb
    have hs : signedLegs p q = Sum.elim (fun i => nullVec (p i)) (fun i => -nullVec (q i)) := by
      funext i
      cases i <;> rfl
    rw [hs, Finset.sum_subtype (p := fun i => owner i = t) _ (fun _ => by simp),
      owned_sum hinOwner houtOwner t, Finset.sum_neg_distrib]
    rw [add_right_comm, hb]
    abel
  have hc := hard_ordered_product_cycle_count h hp hq hsum owner src dst ℓ horder
    (fun t => (hI t).trans_eq (hin t)) (fun t => (hO t).trans_eq (hout t))
    hconserve hnull (by simpa using hv)
  refine (diagram_exponent_ge_external owner src dst horder hc).trans_eq ?_
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  exact_mod_cast (show diagramValence owner src dst t = I t + O t from by
    have hext : (Finset.univ.filter fun i => owner i = t).card =
        (Finset.univ.filter (fun i => hinOwner i = t)).card +
          (Finset.univ.filter (fun i => houtOwner i = t)).card := by
      have hh := owned_sum hinOwner houtOwner t (fun _ => (1 : ℕ)) (fun _ => (1 : ℕ))
      simp only [sum_elim_one, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
        Fintype.card_subtype, Nat.cast_id] at hh
      exact hh
    have hdisj : Disjoint (Finset.univ.filter fun e => src e = t)
        (Finset.univ.filter fun e => dst e = t) := by
      apply Finset.disjoint_left.mpr
      intro e hsrc hdst
      exact (horder e).ne ((Finset.mem_filter.mp hsrc).2.trans (Finset.mem_filter.mp hdst).2.symm)
    have he : incidentLines src dst t =
        (Finset.univ.filter fun e => src e = t) ∪ (Finset.univ.filter fun e => dst e = t) := by
      ext e
      simp [incidentLines]
    rw [diagramValence, hext, he, Finset.card_union_of_disjoint hdisj, hin, hout]
    omega)

end QG.Scalar.Scattering
