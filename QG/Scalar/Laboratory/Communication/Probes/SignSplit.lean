import QG.Scalar.Laboratory.Communication.Probes.SignedLists

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {m d e : ℕ} {a : Fin m → Bool}

/-- The two lists are disjoint and exhaustive even when one is empty. -/
structure SignSplit (a : Fin m → Bool) (d e : ℕ) where
  order : (Fin d ⊕ Fin e) ≃ Fin m
  out : ∀ i, a (order (.inl i)) = true
  removed : ∀ i, a (order (.inr i)) = false

theorem exists_signSplit (a : Fin m → Bool) :
    ∃ d e, d + e = m ∧ Nonempty (SignSplit a d e) := by
  classical
  let p (i : Fin m) := a i = true
  let out := (Fintype.equivFin {i : Fin m // p i}).symm
  let removed := (Fintype.equivFin {i : Fin m // ¬ p i}).symm
  let order := (Equiv.sumCongr out removed).trans (Equiv.sumCompl p)
  refine ⟨_, _, ?_, ⟨⟨order, ?_, ?_⟩⟩⟩
  · simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr order
  · intro i
    exact (out i).property
  · intro i
    change a (removed i).val = false
    simpa only [p, Bool.not_eq_true] using (removed i).property

namespace SignSplit

variable (P : SignSplit a d e)

def collect (q : Shell d × Shell e) : Shell m :=
  fun i => Sum.elim q.1 q.2 (P.order.symm i)

theorem frequency (q : Shell d × Shell e) :
    signedFrequency a (P.collect q) = (∑ i, ‖q.1 i‖) - ∑ i, ‖q.2 i‖ := by
  let term (i : Fin m) := labSplitLegSign (a i) * ‖P.collect q i‖
  calc
    signedFrequency a (P.collect q) = ∑ i : Fin d ⊕ Fin e, term (P.order i) :=
      (Fintype.sum_equiv P.order _ term (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_sum_type]
      simp [term, collect, P.out, P.removed, labSplitLegSign, Finset.sum_neg_distrib, sub_eq_add_neg]

theorem vector (q : Shell d × Shell e) :
    signedVector a (P.collect q) = (∑ i, q.1 i) - ∑ i, q.2 i := by
  let term (i : Fin m) := -(reflectLeg (a i) (P.collect q i))
  calc
    signedVector a (P.collect q) = ∑ i : Fin d ⊕ Fin e, term (P.order i) :=
      (Fintype.sum_equiv P.order _ term (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_sum_type]
      simp [term, collect, P.out, P.removed, reflectLeg, Finset.sum_neg_distrib, sub_eq_add_neg]

theorem inputs (s : Spins m) (f g : Amp) (q : Shell d × Shell e) :
    signedIncident a s f g (P.collect q) =
      conj (∏ i, f (q.1 i) (s (P.order (.inl i)))) * ∏ i, g (q.2 i) (s (P.order (.inr i))) := by
  let term (i : Fin m) := incident (a i) f g (P.collect q i) (s i)
  calc
    signedIncident a s f g (P.collect q) = ∏ i : Fin d ⊕ Fin e, term (P.order i) :=
      (Fintype.prod_equiv P.order _ term (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.prod_sum_type]
      simp [term, collect, P.out, P.removed, incident, map_prod]

end SignSplit

end QG.Scalar.Measurements.Laboratory
