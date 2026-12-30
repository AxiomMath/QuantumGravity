import QG.Canonical.Evolution
import QG.Scalar.Fields.Reconstruction.CausalMesh

/-! A zero-duration registered wait has the empty palindrome and zero phase. -/

noncomputable section

open Filter Set
open scoped ENNReal Matrix.Norms.Frobenius

namespace QG.Scalar.Integration

open ScalarModel

variable {c : Constants} {x : Realized c} {d : History} {i : ℕ}

/-- Every allowed partition of the empty interior has an empty index type.
All vacuum and amplified errors therefore vanish on that exact partition. -/
theorem phaseTest_of_emptyWait (w : Field x) (hI : ¬ (interior d i).Nonempty)
    (f h : ℝ → Amp) : PhaseTest w d i f h 0 := by
  intro M W ε hε
  refine ⟨1, zero_lt_one, fun P _ a b _ _ => Eventually.of_forall fun n =>
    Eventually.of_forall fun L => ?_⟩
  let _ : IsEmpty (Fin P.n) := ⟨fun j => hI ⟨P.node j,
    Fields.waitPartition_node_mem d i P j⟩⟩
  have hpal (v : Fin P.n → Amp) : palindrome w d i L P v = 1 := by
    have hn : P.n = 0 := by
      by_contra hn
      exact isEmptyElim (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin P.n)
    have he (g : Fin P.n → Op x.H) : List.ofFn g = [] :=
      List.length_eq_zero_iff.mp (by rw [List.length_ofFn, hn])
    simp [palindrome, he]
  have herror : bracketError w d i L P (a n) (b n) 0 = 0 := by
    simp [bracketError, hpal, cis]
  simp [herror, hε, ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)]

/-- The certified causal clause for an empty wait needs no nonempty-strip
Green construction. The zero source gives both Green solutions, and the
same ordered word test applies on every vacuum and reached idle input. -/
theorem causalPhase_on_emptyWait (w : Field x) (e : Canonical.Background x)
    (hI : ¬ (interior d i).Nonempty) (J K : Source) :
    ∃ f h r a, Canonical.SliceDual e d i J f ∧ Canonical.SliceDual e d i K h ∧
      Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) K r true ∧
      Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) K a false ∧
      PhaseTest w d i f h (sourcePair (Canonical.waitMetric e d i) J (r - a)) ∧
      ((∀ p ∈ locus J, ∀ q ∈ locus K,
        ¬ Reaches (Canonical.waitMetric e d i) (interior d i) p q ∧
        ¬ Reaches (Canonical.waitMetric e d i) (interior d i) q p) →
        sourcePair (Canonical.waitMetric e d i) J (r - a) = 0) := by
  have hGreen (ret : Bool) : Green c (Canonical.waitMetric e d i)
      (Canonical.waitScalar e d i) (interior d i) K 0 ret := by
    exact ⟨fun _ => ⟨contDiffOn_const, contDiffOn_const⟩, fun p hp => (hI ⟨p.1, hp⟩).elim⟩
  have hp : sourcePair (Canonical.waitMetric e d i) J ((0 : Source) - 0) = 0 := by
    simp [sourcePair, contract]
  refine ⟨0, 0, 0, 0, fun t ht => (hI ⟨t, ht⟩).elim,
    fun t ht => (hI ⟨t, ht⟩).elim, hGreen true, hGreen false, ?_, fun _ => hp⟩
  rw [hp]
  exact phaseTest_of_emptyWait w hI _ _

end QG.Scalar.Integration
