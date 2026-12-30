import QG.Scalar.Fields.Peierls.WaitPeierlsRealization

/-! The causal phase on both signs and on a zero-duration wait. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry

variable {c : Constants} {x : Realized c}

private theorem partition_count_eq_zero_of_empty {I : Set ℝ} (hI : ¬ I.Nonempty)
    (P : ScalarModel.Partition I) : P.n = 0 := by
  by_contra hn
  have hp : 0 < P.n := Nat.pos_of_ne_zero hn
  have hEnds : P.edge 0 = P.edge P.n := by
    rw [P.ends.1,P.ends.2,Set.not_nonempty_iff_eq_empty.mp hI,Real.sInf_empty,Real.sSup_empty]
  have hstep : ∀ k < P.n, P.edge k < P.edge (k + 1) :=
    fun k hk => (P.ordered ⟨k,hk⟩).1.trans (P.ordered ⟨k,hk⟩).2
  have hIncr : ∀ k ≤ P.n, P.edge 0 ≤ P.edge k := by
    intro k
    induction k with
    | zero => exact fun _ => le_rfl
    | succ k ih =>
      intro hk
      exact (ih (Nat.le_of_succ_le hk)).trans (hstep k (Nat.lt_of_succ_le hk)).le
  have hlast := hstep (P.n - 1) (Nat.sub_lt hp Nat.one_pos)
  rw [Nat.sub_add_cancel hp,← hEnds] at hlast
  exact (not_lt_of_ge (hIncr (P.n - 1) (Nat.sub_le ..))) hlast

private theorem phaseTest_empty (w : Field x) (d : History) (i : ℕ)
    (hI : ¬ (interior d i).Nonempty) (f g : ℝ → Amp) : PhaseTest w d i f g 0 := by
  intro M W ε hε
  refine ⟨1,zero_lt_one,?_⟩
  intro P _ a b _ _
  have hn := partition_count_eq_zero_of_empty hI P
  have hPal (L : ℝ) (v : Fin P.n → Amp) : palindrome w d i L P v = 1 := by
    unfold palindrome
    have he : ∀ α : Type, ∀ u : Fin P.n → α, List.ofFn u = [] :=
      fun _ u => List.length_eq_zero_iff.mp (List.length_ofFn.trans hn)
    rw [he]
    simp
  have hbr (L : ℝ) (u v : Fin P.n → Amp) : bracketError w d i L P u v 0 = 0 := by
    simp [bracketError,hPal,cis]
  refine Filter.Eventually.of_forall fun n => Filter.Eventually.of_forall fun L => ?_
  dsimp only
  rw [hbr]
  refine ⟨by simpa using hε,?_⟩
  intro R _ v _
  simpa using (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε))

private theorem green_empty (g : Metric4) (φ : Function4) {I : Set ℝ}
    (hI : ¬ I.Nonempty) (K : Source) (b : Bool) : Green c g φ I K 0 b := by
  rw [Set.not_nonempty_iff_eq_empty.mp hI]
  refine ⟨fun n => ?_,fun p hp => False.elim hp⟩
  simp

/-- Finite dependence and the marked characteristic functions on the same matched
background give the canonical causal phase on every signed stored wait.
The empty interval has zero Green columns and the identity phase. -/
theorem EinsteinFlow.causalPhase_of_characteristics (F : EinsteinFlow c) :
    ∃ r > 0, r ≤ F.base.radius ∧ ∃ δ > 0, δ ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧
      ∀ {x : Realized c} (w : Field x) (e : Canonical.Background x),
        e.flow = F.flow → e.lift = F.base.lift → e.radius ≤ r → e.small ≤ δ → e.time ≤ τ →
        ∀ S : History → Tangent, Canonical.Linearizes e S → MarkedCharacteristics w e S →
          Canonical.FiniteDependence e → Canonical.CausalPhase w e := by
  obtain ⟨r,hr,hrB,δ,hδ,hδF,τ,hτ,hτF,hPhase⟩ := EinsteinFlow.wait_phase_of_characteristics F
  refine ⟨r,hr,hrB,δ,hδ,hδF,τ,hτ,hτF,?_⟩
  intro x w e hFlow hl hrad hsmall htime S hS hChar hDep
  refine ⟨hDep,?_⟩
  intro d hd i hi g φ I J K hJ hK
  by_cases hI : I.Nonempty
  · obtain ⟨jr,ja,kr,ka,_,_,hkr,hka,_,_,_,_,f,h,hf,hh,hP,hZero⟩ :=
      hPhase w e hFlow hl hrad hsmall htime S hS hChar hd hi J K hJ hK hI
    exact ⟨f,h,kr,ka,hf,hh,hkr,hka,hP,hZero⟩
  · have hf : Canonical.SliceDual e d i J 0 := fun t ht => (hI ⟨t,ht⟩).elim
    have hh : Canonical.SliceDual e d i K 0 := fun t ht => (hI ⟨t,ht⟩).elim
    have hzero : sourcePair g J ((0 : Source) - 0) = 0 := by
      simp [sourcePair,contract]
    refine ⟨0,0,0,0,hf,hh,green_empty g φ hI K true,green_empty g φ hI K false,?_,fun _ => hzero⟩
    rw [hzero]
    exact phaseTest_empty w d i hI 0 0

end QG.Scalar.Fields
