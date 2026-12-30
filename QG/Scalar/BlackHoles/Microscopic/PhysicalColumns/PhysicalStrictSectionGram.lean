import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictEffectOperatorBound
import QG.Scalar.BlackHoles.Evaporation.Observations.SlotNumberRead

/-! Word separation and chargewise synthesis for the original measured sections. -/

noncomputable section

open MeasureTheory
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalStrictSectionGram

open QG.Scalar.Evaporation.ClockEntangledMean (GridWord)

/-- The original words, in reverse chronological order. -/
def strictWords {J : Finset ℕ} {u t : J} :
    StrictMixerPath GridWord u t → List IdleLaw.Word
  | .nil => []
  | .snoc p _ a => a.val :: strictWords p

/-- With terminal charge fixed, the last word recovers the preceding
charge by its exact debit. Repeating this recovers the whole path. -/
theorem strictWords_injective {J : Finset ℕ} {u t : J} :
    Function.Injective (strictWords (u := u) (t := t)) := by
  intro p q h
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | snoc => cases h
  | @snoc v t p hp a ih =>
    cases q with
    | nil => cases h
    | @snoc w _ q hq b =>
      have he : a.val = b.val := (List.cons.inj h).1
      have hvw : v = w := by
        apply Subtype.ext
        have ha := a.property
        have hb := b.property
        rw [← he] at hb
        exact (Nat.sub_add_cancel ha.1).symm.trans
          ((congrArg (· + index a.val) (ha.2.trans hb.2.symm)).trans (Nat.sub_add_cancel hb.1))
      subst w
      have hab : a = b := Subtype.ext he
      subst b
      rw [ih (List.cons.inj h).2]

/-- Read the finite timed word record backwards, dropping empty slots. -/
def readStrictWords (N : ℕ) (words : ℕ → IdleLaw.Word) : List IdleLaw.Word :=
  (((List.range N).reverse).map words).filter (· ≠ 0)

open QG.Scalar.Evaporation.ClockFiniteColumns (BodyDim)

variable {s : IdleLaw.Setting} {d : Mesh s} {D : Allocation d} {J : Finset ℕ}
  {frame : Measure Mat3} {fibre : QG.Scalar.Evaporation.ClockTest → Hilbert}
  (P : QG.Scalar.Microscopic.PhysicalStrictInstalledMenu.FrontierClock D J frame fibre) (j : QG.Scalar.Evaporation.ClockTest) (r : J)

local notation "Dim" => BodyDim d (J := J)

/-- Distinct accepted visiting histories disagree at a common tested
physical slot mode whenever the timed words read the original strict
paths and their occupied bins lie in the tested set. -/
theorem exists_tested_mode_ne {t : J} (N : ℕ) (test : Set QG.Scalar.Evaporation.SlotMode)
    (words : PhysicalStrictOmission.HistoryAt P.family t → ℕ → IdleLaw.Word)
    (hword : ∀ (i : P.EffectVisitors j r t),
      readStrictWords N (words i.val) = strictWords (P.path j t i.val))
    (htest : ∀ (i : P.EffectVisitors j r t) k, k < N →
      ∀ b ∈ (words i.val k).support, ∃ hb : 0 < b.2, (k, ⟨b, hb⟩) ∈ test)
    {i l : P.EffectVisitors j r t} (hne : i ≠ l) :
    ∃ q ∈ test, words i.val q.1 q.2.val ≠ words l.val q.1 q.2.val := by
  by_contra! h
  apply hne
  apply Subtype.ext
  apply P.path_injective j t
  apply strictWords_injective
  rw [← hword i, ← hword l, readStrictWords, readStrictWords]
  congr 1
  apply List.map_congr_left
  intro k hk
  have hk' := List.mem_range.mp (List.mem_reverse.mp hk)
  ext b
  by_cases hi : b ∈ (words i.val k).support
  · obtain ⟨hb, hq⟩ := htest i k hk' b hi
    exact h (k, ⟨b, hb⟩) hq
  by_cases hl : b ∈ (words l.val k).support
  · obtain ⟨hb, hq⟩ := htest l k hk' b hl
    exact h (k, ⟨b, hb⟩) hq
  rw [Finsupp.notMem_support_iff.mp hi, Finsupp.notMem_support_iff.mp hl]

open PhysicalStrictOmission (History frontier mem_frontier_succ extend)

private theorem frontier_words_allocated {u : J}
    (stop : History u → Prop) (N : ℕ) (p q : History u) (hq : q ∈ frontier D stop N p)
    (hp : ∀ a ∈ strictWords p.2, ∀ b ∈ a.support, ∃ v : J, b ∈ D.I v.val) :
    ∀ a ∈ strictWords q.2, ∀ b ∈ a.support, ∃ v : J, b ∈ D.I v.val := by
  induction N generalizing p with
  | zero =>
    have he : q = p := Finset.mem_singleton.mp hq
    subst q
    exact hp
  | succ N ih =>
    rcases (mem_frontier_succ D stop N p q).mp hq with ⟨_, rfl⟩ | ⟨_, e, hq⟩
    · exact hp
    · apply ih (extend D p e) hq
      intro a ha b hb
      change a ∈ e.val.val :: strictWords p.2 at ha
      rcases List.mem_cons.mp ha with he | he
      · subst a
        exact ⟨p.1, e.val.property.1 hb⟩
      · exact hp a he b hb

/-- Each occupied bin in a recorded strict word comes from the original
allocation at some source level of the finite grid. -/
theorem timedWord_bin_allocated {t : J} {i : PhysicalStrictOmission.HistoryAt P.family t}
    {N : ℕ} {words : ℕ → IdleLaw.Word}
    (hword : readStrictWords N words = strictWords (P.path j t i))
    {k : ℕ} (hk : k < N) {b : Bin} (hb : b ∈ (words k).support) :
    ∃ v : J, b ∈ D.I v.val := by
  have hnonzero : words k ≠ 0 := by
    intro h
    simp [h] at hb
  have hmem : words k ∈ readStrictWords N words := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_map_of_mem (List.mem_reverse.mpr (List.mem_range.mpr hk)), by simpa using hnonzero⟩
  let q : History P.start := ⟨t, P.path j t i⟩
  have hq : q ∈ P.family := by
    change (⟨t, PhysicalStrictOmission.pathAt i⟩ : History P.start) ∈ P.family
    rw [PhysicalStrictOmission.pathAt_history]
    exact i.val.property
  rw [hword] at hmem
  exact frontier_words_allocated (D := D) P.stop P.depth ⟨P.start, .nil⟩ q hq
    (by simp [strictWords]) (words k) hmem b hb

/-- A legal timed word uses only positive modes. A test covering the
allocated bins during the recorded horizon covers each occupied bin. -/
theorem timedWord_support_in_test {t : J} {i : PhysicalStrictOmission.HistoryAt P.family t}
    {N : ℕ} {words : ℕ → IdleLaw.Word} {test : Set QG.Scalar.Evaporation.SlotMode}
    (hword : readStrictWords N words = strictWords (P.path j t i))
    (hcover : ∀ k < N, ∀ (v : J) b (hb : 0 < b.2), b ∈ D.I v.val → (k, ⟨b, hb⟩) ∈ test)
    {k : ℕ} (hk : k < N) {b : Bin} (hb : b ∈ (words k).support) :
    ∃ hb : 0 < b.2, (k, ⟨b, hb⟩) ∈ test := by
  obtain ⟨v, hv⟩ := timedWord_bin_allocated P j hword hk hb
  have hp := ((D.bands v.val b).mp hv).1
  exact ⟨hp, hcover k hk v b hp hv⟩

section Projection

open QG.Canonical QG.Recognition

private theorem norm_sum_sq_of_orthogonal {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : ι → E) (horth : ∀ i k, i ≠ k → ⟪v i, v k⟫_ℂ = 0) :
    ‖∑ i, v i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  suffices h : ∀ I : Finset ι, ‖∑ i ∈ I, v i‖ ^ 2 = ∑ i ∈ I, ‖v i‖ ^ 2 from h _
  intro I
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have ho : ⟪v i, ∑ k ∈ I, v k⟫_ℂ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun k hk => horth i k (fun h => hi (h ▸ hk))
    simp only [Finset.sum_insert hi]
    rw [← ih]
    simpa only [← pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho

private theorem projection_apply_norm_le {K : Hilbert} (A : Op K)
    (hA : Body.project A) (v : K.E) : ‖A v‖ ≤ ‖v‖ := by
  have h : IsStarProjection A := ⟨hA.2, hA.1⟩
  exact (A.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) h.norm_le)

/-- A per-history total squared norm of the incident columns pays
their synthesis bound without any orthogonality within a history. -/
theorem incidentSynthesis_le_of_sum_norm_sq {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : ι → E) (c : ι → ℂ) {M : ℝ} (hM : (∑ a, ‖v a‖ ^ 2) ≤ M) :
    ‖∑ a, c a • v a‖ ^ 2 ≤ M * ∑ a, ‖c a‖ ^ 2 := by
  calc
    _ ≤ (∑ a, ‖c a‖ * ‖v a‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [norm_smul] using norm_sum_le (s := Finset.univ) (f := fun a => c a • v a)
    _ ≤ (∑ a, ‖c a‖ ^ 2) * (∑ a, ‖v a‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ _ := by
      rw [mul_comm M]
      exact mul_le_mul_of_nonneg_left hM (by positivity)

variable {c : Constants} (x : Realized c) (H : Harmonics) (hs : 0 < spacing s)

/-- The literal physical number projection for a finite timed history.
The occupation outside the tested modes is unrestricted. -/
def timedWordProjection (test : Set QG.Scalar.Evaporation.SlotMode) (words : ℕ → IdleLaw.Word) : Op x.H :=
  QG.Scalar.Evaporation.slotNumberProjection x H d hs test (fun q => words q.1 q.2.val)

private theorem timedWordProjection_inner_eq_zero (test : Set QG.Scalar.Evaporation.SlotMode)
    (u v : ℕ → IdleLaw.Word) {q : QG.Scalar.Evaporation.SlotMode} (hq : q ∈ test) (hne : u q.1 q.2.val ≠ v q.1 q.2.val)
    (a b : x.H.E) :
    ⟪timedWordProjection (d := d) x H hs test u a, timedWordProjection (d := d) x H hs test v b⟫_ℂ = 0 := by
  have he := (QG.Scalar.Evaporation.slotNumberProjection_project x H d hs test (fun q => u q.1 q.2.val)).1
  have ho := QG.Scalar.Evaporation.slotNumberProjection_orthogonal x H d hs test test
    (fun q => u q.1 q.2.val) (fun q => v q.1 q.2.val) hq hq hne
  rw [← ContinuousLinearMap.adjoint_inner_right]
  unfold timedWordProjection
  change (QG.Scalar.Evaporation.slotNumberProjection x H d hs test (fun q => u q.1 q.2.val)).adjoint =
    QG.Scalar.Evaporation.slotNumberProjection x H d hs test (fun q => u q.1 q.2.val) at he
  rw [he]
  change ⟪a, (QG.Scalar.Evaporation.slotNumberProjection x H d hs test (fun q => u q.1 q.2.val) *
    QG.Scalar.Evaporation.slotNumberProjection x H d hs test (fun q => v q.1 q.2.val)) b⟫_ℂ = 0
  rw [ho, zero_apply, inner_zero_right]

/-- A common placed read of the physical word projections supplies
the section synthesis budget. The actual terminal charge projection
and the read are contractive after the histories are summed. Only
the incident synthesis on each single history is charged. -/
theorem effectSectionBound_of_timedWordRead
    (N : J → ℕ) (test : J → Set QG.Scalar.Evaporation.SlotMode)
    (words : ∀ t, PhysicalStrictOmission.HistoryAt P.family t → ℕ → IdleLaw.Word)
    (hword : ∀ t (i : P.EffectVisitors j r t),
      readStrictWords (N t) (words t i.val) = strictWords (P.path j t i.val))
    (htest : ∀ t (i : P.EffectVisitors j r t) k, k < N t →
      ∀ b ∈ (words t i.val k).support, ∃ hb : 0 < b.2, (k, ⟨b, hb⟩) ∈ test t)
    (charge : J → Set Four) (hcharge : ∀ t, MeasurableSet (charge t))
    (read : ∀ t, x.H.E →L[ℂ] (P.spectator j t).E) (hread : ∀ t, ‖read t‖ ≤ 1)
    (v : ∀ t, PhysicalStrictOmission.HistoryAt P.family t → Fin (Dim P.start) → x.H.E)
    (hinstalled : ∀ t (i : P.EffectVisitors j r t) a, P.sections j t i.val a =
      read t (x.F.charge.P (charge t) (timedWordProjection (d := d) x H hs (test t) (words t i.val) (v t i.val a))))
    {M : ℝ} (hM : ∀ t (i : P.EffectVisitors j r t) (z : Fin (Dim P.start) → ℂ),
      ‖∑ a, z a • timedWordProjection (d := d) x H hs (test t) (words t i.val) (v t i.val a)‖ ^ 2 ≤
        M * ∑ a, ‖z a‖ ^ 2) :
    P.EffectSectionBound j r M := by
  intro t z
  let Q := x.F.charge.P (charge t)
  let A (i : P.EffectVisitors j r t) := timedWordProjection (d := d) x H hs (test t) (words t i.val)
  let w (i : P.EffectVisitors j r t) := ∑ a, z i a • v t i.val a
  have hQ : Body.project Q := ⟨x.F.charge.symm _ (hcharge t), by
    change x.F.charge.P (charge t) * x.F.charge.P (charge t) = x.F.charge.P (charge t)
    rw [← x.F.charge.inter _ _ (hcharge t) (hcharge t), Set.inter_self]⟩
  have ho (i l : P.EffectVisitors j r t) (hne : i ≠ l) : ⟪A i (w i), A l (w l)⟫_ℂ = 0 := by
    obtain ⟨q, hq, hdiff⟩ := exists_tested_mode_ne P j r (N t) (test t) (words t)
      (hword t) (htest t) hne
    exact timedWordProjection_inner_eq_zero x H hs (test t) _ _ hq hdiff _ _
  calc
    _ = ‖read t (Q (∑ i, A i (w i)))‖ ^ 2 := by
      simp only [map_sum, map_smul, w, A, Q, hinstalled]
    _ ≤ ‖∑ i, A i (w i)‖ ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      refine ((read t).le_opNorm _).trans ?_
      exact (mul_le_of_le_one_left (norm_nonneg _) (hread t)).trans (projection_apply_norm_le Q hQ _)
    _ = ∑ i, ‖A i (w i)‖ ^ 2 := norm_sum_sq_of_orthogonal _ ho
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        simpa only [A, w, map_sum, map_smul] using hM t i (z i)

end Projection

end QG.Scalar.Microscopic.PhysicalStrictSectionGram
