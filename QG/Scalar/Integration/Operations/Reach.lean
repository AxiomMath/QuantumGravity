import QG.Canonical.OperatedLimits
import QG.Witness.Condition
import QG.Witness.Processing

/-! Conditional states and comparisons of the actual instrument laws, on the full record
and with an arbitrary idle. -/

noncomputable section

open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace QG.Scalar.Integration

open QG.ScalarModel QG.Recognition QG.Witness QG.Approximation
open QG.Canonical

variable {H K L : Hilbert}

/-- One posterior represents every pullback through the event. A null
event has zero unnormalized reading on all tests. -/
theorem reachedOperation (M : Operation H K) (ρ : State H) :
    (M.probability ρ = 0 ∧ ∀ B, ρ.read (M.pull B) = 0) ∨
      ∃ τ : State K, M.conditionalState ρ τ := by
  rcases (probabilityBounds M ρ).1.eq_or_lt with h | h
  · exact Or.inl ⟨h.symm, zeroProbability M ρ h.symm⟩
  · exact Or.inr (conditionalOfPositive M ρ h)

theorem transportReached (H : Hilbert) : Transport.reached H := by
  intro ρ M
  rcases reachedOperation M ρ with ⟨h, hz⟩ | ⟨τ, hτ⟩
  · exact Or.inl ⟨h, fun t A => hz (Transport.followEvents t A)⟩
  · exact Or.inr ⟨τ, hτ, fun t A => hτ.2 (Transport.followEvents t A)⟩

theorem reachedPosteriorUnique {M : Operation H K} {ρ : State H} {τ σ : State K}
    (hτ : M.conditionalState ρ τ) (hσ : M.conditionalState ρ σ) : SameState τ σ := by
  intro B
  exact (smul_right_injective ℂ hτ.1.ne') ((hτ.2 B).symm.trans (hσ.2 B))

/-- The same posterior works for suffixes that change the output
Hilbert space. Both identities keep the probability of the earlier event. -/
theorem reachedThroughSuffix (M : Operation H K) (ρ : State H) :
    (M.probability ρ = 0 ∧ ∀ (L : Hilbert) (P : Operation K L) B,
      ρ.read (M.pull (P.pull B)) = 0) ∨
      ∃ τ : State K, M.conditionalState ρ τ ∧ ∀ (L : Hilbert) (P : Operation K L) B,
        ρ.read (M.pull (P.pull B)) = M.probability ρ • τ.read (P.pull B) := by
  rcases reachedOperation M ρ with ⟨h, hz⟩ | ⟨τ, hτ⟩
  · exact Or.inl ⟨h, fun _ P B => hz (P.pull B)⟩
  · exact Or.inr ⟨τ, hτ, fun _ P B => hτ.2 (P.pull B)⟩

/-- Any Borel event of the actual extended instrument can be conditioned,
including an event that records failure or a default. -/
theorem idleEventReached {R S Y : Type} [Countable R] [MeasurableSpace S] [MeasurableSpace Y]
    [StandardBorelSpace S] [StandardBorelSpace Y]
    (I : Instrument H K S Y) (s : S) (D : Set Y) (ρ : State (joint H R)) :
    let M := (extendInstrument R I).event s D
    (M.probability ρ = 0 ∧ ∀ (L : Hilbert) (P : Operation (joint K R) L) B,
      ρ.read (M.pull (P.pull B)) = 0) ∨
      ∃ τ : State (joint K R), M.conditionalState ρ τ ∧
        ∀ (L : Hilbert) (P : Operation (joint K R) L) B,
          ρ.read (M.pull (P.pull B)) = M.probability ρ • τ.read (P.pull B) :=
  reachedThroughSuffix _ ρ

/-- Normalize two non-null operations only after estimating their
unnormalized readings. The estimate applies through any common event. -/
theorem conditionedOperationSuffix {M N : Operation H K} {ρ σ : State H}
    {τ υ : State K} {p δ : ℝ} (hp : 0 < p) (hM : p ≤ M.probability ρ)
    (hτ : M.conditionalState ρ τ) (hυ : N.conditionalState σ υ)
    (h : ∀ B : Op K, ‖B‖ ≤ 1 → ‖ρ.read (M.pull B) - σ.read (N.pull B)‖ ≤ δ)
    (P : Operation K L) {B : Op L} (hB : ‖B‖ ≤ 1) :
    ‖τ.read (P.pull B) - υ.read (P.pull B)‖ ≤ 2 * δ / p := by
  apply (predualBound τ υ zero_lt_one ((pullNorm P B).trans hB)).trans
  rw [one_mul]
  apply conditionEstimate hp hM
  intro A hA
  rw [← hτ.2 A, ← hυ.2 A]
  exact h A hA

/-- Integrate a per-record comparison on the ensemble actually reached
by the earlier operations. The next test may read both old and new
records against the output state. -/
theorem advanceReadingBound {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] (V : Ensemble H X)
    (I J : Instrument H K X Y) {error : X → ℝ} (he : Integrable error V.law)
    (h : ∀ᵐ x ∂V.law, ReadingBound (outcome I x (V.state x)) (outcome J x (V.state x)) (error x)) :
    ReadingBound (advance V I) (advance V J) (∫ x, error x ∂V.law) := by
  apply readingBoundOfSimple
  intro A hA
  have hInt (P : Instrument H K X Y) :
      Integrable (fun x => (V.state x).read (partitionPull P A x)) V.law := by
    let _ : IsProbabilityMeasure V.law := V.normalized
    exact Integrable.of_bound (measurableRead V.readings (partitionMeas P A)).aestronglyMeasurable 1
      (ae_of_all _ fun x => (readBound _ _).trans (partitionBound P A hA x))
  simp only [Ensemble.evaluate, partitionRead I A V, partitionRead J A V]
  rw [← integral_sub (hInt I) (hInt J)]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae ((hInt I).sub (hInt J)).norm he ?_)
  filter_upwards [h] with x hx
  have hA' (u v : K.E) : Measurable fun y => ⟪u, A (x, y) v⟫_ℂ :=
    ((A.map fun T : Op K => ⟪u, T v⟫_ℂ).measurable).comp measurable_prodMk_left
  change ‖(V.state x).read (sampled I A id x) - (V.state x).read (sampled J A id x)‖ ≤ error x
  rw [sampledRead, sampledRead]
  exact hx (fun y => A (x, y)) hA' (fun y => hA (x, y))

/-- Two adaptive runs with the same port and record types. Both
instruments at each step describe their whole outcome, including
failure and default records. -/
inductive AdaptivePair : (H : Hilbert) → (X : Type) →
    [MeasurableSpace X] → [StandardBorelSpace X] →
    (L : Hilbert) → (Z : Type) → [MeasurableSpace Z] → [StandardBorelSpace Z] → ℕ → Type 1 where
  | done {H : Hilbert} {X : Type} [MeasurableSpace X] [StandardBorelSpace X] :
      AdaptivePair H X H X 0
  | step {H K L : Hilbert} {X Y Z : Type}
      [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
      [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace Z]
      {n : ℕ} (actual compared : Instrument H K X Y)
      (tail : AdaptivePair K (X × Y) L Z n) : AdaptivePair H X L Z (n + 1)

namespace AdaptivePair

variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
    [StandardBorelSpace X] [StandardBorelSpace Z] {n : ℕ}

def actual (P : AdaptivePair H X L Z n) : Adaptive H X L Z n := by
  induction P with
  | done => exact .done
  | step I _ _ tail => exact .step I tail

def compared (P : AdaptivePair H X L Z n) : Adaptive H X L Z n := by
  induction P with
  | done => exact .done
  | step _ J _ tail => exact .step J tail

/-- A step is tested on the ensemble reached by the comparison prefix,
with its entire record law. No conditioning or lower mass bound is used. -/
def ReachedTests (P : AdaptivePair H X L Z n) : Ensemble H X → (ℕ → ℝ) → Prop := by
  induction P with
  | done => exact fun _ _ => True
  | step I J _ tail =>
    exact fun W d => ReadingBound (advance W I) (advance W J) (d 0) ∧
      tail (advance W J) (fun j => d (j + 1))

def idle (P : AdaptivePair H X L Z n) (R : Type) [Countable R] :
    AdaptivePair (joint H R) X (joint L R) Z n := by
  induction P with
  | done => exact .done
  | step I J _ tail => exact .step (extendInstrument R I) (extendInstrument R J) tail

/-- The comparison prefix supplies the test ensemble and the actual
suffix propagates that step's error. -/
theorem telescope (P : AdaptivePair H X L Z n) {W : Ensemble H X}
    {d : ℕ → ℝ} (h : P.ReachedTests W d) :
    ReadingBound (P.actual.run W) (P.compared.run W) (∑ j ∈ Finset.range n, d j) := by
  induction P generalizing d with
  | done =>
    intro A _ _
    simp [actual, compared, Adaptive.run]
  | @step F G L X Y Z _ _ _ _ _ _ n I J P ih =>
    change ReadingBound (P.actual.run (advance W I)) (P.compared.run (advance W J)) _
    change ReadingBound (advance W I) (advance W J) (d 0) ∧
      P.ReachedTests (advance W J) (fun j => d (j + 1)) at h
    intro A hA hB
    rw [Finset.sum_range_succ', add_comm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ ((P.actual.run (advance W J)).evaluate A) _).trans
      (add_le_add ((h.1.follow P.actual) A hA hB) ((ih h.2) A hA hB))

/-- An earlier whole law may also vary. Its discrepancy is propagated
through the actual run before adding the reached step errors. -/
theorem telescopeFrom (P : AdaptivePair H X L Z n) {V W : Ensemble H X}
    {δ : ℝ} {d : ℕ → ℝ} (h₀ : ReadingBound V W δ) (h : P.ReachedTests W d) :
    ReadingBound (P.actual.run V) (P.compared.run W) (δ + ∑ j ∈ Finset.range n, d j) := by
  intro A hA hB
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((P.actual.run W).evaluate A) _).trans
    (add_le_add ((h₀.follow P.actual) A hA hB) ((P.telescope h) A hA hB))

end AdaptivePair

section Operated

open OperatedLimits

variable {c : Constants} {x : Realized c} {r : Request x.H}
    {R : Type} [Countable R]

/-- The whole proposed instrument is normalized, so its terminal
stock exists without an extra assumption on the request. -/
theorem realizesFromWholeLimit {whole : Native.Family x r}
    (uses : ∀ i, Nonempty (FiniteUse x r whole i)) (h : WholeLimit whole) : Realizes whole := by
  let M := r.proposed.event r.history Set.univ
  have hm : M.probability r.stock = 1 := by
    rw [Operation.probability, show M.pull 1 = 1 from r.proposed.total r.history,
      readOne (H := x.H), Complex.one_re]
  obtain ⟨τ, hτ⟩ := conditionalOfPositive M r.stock (hm.symm ▸ zero_lt_one)
  refine ⟨uses, h, τ, fun B => ?_⟩
  have hB := hτ.2 B
  rw [hm, one_smul] at hB
  exact hB.symm

/-- The rule stays fixed before either the finite implementation or
the whole-record convergence evidence is consumed. -/
theorem installedFromWholeLimits {rule : Admission.Rule x}
    (uses : ∀ k r, rule.grant k r → ∀ i, Nonempty (FiniteUse x r (rule.family k r) i))
    (limits : ∀ k r, rule.grant k r → WholeLimit (rule.family k r)) : Installed rule :=
  fun k r hg => realizesFromWholeLimit (uses k r hg) (limits k r hg)

private theorem outcomeSimple {S Y : Type} [MeasurableSpace S] [MeasurableSpace Y]
    [StandardBorelSpace S] [StandardBorelSpace Y] (I : Instrument H K S Y) (s : S) (ρ : State H)
    (A : SimpleFunc Y (Op K)) :
    (outcome I s ρ).evaluate A =
      ∑ T ∈ A.range, ρ.read ((I.event s (A ⁻¹' {T})).pull T) := by
  classical
  let V := outcome I s ρ
  have h (y : Y) : (V.state y).read (A y) =
      ∑ T ∈ A.range, (A ⁻¹' {T}).indicator (fun z => (V.state z).read T) y := by
    rw [Finset.sum_eq_single_of_mem (A y) (A.mem_range_self y),
      Set.indicator_of_mem (show y ∈ A ⁻¹' {A y} from rfl)]
    intro T _ hT
    exact Set.indicator_of_notMem (show y ∉ A ⁻¹' {T} from Ne.symm hT) _
  change (∫ y, (V.state y).read (A y) ∂V.law) = _
  simp_rw [h]
  rw [integral_finsetSum _ (fun T _ => (V.integrable T).indicator (A.measurableSet_fiber T))]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [integral_indicator (A.measurableSet_fiber T)]
  exact outcomeRead I s ρ (A.measurableSet_fiber T) T

/-- The certified disjoint-test bound controls every weakly measurable
unit-ball reading of the full classical-quantum output. -/
theorem completeAtOutcome {P : Run x r} {δ : ℝ} (h : CompleteAt P δ)
    (ρ : State (joint x.H R)) (hρ : HasMarginal ρ r.stock) :
    ReadingBound (outcome (extendInstrument R P) r.history ρ)
      (outcome (extendInstrument R r.proposed) r.history ρ) δ := by
  classical
  apply readingBoundOfSimple
  intro A hA
  let e := (Fintype.equivFin (↥A.range)).symm
  let B := fun j => (e j).1
  let D := fun j => A ⁻¹' {B j}
  have hD (j) : MeasurableSet (D j) := A.measurableSet_fiber (B j)
  have hB (j) : ‖B j‖ ≤ 1 := by
    obtain ⟨y, hy⟩ := SimpleFunc.mem_range.mp (e j).2
    change ‖(e j).1‖ ≤ 1
    rw [← hy]
    exact hA y
  have hPair : Pairwise (fun j k => Disjoint (D j) (D k)) := by
    intro j k hjk
    apply Set.disjoint_left.mpr
    intro y hy hz
    exact hjk (e.injective (Subtype.ext ((show A y = B j from hy).symm.trans hz)))
  have hEq (I : Run x r) : (outcome (extendInstrument R I) r.history ρ).evaluate A =
      OperatedLimits.read I ρ D B := by
    rw [outcomeSimple, OperatedLimits.read, ← Finset.sum_coe_sort A.range]
    exact (e.sum_comp (fun T : A.range =>
      ρ.read (((extendInstrument R I).event r.history (A ⁻¹' {T.1})).pull T.1))).symm
  rw [hEq P, hEq r.proposed]
  exact (h R ρ hρ _ D hD hPair B hB).le

theorem wholeLimitOutcome {whole : Native.Family x r} (h : WholeLimit whole)
    (δ : ℝ) (hδ : 0 < δ) :
    Native.EventuallyBoth fun i =>
      ∀ (R : Type) [Countable R] (ρ : State (joint x.H R)), HasMarginal ρ r.stock →
        ReadingBound (outcome (extendInstrument R (whole i)) r.history ρ)
          (outcome (extendInstrument R r.proposed) r.history ρ) δ := by
  intro bg bs
  obtain ⟨Ng, Ns, hN⟩ := h δ hδ bg bs
  exact ⟨Ng, Ns, fun i hg hs _ _ ρ hρ => completeAtOutcome (hN i hg hs) ρ hρ⟩

/-- A single rectangle controls the full output after every common
adaptive suffix, for every retained idle and promised input. -/
theorem wholeLimitIdleSuffix {whole : Native.Family x r} (h : WholeLimit whole)
    (δ : ℝ) (hδ : 0 < δ) :
    Native.EventuallyBoth fun i =>
      ∀ (R : Type) [Countable R] (ρ : State (joint x.H R)), HasMarginal ρ r.stock →
      ∀ (L : Hilbert) (Z : Type) [MeasurableSpace Z] [StandardBorelSpace Z] (n : ℕ)
        (P : Adaptive r.port r.outcome L Z n),
        ReadingBound
          ((P.idle R).run (outcome (extendInstrument R (whole i)) r.history ρ))
          ((P.idle R).run (outcome (extendInstrument R r.proposed) r.history ρ)) δ := by
  intro bg bs
  obtain ⟨Ng, Ns, hN⟩ := wholeLimitOutcome h δ hδ bg bs
  exact ⟨Ng, Ns, fun i hg hs R _ ρ hρ _ _ _ _ _ P => (hN i hg hs R ρ hρ).follow (P.idle R)⟩

/-- A continuum event separated from probability zero stays positive
at sufficiently small unnormalized error. The two posteriors are
chosen before any common suffix or terminal test. -/
theorem completeAtReachedEvent {P : Run x r} {δ p : ℝ} (h : CompleteAt P δ)
    (ρ : State (joint x.H R)) (hρ : HasMarginal ρ r.stock)
    {D : Set r.outcome} (hD : MeasurableSet D) (hp : 0 < p) (hδ : δ ≤ 2 * p) :
    let M := (extendInstrument R P).event r.history D
    let N := (extendInstrument R r.proposed).event r.history D
    2 * p ≤ N.probability ρ →
    ∃ τ υ : State (joint r.port R), M.conditionalState ρ τ ∧ N.conditionalState ρ υ ∧
      ∀ (L : Hilbert) (Q : Operation (joint r.port R) L) (B : Op L), ‖B‖ ≤ 1 →
        ‖τ.read (Q.pull B) - υ.read (Q.pull B)‖ ≤ 2 * δ / p := by
  dsimp only
  intro hN
  let I := extendInstrument R P
  let J := extendInstrument R r.proposed
  let M := I.event r.history D
  let N := J.event r.history D
  have hRead := completeAtOutcome h ρ hρ
  have hMass := hRead.records hD
  have law (F : Instrument (joint x.H R) (joint r.port R) OperatedLimits.History r.outcome) :
      (outcome F r.history ρ).law.real D = (F.event r.history D).probability ρ :=
    (disintegration F r.history ρ).1.2 D hD
  change |(outcome I r.history ρ).law.real D - (outcome J r.history ρ).law.real D| ≤ δ / 2 at hMass
  rw [law I, law J] at hMass
  change |M.probability ρ - N.probability ρ| ≤ δ / 2 at hMass
  have hM : p ≤ M.probability ρ := by
    change 2 * p ≤ N.probability ρ at hN
    linarith [(abs_le.mp hMass).1]
  obtain ⟨τ, hτ⟩ := conditionalOfPositive M ρ (hp.trans_le hM)
  obtain ⟨υ, hυ⟩ := conditionalOfPositive N ρ (by change 2 * p ≤ N.probability ρ at hN; linarith)
  refine ⟨τ, υ, hτ, hυ, fun L Q B hB => conditionedOperationSuffix hp hM hτ hυ ?_ Q hB⟩
  intro A hA
  have hEvent := hRead.event hD hA
  change ‖(outcome I r.history ρ).read D A - (outcome J r.history ρ).read D A‖ ≤ δ at hEvent
  rw [outcomeRead I r.history ρ hD A, outcomeRead J r.history ρ hD A] at hEvent
  exact hEvent

/-- After a common adaptive continuation one can condition on any final
event with probability at least p on both sides. Its whole record remains
available for later tests. -/
theorem completeAtConditionedIdleSuffix {P : Run x r} {δ : ℝ} (h : CompleteAt P δ)
    (ρ : State (joint x.H R)) (hρ : HasMarginal ρ r.stock)
    {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] {n : ℕ}
    (Q : Adaptive r.port r.outcome L Z n) (D : Set Z) (hD : MeasurableSet D)
    {p : ℝ} (hp : 0 < p) :
    let V := (Q.idle R).run (outcome (extendInstrument R P) r.history ρ)
    let W := (Q.idle R).run (outcome (extendInstrument R r.proposed) r.history ρ)
    ∀ (hV : p ≤ V.law.real D) (hW : p ≤ W.law.real D),
      ReadingBound (V.condition D (hp.trans_le hV)) (W.condition D (hp.trans_le hW)) (2 * δ / p) :=
  fun hV hW => ((completeAtOutcome h ρ hρ).follow (Q.idle R)).condition hD hp hV hW

/-- The size is fixed before either count is removed. At that size
both count thresholds precede every request, test and suffix. -/
theorem installedGrowingSuffix {rule : Admission.Rule x} (h : Installed rule)
    {I : ℕ → Type} [∀ m, Fintype (I m)] (k : ∀ m, I m → Admission.Command)
    (r : ∀ m, I m → Request x.H) (grants : ∀ m j, rule.grant (k m j) (r m j))
    (m : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    Native.EventuallyBoth fun i =>
      ∀ (mask : Finset (I m)) (j : mask),
      ∀ (R : Type) [Countable R] (ρ : State (joint x.H R)), HasMarginal ρ (r m j).stock →
      ∀ (L : Hilbert) (Z : Type) [MeasurableSpace Z] [StandardBorelSpace Z] (n : ℕ)
        (P : Adaptive (r m j).port (r m j).outcome L Z n),
        ReadingBound
          ((P.idle R).run
            (outcome (extendInstrument R (rule.family (k m j) (r m j) i)) (r m j).history ρ))
          ((P.idle R).run (outcome (extendInstrument R (r m j).proposed) (r m j).history ρ)) δ := by
  intro bg bs
  obtain ⟨Ng, Ns, hN⟩ := h.masks (k m) (r m) (grants m) δ hδ bg bs
  exact ⟨Ng, Ns, fun i hg hs _ j R _ ρ hρ _ _ _ _ _ P =>
    (completeAtOutcome (hN i hg hs j.1) ρ hρ).follow (P.idle R)⟩

/-- The earlier record mass comes from a restriction of the same
whole finite instrument, with the spectator kept. -/
theorem reachedWordsFiniteMass {whole : Counts → Run x r} {ρ : State (joint x.H R)}
    (W : ReachedWords whole ρ) (a : Counts) (j : W.I) (E : Set W.Y) (hE : MeasurableSet E) :
    (extendOp R ((whole a).event r.history (W.layout.symm ⁻¹'
        ((W.design.recordOrder j).symm ⁻¹' (Prod.fst ⁻¹' E))))).probability ρ =
      ∫ y in E, ‖W.design.finiteReached a j y‖ ^ 2 ∂W.design.recordMeasure := by
  have eq := congrFun (congrArg DFunLike.coe (W.finitePrefixRun a j _ (measurable_fst hE))) 1
  simp only [joined] at eq
  rw [joinedFirst (W.design.finitePrefix a j) (W.finiteSuffix a j) W.design.setting E hE] at eq
  have hm := RecordMasks.reachedMass (W.design.finite_reaches a j) E hE
  simp only [Operation.probability, extendInstrument, extendedIdentity] at hm ⊢
  rw [W.stock] at hm
  rwa [← eq]

/-- The comparison prefix mass is a restriction of the proposed
whole experiment, evaluated on the same input. -/
theorem reachedWordsContinuumMass {whole : Counts → Run x r} {ρ : State (joint x.H R)}
    (W : ReachedWords whole ρ) (j : W.I) (E : Set W.Y) (hE : MeasurableSet E) :
    (extendOp R (r.proposed.event r.history (W.layout.symm ⁻¹'
        ((W.design.recordOrder j).symm ⁻¹' (Prod.fst ⁻¹' E))))).probability ρ =
      ∫ y in E, ‖W.design.continuumReached j y‖ ^ 2 ∂W.design.recordMeasure := by
  have hm := RecordMasks.reachedMass (W.design.continuum_reaches j) E hE
  simp only [Operation.probability, extendInstrument, extendedIdentity] at hm ⊢
  rw [W.stock] at hm
  rwa [← W.continuumRecords j E hE]

/-- The word substitution estimate is on the supplied whole request
event after the registered layout map. The compared operation is the
same true suffix evaluated after changing just the selected word. -/
theorem reachedWordsSuffixMasks {whole : Counts → Run x r} {ρ : State (joint x.H R)}
    (W : ReachedWords whole ρ) (h : FullFit x.Q.cutoff x.C x.Q.embed)
    (b : RecordMasks.Measured x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Ng Ns : ℕ, ∀ a : Counts, Ng ≤ a.g → Ns ≤ a.s →
      ∀ (mask : Finset W.I) (j : mask) (D : Set r.outcome), MeasurableSet D →
      ∀ B : Op (joint r.port R), ‖B‖ ≤ 1 →
      ‖ρ.read ((extendOp R ((whole a).event r.history
            (W.layout.symm ⁻¹' (W.layout ⁻¹' D ∩ W.design.tested j.1)))).pull B) -
        ρ.read ((extendOp R ((W.design.step a j.1).compared
            (W.design.recordOrder j.1 ⁻¹' (W.layout ⁻¹' D)))).pull B)‖ < δ := by
  obtain ⟨Ng, Ns, hN⟩ := W.design.suffixMasks h b W.compact hδ
  refine ⟨Ng, Ns, fun a hg hs mask j D hD B hB => ?_⟩
  have hE := W.layout.measurable hD
  have he := hN a hg hs mask j (W.layout ⁻¹' D) hE B hB
  simp only [extendInstrument] at he
  rw [W.finiteRun a _ (hE.inter (W.design.tested_measurable j.1))] at he
  let T := (extendOp R ((whole a).event r.history
    (W.layout.symm ⁻¹' (W.layout ⁻¹' D ∩ W.design.tested j.1)))).pull B
  let U := (extendOp R ((W.design.step a j.1).compared
    (W.design.recordOrder j.1 ⁻¹' (W.layout ⁻¹' D)))).pull B
  change ‖W.design.input.read T - W.design.input.read U‖ < δ at he
  rwa [W.stock] at he

/-- Charge transfer at a fixed event and spectrum. Removing the ceiling
requires one common tail estimate on the actual finite and continuum
bills after fixing the request. -/
theorem wholeLimitChargeFromTails {whole : Native.Family x r} (h : WholeLimit whole)
    (ρ : State (joint x.H R)) (hρ : HasMarginal ρ r.stock) {D : Set r.outcome}
    (hD : MeasurableSet D) (A : Spectrum (joint r.port R)) (kind : ChargeCeilings.Kind)
    (finite : Native.Index x → ℝ) (continuum : ℝ)
    (tails : ∀ η > (0 : ℝ), ∀ bg bs, ∃ C : ℝ,
      |ChargeCeilings.reachedReading (extendOp R (r.proposed.event r.history D)) ρ A kind C -
        continuum| < η ∧
      ∃ Ng Ns : ℕ, ∀ i : QG.Cutoffs.LevelSetting bg bs x.Q.cutoff.series.threshold,
        Ng ≤ i.setting.g → Ns ≤ i.setting.s →
        |finite ⟨bg, bs, i⟩ - ChargeCeilings.reachedReading
          (extendOp R ((whole ⟨bg, bs, i⟩).event r.history D)) ρ A kind C| < η)
    {ε : ℝ} (hε : 0 < ε) :
    Native.EventuallyBoth fun i => |finite i - continuum| < ε := by
  intro bg bs
  have hη : 0 < ε / 3 := by positivity
  obtain ⟨C, hC, Ng, Ns, hN⟩ := tails (ε / 3) hη bg bs
  obtain ⟨Mg, Ms, hM⟩ := h.charged ρ hρ D hD A kind C (ε / 3) hη bg bs
  refine ⟨max Ng Mg, max Ns Ms, fun i hg hs => ?_⟩
  have hFinite := hN i ((le_max_left _ _).trans hg) ((le_max_left _ _).trans hs)
  have hCeiling := hM i ((le_max_right _ _).trans hg) ((le_max_right _ _).trans hs)
  let u := ChargeCeilings.reachedReading
    (extendOp R ((whole ⟨bg, bs, i⟩).event r.history D)) ρ A kind C
  let v := ChargeCeilings.reachedReading (extendOp R (r.proposed.event r.history D)) ρ A kind C
  calc
    _ ≤ |finite ⟨bg, bs, i⟩ - u| + |u - continuum| := abs_sub_le _ _ _
    _ ≤ |finite ⟨bg, bs, i⟩ - u| + (|u - v| + |v - continuum|) :=
      add_le_add_right (abs_sub_le _ _ _) _
    _ < ε := by
      change |finite ⟨bg, bs, i⟩ - u| < ε / 3 at hFinite
      change |u - v| < ε / 3 at hCeiling
      change |v - continuum| < ε / 3 at hC
      linarith


end Operated

end QG.Scalar.Integration
