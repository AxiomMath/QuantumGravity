import QG.Canonical.Supplied
import QG.Canonical.StationPower
import QG.Witness.TensorRecords
import QG.Witness.JoinedInstrument
import QG.Oscillator.Dynamics

/-! Policy and timed control. The common prescription selects a whole instrument and its
actual bill at the stored input. Deployment also requires the registered family and
physical evidence at that input. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Integration
open ScalarModel Witness Recognition
open Canonical.Admission

variable {c : Constants} {x : Realized c}

section SeparateTrials

variable {H K L : Hilbert}

private def reverseSplit (J : Split H K L) : Split K H L where
  pair := fun v u => J.pair u v
  inner := fun v u b a => (J.inner u v a b).trans (mul_comm _ _)
  full := by
    rw [show {z | ∃ v u, z = J.pair u v} = {z | ∃ u v, z = J.pair u v} from
      Set.ext fun _ => exists_comm]
    exact J.full
  left := J.right
  right := J.left
  first := fun T v u => J.second T u v
  second := fun T v u => J.first T u v

private theorem splitPull_commute (J : Split H K L) (T : Op H) (W : Op K) :
    J.left.pull T * J.right.pull W = J.right.pull W * J.left.pull T := by
  apply onTotal (pairTotal J)
  rintro ⟨u, v⟩
  simp only [mul_apply_eq_comp, J.first, J.second]

private theorem joined_rectangle {S Y Z : Type}
    [MeasurableSpace S] [StandardBorelSpace S]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace Z]
    (I : Instrument H K S Y) (J : Instrument K L (S × Y) Z)
    (s : S) {A : Set Y} (hA : MeasurableSet A) {B : Set Z} (hB : MeasurableSet B)
    (M : Operation K L) (hM : ∀ y, J.event (s, y) B = M) (T : Op L) :
    ((joined I J).event s (A ×ˢ B)).pull T = (I.event s A).pull (M.pull T) := by
  apply operatorReadExt
  intro ρ
  change ρ.read ((joinedEvent I J s (A ×ˢ B)).pull T) = _
  rw [joinedEventRead I J (hA.prod hB), twoReadings, advanceRectangle _ _ hA hB]
  change (∫ y in A, ((outcome I s ρ).state y).read ((J.event (s, y) B).pull T)
    ∂(outcome I s ρ).law) = _
  simp only [hM]
  exact outcomeRead I s ρ hA _

/-- Separate trials start on the two specified stocks. Applying the
instruments successively to their own legs retains the entire joint
output and gives the product rectangle identity. -/
def separateRequests (r s : Request x.H) : Separate (x := x) r s := by
  classical
  let H := (hasSplit x.H x.H).choose
  let A := (hasSplit x.H x.H).choose_spec.some
  let K := (hasSplit r.port x.H).choose
  let B := (hasSplit r.port x.H).choose_spec.some
  let L := (hasSplit r.port s.port).choose
  let C := (hasSplit r.port s.port).choose_spec.some
  let V := (retainsInstrument A B r.proposed).choose
  let W := (retainsInstrument (reverseSplit B) (reverseSplit C) s.proposed).choose
  let I := controlled V (Prod.fst : Record × Record → Record) measurable_fst
  let J := controlled W (fun p : (Record × Record) × r.outcome => p.1.2) measurable_fst.snd
  let τ := (independentState A r.stock s.stock).choose
  refine ⟨H, A, τ, (independentState A r.stock s.stock).choose_spec, L, C, joined I J,
    fun D E hD hE T U => ?_⟩
  rw [joined_rectangle I J _ hD hE (W.event s.history E) (fun _ => rfl)]
  change (V.event r.history D).pull ((W.event s.history E).pull (C.left.pull T * C.right.pull U)) = _
  rw [splitPull_commute C T U]
  have hw := (retainsInstrument (reverseSplit B) (reverseSplit C) s.proposed).choose_spec
    s.history E hE U T
  change (W.event s.history E).pull (C.right.pull U * C.left.pull T) =
    B.right.pull ((s.proposed.event s.history E).pull U) * B.left.pull T at hw
  rw [hw, ← splitPull_commute B T]
  exact (retainsInstrument A B r.proposed).choose_spec r.history D hD T _

/-- The full rectangle probabilities of the two separate trials
factor on the product of the stored stocks, also for missed events. -/
theorem separate_probability (r s : Request x.H) (W : Separate (x := x) r s)
    {D : Set r.outcome} {E : Set s.outcome} (hD : MeasurableSet D) (hE : MeasurableSet E) :
    (W.run.event (r.history, s.history) (D ×ˢ E)).probability W.stock =
      (r.proposed.event r.history D).probability r.stock *
        (s.proposed.event s.history E).probability s.stock := by
  have hp {F G : Hilbert} (M : Operation F G) (ρ : State F) :
      ρ.read (M.pull 1) = (M.probability ρ : ℂ) := by
    obtain ⟨v, hs, _, hv⟩ := operationMass M ρ
    rw [hv]
    simpa only [one_apply_eq_self, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] using
      (Complex.hasSum_ofReal.mpr hs).tsum_eq
  have he := W.events D E hD hE 1 1
  simp only [Channel.total, mul_one] at he
  unfold Operation.probability
  rw [he, W.prepared, hp, hp, ← Complex.ofReal_mul, Complex.ofReal_re]
  rfl

end SeparateTrials

/-- A graph of grants for one installed law. The protocol may return a
different request at a different reached state, but its output at a
given input is unique and respects presentations of the same state. -/
structure RequestPolicy (x : Realized c) where
  admits : Command → Request x.H → Prop
  single : ∀ {k r s}, admits k r → admits k s →
    r.background = s.background → r.stock = s.stock → r.history = s.history → r = s
  presentation : ∀ {k r} (σ : State x.H), SameState r.stock σ →
    (admits k {r with stock := σ} ↔ admits k r)

namespace RequestPolicy

variable (P : RequestPolicy x)

/-- All data used to select a request occur before any event or probe. -/
def candidates (k : Command) (b : Label) (ρ : State x.H) (u : Record) (r : Request x.H) :
    Prop :=
  P.admits k r ∧ r.background = b ∧ r.stock = ρ ∧ r.history = u

theorem candidates_unique {k b ρ u r s}
    (hr : P.candidates k b ρ u r) (hs : P.candidates k b ρ u s) : r = s :=
  P.single hr.1 hs.1 (hr.2.1.trans hs.2.1.symm) (hr.2.2.1.trans hs.2.2.1.symm)
    (hr.2.2.2.trans hs.2.2.2.symm)

def answer : Decision x := by
  classical
  exact fun k b ρ u => if h : ∃ r, P.candidates k b ρ u r then some h.choose else none

theorem answer_some {k b ρ u r} :
    P.answer k b ρ u = some r ↔ P.candidates k b ρ u r := by
  classical
  unfold answer
  split
  · rename_i h
    constructor
    · intro e
      rw [← Option.some.inj e]
      exact h.choose_spec
    · intro hr
      exact congrArg some (P.candidates_unique h.choose_spec hr)
  · rename_i h
    simpa using (fun hr : P.candidates k b ρ u r => h ⟨r, hr⟩)

theorem answer_none {k b ρ u} :
    P.answer k b ρ u = none ↔ ¬∃ r, P.candidates k b ρ u r := by
  classical
  unfold answer
  split <;> simp_all

theorem selects {k : Command} {r : Request x.H} : Selects P.answer k r ↔ P.admits k r := by
  rw [Selects, P.answer_some]
  exact ⟨And.left, fun h => ⟨h, rfl, rfl, rfl⟩⟩

theorem admits_congr {k : Command} {r : Request x.H} {ρ σ : State x.H} (he : SameState ρ σ) :
    P.admits k {r with stock := ρ} ↔ P.admits k {r with stock := σ} :=
  (P.presentation (r := {r with stock := ρ}) σ he).symm

theorem answer_presentation {k b ρ σ u} (he : SameState ρ σ) :
    P.answer k b σ u = (P.answer k b ρ u).map (fun r => {r with stock := σ}) := by
  cases h : P.answer k b ρ u with
  | none =>
    simp only [Option.map_none]
    apply P.answer_none.mpr
    rintro ⟨r, hr, hb, hs, hu⟩
    exact P.answer_none.mp h ⟨{r with stock := ρ},
      (P.presentation ρ (hs.symm ▸ fun B => (he B).symm)).mpr hr, hb, rfl, hu⟩
  | some r =>
    obtain ⟨hr, hb, hs, hu⟩ := P.answer_some.mp h
    exact P.answer_some.mpr ⟨(P.presentation σ (hs.symm ▸ he)).mpr hr, hb, rfl, hu⟩

/-- Refusal and both returned bills are invariant under equivalent
presentations, including the default quotations at a missed setting. -/
theorem same_quotes {k b ρ σ u} (he : SameState ρ σ) :
    (P.answer k b σ u = none ↔ P.answer k b ρ u = none) ∧
      ((P.answer k b σ u).map Request.peak).getD 0 =
        ((P.answer k b ρ u).map Request.peak).getD 0 ∧
      ((P.answer k b σ u).map Request.work).getD 0 =
        ((P.answer k b ρ u).map Request.work).getD 0 := by
  rw [P.answer_presentation he]
  cases P.answer k b ρ u <;> simp

/-- Inputs at which the rule must select the canonical request issued by
an application. Two requests at this input must coincide on all fields. -/
theorem admitted_same_input {k r s} (hr : P.admits k r) (hs : P.admits k s)
    (hb : r.background = s.background) (he : SameState r.stock s.stock)
    (hu : r.history = s.history) : s = {r with stock := s.stock} :=
  P.single hs ((P.presentation s.stock he).mpr hr) hb.symm rfl hu.symm

/-- The channel, visibility and finite table are chosen before later
probes. Measurability and the availability law link this graph to the
actual installed law. -/
structure Installation where
  circuit : Command → Label → Record → ∀ H K : Hilbert, Option (Channel H K)
  circuitTable : ∀ k b u (H K : Hilbert) (V : Channel H K),
    circuit k b u H K = some V → Canonical.Native.Index x → Channel H K
  visible : Command → Label → Record → ∀ K : Hilbert, Algebra K
  table : Command → Label → ∀ (K : Hilbert) (Y : Type) [MeasurableSpace Y]
    [StandardBorelSpace Y], Instrument x.H K Record Y → Canonical.Native.Index x →
      Instrument x.H K Record Y
  measurable : observable P.answer
  available : ∀ r, x.θ.available r = true ↔ ∃ k, P.admits k r

variable {P} (I : P.Installation)

def rule : Rule x where
  answer := P.answer
  circuit := I.circuit
  circuitTable := I.circuitTable
  visible := I.visible
  table := I.table
  inputs := fun _ _ _ _ _ h => (P.answer_some.mp h).2
  presentation := fun _ _ _ _ _ h => P.answer_presentation h
  measurable := I.measurable
  available := fun r => (I.available r).trans
    (exists_congr fun _ => P.selects.symm)
  separate := fun _ _ r s _ _ => separateRequests r s

@[simp] theorem grant_iff {k r} : (rule I).grant k r ↔ P.admits k r :=
  P.selects

/-- The common interface used by trigger, station, exchange, powered
and idle requests. The applicative test is on the fixed table row. -/
theorem operate_iff {k r} {test : Canonical.Native.Family x r → Prop} :
    (rule I).operate k r test ↔ P.admits k r ∧
      test (I.table k r.background r.port r.outcome r.proposed) :=
  and_congr_left' (grant_iff I)

include I in
/-- Access through a different command may still install the same
request. A refusal at this command is given by `answer_none`. -/
theorem installed_iff {r : Request x.H} :
    Installed x r ↔ ∃ k, P.admits k r :=
  (installedIff r).trans (I.available r)

include I in
/-- Unrestricted availability `globals x` holds exactly when
every request is in the union of the command graphs. -/
theorem globals_iff : globals x ↔ ∀ r, ∃ k, P.admits k r :=
  forall_congr' fun _ => installed_iff I

include I in
/-- A history-dependent controlled run uses the requests at the actual
posterior, almost everywhere for the law of the earlier records. -/
theorem used {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    (V : Ensemble x.H Y) (k : Command) (r : Request x.H) (u : Y → Record)
    (hu : Measurable u)
    (h : ∀ᵐ y ∂V.law, P.admits k {r with history := u y, stock := V.state y}) :
    Used x V r u (controlled r.proposed u hu) :=
  (rule I).used V k r u hu (h.mono fun _ hy => (grant_iff I).mpr hy)

/-- Fix the complete supplied channel before inserting its source.
The field request on the actual stock and the native comparison are
provided by the operation owner under the same key and fixed tables. -/
theorem external {H K : Hilbert} (k : Command) (stock : State x.H) (input : State H)
    (V : Channel H K) (F : Channel x.H K) (clock : Spectrum K) (peak work : ℝ)
    (hc : I.circuit k 0 0 H K = some V)
    (ha : P.admits (.supplied k H input.read) (fieldRequest stock F clock [] peak work))
    (reached : ∀ B, stock.read (F.pull B) = input.read (V.pull B))
    (native : ∀ i B, stock.read ((((rule I).family (.supplied k H input.read)
      (fieldRequest stock F clock [] peak work) i).event 0 Set.univ).pull B) =
      input.read ((I.circuitTable k 0 0 H K V hc i).pull B))
    (convergence : ∀ ε > (0 : ℝ), Canonical.Native.EventuallyBoth fun i =>
      ErrorLE (I.circuitTable k 0 0 H K V hc i).pull V.pull ε {input}) :
    (rule I).external k stock input V.pull peak work :=
  ⟨V, hc, fun _ => rfl, F, clock, (grant_iff I).mpr ha, reached, native, convergence⟩

end RequestPolicy

section Timing

open scoped InnerProductSpace
open Canonical.Stations

variable {A H K : Hilbert}

/-- Apply the two actual waits to their legs of the same split. The
isometry extends from simple tensors to the full apparatus carrier. -/
theorem splitUnitary_exists (J : Split H A K) (U : Unitary H H) (V : Unitary A A) :
    ∃ W : Unitary K K, ∀ u v, W (J.pair u v) = J.pair (U u) (V v) := by
  let f := fun p : H.E × A.E => J.pair p.1 p.2
  let g := fun p : H.E × A.E => J.pair (U p.1) (V p.2)
  have hg : Set.range g = Set.range f := by
    ext z
    constructor
    · rintro ⟨⟨u, v⟩, rfl⟩
      exact ⟨(U u, V v), rfl⟩
    · rintro ⟨⟨u, v⟩, rfl⟩
      exact ⟨(U.symm u, V.symm v), by simp [f, g]⟩
  have hf : Total f := pairTotal J
  have ht : Total g := (totalSpan g).mpr (hg ▸ (totalSpan f).mp hf)
  have hp : Matrix.gram ℂ f = Matrix.gram ℂ g := by
    ext i j
    simp only [Matrix.gram_apply, f, g, J.inner, U.inner_map_map, V.inner_map_map]
  obtain ⟨W, hW⟩ := totalEquiv hf ht hp
  exact ⟨W, fun u v => hW (u, v)⟩

def splitUnitary (J : Split H A K) (U : Unitary H H) (V : Unitary A A) : Unitary K K :=
  (splitUnitary_exists J U V).choose

theorem splitUnitary_pair (J : Split H A K) (U : Unitary H H) (V : Unitary A A)
    (u : H.E) (v : A.E) : splitUnitary J U V (J.pair u v) = J.pair (U u) (V v) :=
  (splitUnitary_exists J U V).choose_spec u v

/-- The free laboratory includes the apparatus spectrum on the installed
equipment even at dates when its drive vanishes. -/
def apparatus (J : Split x.H A K) (S : Spectrum A) (hs : S.nonnegative) : Apparatus x where
  equipment := A
  H := K
  split := J
  A := S
  nonnegative := hs
  free := fun t => splitUnitary J (x.wait t) (QG.Oscillator.waitUnitary c.hbar S t)
  action := fun t v a =>
    splitUnitary_pair J (x.wait t) (QG.Oscillator.waitUnitary c.hbar S t) v a

private theorem equipmentWait_add (E : Spectrum A) (s t : ℝ) (v : A.E) :
    E.bounded (forward c.hbar s) (E.bounded (forward c.hbar t) v) =
      E.bounded (forward c.hbar (s + t)) v := by
  rw [boundedMul _ (forwardBB _ _) (forwardBB _ _)]
  simp only [forwardWave, neg_add, add_div, waveAdd]

private theorem equipmentWait_zero (E : Spectrum A) (v : A.E) :
    E.bounded (forward c.hbar 0) v = v := by
  rw [forwardWave, neg_zero, zero_div, waveZero, boundedOne]

variable (P : Apparatus x)

theorem apparatus_free_add (s t : ℝ) (v : P.H.E) :
    P.free s (P.free t v) = P.free (s + t) v := by
  have he : (P.free t).trans (P.free s) = P.free (s + t) := by
    apply unitaryOnTotal (pairTotal P.split)
    rintro ⟨u, a⟩
    rw [LinearIsometryEquiv.trans_apply, P.action, P.action, P.action,
      equipmentWait_add, show x.wait s (x.wait t u) = x.wait (s + t) u from x.D.S.wait_add s t u]
  exact DFunLike.congr_fun he v

theorem apparatus_free_zero (v : P.H.E) : P.free 0 v = v := by
  have he : P.free 0 = LinearIsometryEquiv.refl ℂ P.H.E := by
    apply unitaryOnTotal (pairTotal P.split)
    rintro ⟨u, a⟩
    have hz : x.wait 0 u = u := by
      change x.D.S.act (.wait 0) u = u
      rw [x.D.wait, equipmentWait_zero]
    rw [P.action, equipmentWait_zero, hz]
    rfl
  exact DFunLike.congr_fun he v

/-- The free wait solves the canonical ordered equation on every prefix
of a disabled drive, for every vector of the full apparatus. -/
theorem disabled_evolved {start stop : ℝ} (h : start ≤ stop) :
    Evolved P (fun _ => 0) start stop (fun t => P.free (t - start)) := by
  refine ⟨h, fun _ _ => IsSelfAdjoint.zero (Op P.H), fun t _ v => ?_⟩
  simp only [zero_apply, map_zero, intervalIntegral.integral_zero, smul_zero, add_zero]
  refine ⟨IntervalIntegrable.zero, ?_⟩
  rw [apparatus_free_add, show start - t + (t - start) = 0 by ring, apparatus_free_zero]

/-- Any ordered solution starts at the actual prepared vector. -/
theorem evolved_start {V : ℝ → Op P.H} {start stop : ℝ}
    {U : ℝ → Unitary P.H P.H} (h : Evolved P V start stop U) (v : P.H.E) :
    U start v = v := by
  have he := (h.2.2 start ⟨le_rfl, h.1⟩ v).2
  simpa only [sub_self, apparatus_free_zero, intervalIntegral.integral_same, smul_zero,
    add_zero] using he

/-- The disabled solution is uniquely the free wait on the full prefix. -/
theorem disabled_unique {start stop : ℝ} {U : ℝ → Unitary P.H P.H}
    (h : Evolved P (fun _ => 0) start stop U) {t : ℝ} (ht : t ∈ Set.Icc start stop) :
    U t = P.free (t - start) := by
  ext v
  apply (P.free (start - t)).injective
  have he := (h.2.2 t ht v).2
  simp only [zero_apply, map_zero, intervalIntegral.integral_zero,
    smul_zero, add_zero] at he
  rw [he, apparatus_free_add, show start - t + (t - start) = 0 by ring, apparatus_free_zero]

private theorem nativeWait_add (i : Canonical.Native.Index x) (s t : ℝ) (v : x.H.E) :
    i.wait s (i.wait t v) = i.wait (s + t) v := by
  simp only [Canonical.Native.Index.wait, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply, QG.System.wait_add]

private theorem nativeWait_zero (i : Canonical.Native.Index x) (v : x.H.E) :
    i.wait 0 v = v := by
  have hz := (x.Q.cutoff.law i.site i.level.level).dyn.wait 0 ((x.Q.embed i.site).symm v)
  simp only [Canonical.Native.Index.wait, LinearIsometryEquiv.trans_apply, hz,
    equipmentWait_zero, LinearIsometryEquiv.apply_symm_apply]

/-- The disabled registered dynamics replaces only the field wait.
The equipment, carrier and initial preparation are those of the
continuum apparatus. -/
def nativeDisabled (i : Canonical.Native.Index x) (start stop : ℝ) :
    Canonical.Native.Driven i P (fun _ => 0) start stop where
  free t := splitUnitary P.split (i.wait t) (QG.Oscillator.waitUnitary c.hbar P.A t)
  action t v a := splitUnitary_pair P.split (i.wait t)
    (QG.Oscillator.waitUnitary c.hbar P.A t) v a
  U t := splitUnitary P.split (i.wait (t - start))
    (QG.Oscillator.waitUnitary c.hbar P.A (t - start))
  ordered t _ v := by
    simp only [zero_apply, map_zero, intervalIntegral.integral_zero, smul_zero, add_zero]
    refine ⟨IntervalIntegrable.zero, ?_⟩
    let W := fun a => splitUnitary P.split (i.wait a) (QG.Oscillator.waitUnitary c.hbar P.A a)
    have he : (W (t - start)).trans (W (start - t)) = LinearIsometryEquiv.refl ℂ P.H.E := by
      apply unitaryOnTotal (pairTotal P.split)
      rintro ⟨u, a⟩
      simp only [W, LinearIsometryEquiv.trans_apply, splitUnitary_pair,
        QG.Oscillator.waitUnitary_apply, nativeWait_add, equipmentWait_add,
        show start - t + (t - start) = 0 by ring, nativeWait_zero, equipmentWait_zero]
      rfl
    exact DFunLike.congr_fun he v

/-- The free spectral wait preserves the entire energy law, so the
first-moment domain and the real bill do not change during the wait. -/
theorem spectral_wait_law (S : Spectrum K) (t : ℝ) (v : K.E) :
    S.law (QG.Oscillator.waitUnitary c.hbar S t v) = S.law v := by
  rw [QG.Oscillator.waitUnitary_apply, boundedLaw S (forwardBB c.hbar t)]
  have he : (fun e => ENNReal.ofReal (‖forward c.hbar t e‖ ^ 2)) = 1 := by
    funext e
    simp [forwardNorm]
  rw [Recognition.weight, he, withDensity_one]

theorem spectral_wait_price (S : Spectrum K) (t : ℝ) (v : K.E)
    (finite : Integrable id (S.law v)) :
    Integrable id (S.law (QG.Oscillator.waitUnitary c.hbar S t v)) ∧
      rawMean S (QG.Oscillator.waitUnitary c.hbar S t v) = rawMean S v := by
  unfold rawMean
  rw [spectral_wait_law]
  exact ⟨finite, rfl⟩

/-- A finite joint peak bounds the field and equipment first moments on
the same reached apparatus. Finiteness precedes conversion to reals. -/
theorem total_price_bounds {σ : State P.H} {peak : ℝ} (bill : TotalPrice P σ peak) :
    ∃ (ρ : State x.H) (τ : State P.equipment),
      Reduced P.split.left.pull σ ρ ∧ Reduced P.split.right.pull σ τ ∧
      ρ.mean x.D.energy ≠ ⊤ ∧ τ.mean P.A ≠ ⊤ ∧
      stateMean ρ x.D.energy + stateMean τ P.A ≤ peak := by
  obtain ⟨ρ, τ, hρ, hτ, hprice, hpeak⟩ := bill
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hprice
  have hfield := ne_top_of_le_ne_top hfin (le_self_add : ρ.mean x.D.energy ≤ _)
  have hkit := ne_top_of_le_ne_top hfin (le_add_self : τ.mean P.A ≤ _)
  refine ⟨ρ, τ, hρ, hτ, hfield, hkit, ?_⟩
  rw [stateMean, stateMean, ← ENNReal.toReal_add hfield hkit]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprice).trans_eq (ENNReal.toReal_ofReal hpeak)

/-- Preparation uses the actual equipment state. At each time the full
output remains available, including disabled and idle equipment. -/
def reachedChannel (σ : State P.equipment) (U : ℝ → Unitary P.H P.H) (t : ℝ) :
    Channel x.H P.H :=
  apparatusChannel P.split σ (U t)

theorem reached_read_bound (σ : State P.equipment) (U : ℝ → Unitary P.H P.H)
    (ρ : State x.H) (t : ℝ) (T : Op P.H) :
    |(ρ.read ((reachedChannel P σ U t).pull T)).re| ≤ ‖T‖ :=
  (Complex.abs_re_le_norm _).trans
    ((readBound _ _).trans (pullNorm (reachedChannel P σ U t).toOperation T))

/-- Positive switched work on the actual reached apparatus, including
the positive-operator bound, for any prefix in the declared interval. -/
theorem reached_work_le_variation (σ : State P.equipment) (U : ℝ → Unitary P.H P.H)
    (ρ : State x.H) (V : ℝ → Op P.H) (start stop t : ℝ) :
    billedWork V (fun s => (reachedChannel P σ U s).pull) ρ start stop t ≤
      switchVariation V start stop t :=
  billedWork_le_variation V _ ρ (reached_read_bound P σ U ρ) start stop t

theorem billedWork_mono (V : ℝ → Op K) (reach : ℝ → Pull H K)
    (ρ : State H) (start stop : ℝ) :
    Monotone (billedWork V reach ρ start stop) := by
  intro s t hst
  exact max_le_max (inputWork_mono V reach ρ start stop hst)
    (lintegral_mono_set (Set.Icc_subset_Icc_right (min_le_min_left stop hst)))

theorem disabled_work (reach : ℝ → Pull H K) (ρ : State H) (start stop t : ℝ)
    (linear : ∀ s, reach s 0 = 0) :
    billedWork (fun _ => 0) reach ρ start stop t = 0 := by
  simp [billedWork, inputWork, operatorInputWork, inputPower, operatorInputPower,
    Density.read, linear]

/-- A finite full-apparatus work bill covers every earlier prefix,
including a failure at a smaller cutoff. -/
theorem prefix_work_le_request (r : Request x.H) (σ : State P.equipment)
    (U : ℝ → Unitary P.H P.H) (V : ℝ → Op P.H) {start stop t : ℝ}
    (ht : t ≤ stop) (hw : 0 ≤ r.work)
    (bill : billedWork V (fun s => (reachedChannel P σ U s).pull) r.stock start stop stop ≤
      ENNReal.ofReal r.work) :
    (billedWork V (fun s => (reachedChannel P σ U s).pull) r.stock start stop t).toReal ≤
      r.work := by
  have hb := (billedWork_mono V _ r.stock start stop ht).trans bill
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal hw)

end Timing

end QG.Scalar.Integration
