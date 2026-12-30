import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockPathSelection
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockOmittedHistories

/-! The canonical strict history cut and its numerical omitted mass. -/

noncomputable section

open MeasureTheory
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ComplexConjugate Matrix

namespace QG.Scalar.Microscopic.PhysicalStrictOmission

open StrictMixerPath
open QG.Scalar.Evaporation.ClockEntangledMean (GridWord gridContact)
open QG.Scalar.Evaporation.ClockFiniteColumns (BodyClock BodyDim)
open private cavityWords_finite from QG.Scalar.BlackHoles.Microscopic.Residence.CavityCapacity
open private physicalColumns physicalColumns_mass nonzeroAddress_supported from QG.Scalar.BlackHoles.Microscopic.Residence.OrdinaryContact

variable {s : IdleLaw.Setting} {d : Mesh s} (D : Allocation d) (F : Barrier)
  {J : Finset ℕ}

/-- A participating strict word whose actual receiving level belongs
to the finite grid. The word carries its exact debit and destination. -/
abbrev RoutedWord (u : J) :=
  {a : CavityWords (D.I u.val) u.val //
    u.val - index a.val ∈ J ∧ u.val - index a.val < u.val}

instance routedWordFintype (u : J) : Fintype (RoutedWord D u) := by
  letI : Finite (CavityWords (D.I u.val) u.val) :=
    cavityWords_finite (fun k hk => ((D.bands u.val k).mp hk).1)
  exact Fintype.ofFinite _

def destination {u : J} (a : RoutedWord D u) : J :=
  ⟨u.val - index a.val.val, a.property.1⟩

def gridWord {u : J} (a : RoutedWord D u) : GridWord u (destination D a) :=
  ⟨a.val.val, a.val.property.2, rfl⟩

/-- A participating strict grid edge occurs in the routed word row with
the same occupation word and the same destination. -/
def route {u t : J} (a : GridWord u t) (h : t < u) (ha : part a.val (D.I u.val)) :
    RoutedWord D u :=
  ⟨⟨a.val, ha, a.property.1⟩, by simpa only [a.property.2] using t.property,
    by rw [a.property.2]; exact h⟩

theorem destination_route {u t : J} (a : GridWord u t) (h : t < u) (ha : part a.val (D.I u.val)) :
    destination D (route D a h ha) = t :=
  Subtype.ext a.property.2

theorem gridContact_eq_zero_of_not_part {u t : J} (a : GridWord u t)
    (ha : ¬ part a.val (D.I u.val)) : gridContact D F u t a = 0 := by
  ext k i
  change IdleLaw.amplitude D F u.val i.val (t.val, k.val, a.val) = 0
  by_contra hn
  exact ha (nonzeroAddress_supported D F hn)

private def outgoingAddress {u : J}
    (i : Σ a : RoutedWord D u, Fin (BodyDim d (destination D a))) :
    OrdinaryOutgoing D u.val := by
  let a := i.1
  let k := i.2
  refine ⟨(↑(destination D a), k.val, a.val.val), ?_, ?_, a.val.property.1⟩
  · exact ⟨Nat.sub_add_cancel a.val.property.2, k.isLt,
      fun b hb => ((D.bands u.val b).mp (a.val.property.1 hb)).1⟩
  · intro ha
    change a.val.val = 0 at ha
    have hlt := a.property.2
    rw [ha, show index (0 : IdleLaw.Word) = 0 by simp [index], Nat.sub_zero] at hlt
    exact (lt_irrefl _) hlt

private theorem outgoingAddress_injective (u : J) :
    Function.Injective (outgoingAddress D (u := u)) := by
  rintro ⟨a, j⟩ ⟨b, k⟩ h
  have hab : a = b := Subtype.ext (Subtype.ext
    (congrArg (fun v : OrdinaryOutgoing D u.val => v.val.2.2) h))
  subst b
  have hjk : j = k := Fin.ext (congrArg (fun v : OrdinaryOutgoing D u.val => v.val.2.1) h)
  subst k
  rfl

/-- The grid matrix really is the unmixed contact for the same ordinary
stationary gate, with its actual source mixer restored on the right. -/
theorem routed_stationary_read (G : StationaryContactData d) {u : J} (a : RoutedWord D u)
    (hu : main d u.val ∨ lowRange d u.val)
    (k : Fin (BodyDim d (destination D a))) (i : Fin (BodyDim d u)) :
    (stationaryGates G D F).C ((destination D a).val, k.val, a.val.val) (u.val, i.val, 0) =
      (gridContact D F u (destination D a) (gridWord D a) * G.mix u.val) k i :=
  PhysicalClockPathSelection.stationary_read G D F u (destination D a) (gridWord D a)
    hu a.property.2 k i

private theorem normalized_trace_gram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    Matrix.trace (Aᴴ * A) / (n : ℂ) =
      Complex.ofReal ((∑ i, ∑ k, ‖A k i‖ ^ 2) / (n : ℝ)) := by
  rw [Complex.ofReal_div, Complex.ofReal_natCast]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow, Complex.ofReal_sum]

/-- The original normalized trace probability for an allowed child. -/
def edgeProbability {u : J} (a : RoutedWord D u) : ℝ :=
  (∑ i, ∑ k, ‖gridContact D F u (destination D a) (gridWord D a) k i‖ ^ 2) /
    (BodyDim d u : ℝ)

theorem edgeProbability_sum_le (hs : 0 < spacing s) (u : J) :
    ∑ a : RoutedWord D u, edgeProbability D F a ≤ 1 := by
  by_cases hu : u.val = 0
  · let _ : IsEmpty (RoutedWord D u) :=
      ⟨fun a => Nat.not_lt_zero _ (a.property.2.trans_le hu.le)⟩
    simp
  · have hpos : 0 < u.val := Nat.pos_of_ne_zero hu
    have haxis (i : Fin (BodyDim d u)) :
        ∑ a : RoutedWord D u, ∑ k,
          ‖gridContact D F u (destination D a) (gridWord D a) k i‖ ^ 2 ≤ 1 := by
      calc
        _ = ∑ x : (Σ a : RoutedWord D u, Fin (BodyDim d (destination D a))),
            ‖physicalColumns D F u.val (outgoingAddress D x) i‖ ^ 2 := by
              rw [Fintype.sum_sigma]
              rfl
        _ ≤ ∑ b : OrdinaryOutgoing D u.val, ‖physicalColumns D F u.val b i‖ ^ 2 :=
          Finset.sum_le_sum_of_injOn (outgoingAddress D) (outgoingAddress_injective D u).injOn
            (Finset.subset_univ _) (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
        _ ≤ 1 := physicalColumns_mass D F hs hpos i
    unfold edgeProbability
    rw [← Finset.sum_div, Finset.sum_comm]
    calc
      _ ≤ (∑ _i : Fin (BodyDim d u), (1 : ℝ)) / (BodyDim d u : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => haxis i) (Nat.cast_nonneg _)
      _ ≤ 1 := by simp [div_self_le_one]

/-- The common start is fixed, and the terminal charge is part of the label. -/
abbrev History (start : J) := Σ t : J, StrictMixerPath GridWord start t

variable {start : J}

/-- Append the actual strict contact edge at a history's current level. -/
def extend (p : History start) (a : RoutedWord D p.1) : History start :=
  ⟨destination D a, .snoc p.2 a.property.2 (gridWord D a)⟩

def weight (p : History start) : ℝ :=
  (numericalWeight (gridContact D F) p.2).re

theorem weight_nonneg (p : History start) : 0 ≤ weight D F p := by
  obtain ⟨_, p⟩ := p
  unfold weight
  induction p with
  | nil => simp [numericalWeight]
  | snoc prior h a ih =>
    simp only [numericalWeight, normalized_trace_gram, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (by positivity) ih

theorem weight_extend (p : History start) (a : RoutedWord D p.1) :
    weight D F (extend D p a) = edgeProbability D F a * weight D F p := by
  simp only [weight, extend, numericalWeight, normalized_trace_gram, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

theorem children_weight_le (hs : 0 < spacing s) (p : History start) :
    (∑ a : RoutedWord D p.1, weight D F (extend D p a)) ≤ weight D F p := by
  simp_rw [weight_extend]
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (weight_nonneg D F p) (edgeProbability_sum_le D F hs p.1)

/-- The strict ordinary contact stops at a terminal level or when the
fixed history test stops the path. -/
def stops (stop : History start → Prop) (p : History start) : Prop :=
  stop p ∨ p.1.val = 0 ∨ boundary d p.1.val ∨ ¬ (main d p.1.val ∨ lowRange d p.1.val)

/-- Follow the original routing from a shared prefix until the fixed stop
or depth limit. At a continuing prefix, a child is listed once per routed
word, with its original target fibre. -/
def frontier (stop : History start → Prop) : ℕ → History start → Finset (History start)
  | 0, p => {p}
  | n + 1, p =>
    if stops (d := d) stop p then {p}
    else Finset.univ.biUnion fun a : RoutedWord D p.1 => frontier stop n (extend D p a)

theorem mem_frontier_succ (stop : History start → Prop) (n : ℕ) (p q : History start) :
    q ∈ frontier D stop (n + 1) p ↔
      (stops (d := d) stop p ∧ q = p) ∨
        (¬ stops (d := d) stop p ∧ ∃ a : RoutedWord D p.1,
          q ∈ frontier D stop n (extend D p a)) := by
  by_cases h : stops (d := d) stop p <;> simp [frontier, h]

private theorem sum_biUnion_weight_le {α β : Type*} [DecidableEq β] (index : Finset α)
    (family : α → Finset β) (w : β → ℝ) (hw : ∀ b, 0 ≤ w b) :
    (∑ b ∈ index.biUnion family, w b) ≤ ∑ a ∈ index, ∑ b ∈ family a, w b := by
  induction index using Finset.induction_on with
  | empty => simp
  | @insert a index ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := family a) (s₂ := index.biUnion family) (f := w)
    have hnonneg : 0 ≤ ∑ b ∈ family a ∩ index.biUnion family, w b :=
      Finset.sum_nonneg fun b _ => hw b
    linarith

/-- All frontier descendants of the same original prefix have total
numerical weight at most that prefix's weight. -/
theorem frontier_weight_le (hs : 0 < spacing s) (stop : History start → Prop)
    (n : ℕ) (p : History start) :
    (∑ q ∈ frontier D stop n p, weight D F q) ≤ weight D F p := by
  induction n generalizing p with
  | zero => simp [frontier]
  | succ n ih =>
    by_cases h : stops (d := d) stop p
    · simp [frontier, h]
    · rw [frontier, ite_eq_right h]
      refine (sum_biUnion_weight_le _ _ _ (weight_nonneg D F)).trans ?_
      exact (Finset.sum_le_sum fun a _ => ih (extend D p a)).trans (children_weight_le D F hs p)

/-- The actual bounded strict histories of this entrance on the finite grid. -/
def histories (stop : History start → Prop) (n : ℕ) : Finset (History start) :=
  frontier D stop n ⟨start, .nil⟩

theorem histories_weight_le_one (hs : 0 < spacing s) (stop : History start → Prop) (n : ℕ) :
    (∑ q ∈ histories D stop n, weight D F q) ≤ 1 := by
  simpa [histories, weight, numericalWeight] using
    frontier_weight_le D F hs stop n ⟨start, .nil⟩

section Cut

/-- At each terminal charge, index the original paths by the corresponding
fibre of the same finite history family. -/
abbrev HistoryAt (H : Finset (History start)) (t : J) := {p : H // p.val.1 = t}

def pathAt {H : Finset (History start)} {t : J} (i : HistoryAt H t) :
    StrictMixerPath GridWord start t :=
  i.property ▸ i.val.val.2

theorem pathAt_history {H : Finset (History start)} {t : J} (i : HistoryAt H t) :
    (⟨t, pathAt i⟩ : History start) = i.val.val := by
  rcases i with ⟨⟨⟨q, p⟩, hp⟩, hq⟩
  change q = t at hq
  subst t
  rfl

theorem pathAt_injective (H : Finset (History start)) (t : J) :
    Function.Injective (pathAt (H := H) (t := t)) := by
  intro a b h
  have hs := (pathAt_history a).symm.trans ((congrArg (Sigma.mk t) h).trans (pathAt_history b))
  exact Subtype.ext (Subtype.ext hs)

private theorem sum_historyAt (H : Finset (History start)) (f : History start → ℝ) :
    (∑ t : J, ∑ i : HistoryAt H t, f i.val.val) = ∑ q ∈ H, f q := by
  rw [← Finset.sum_coe_sort H f]
  exact Fintype.sum_fiberwise (fun i : H => i.val.1) (fun i => f i.val)

variable (stop : History start → Prop) (n : ℕ)
  (accept : QG.Scalar.Evaporation.ClockTest → History start → Prop)

local notation "Family" => histories D stop n
local notation "Dim" => BodyDim d (J := J)

/-- The original numerical mass of the fixed omitted event, before any
coefficient or receiver envelope is charged. -/
def omittedMass (j : QG.Scalar.Evaporation.ClockTest) : ℝ :=
  ∑ p ∈ Family, if accept j p then 0 else weight D F p

theorem omitted_frontier_weight_le (hs : 0 < spacing s) (j : QG.Scalar.Evaporation.ClockTest) (p : History start) :
    (∑ q ∈ frontier D stop n p, if accept j q then 0 else weight D F q) ≤ weight D F p := by
  refine le_trans (Finset.sum_le_sum fun q _ => ?_) (frontier_weight_le D F hs stop n p)
  by_cases h : accept j q
  · simpa [h] using weight_nonneg D F q
  · simp [h]

theorem omittedMass_le_one (hs : 0 < spacing s) (j : QG.Scalar.Evaporation.ClockTest) :
    omittedMass D F stop n accept j ≤ 1 := by
  simpa [omittedMass, histories, weight, numericalWeight] using
    omitted_frontier_weight_le D F stop n accept hs j ⟨start, .nil⟩

variable {E : QG.Scalar.Evaporation.ClockTest → J → Type*}
  [∀ j t, NormedAddCommGroup (E j t)] [∀ j t, InnerProductSpace ℂ (E j t)]

private def acceptAt (accept : QG.Scalar.Evaporation.ClockTest → History start → Prop)
    (H : Finset (History start)) (j : QG.Scalar.Evaporation.ClockTest) (t : J) (i : HistoryAt H t) : Prop :=
  accept j i.val.val

section Column

variable (H : Finset (History start))
local notation "Index" => (fun (_ : QG.Scalar.Evaporation.ClockTest) (t : J) => HistoryAt H t)
local notation "paths" => (fun (_ : QG.Scalar.Evaporation.ClockTest) (t : J) => pathAt (H := H) (t := t))
local notation "accepts" => (acceptAt accept H)

variable (e : ∀ (j : QG.Scalar.Evaporation.ClockTest) (t : J), HistoryAt H t → Fin (BodyDim d start) → E j t)

/-- The coherent omitted column is taken on the same canonical family as
the complete and retained columns. -/
def omittedColumn (j : QG.Scalar.Evaporation.ClockTest) (U : MixerTuple Dim) : BodyClock d (E j) := by
  exact QG.Scalar.Evaporation.ClockFiniteColumns.column (ι := Index) (E := E) D F paths
    (QG.Scalar.Evaporation.ClockOmittedHistories.omitted e accepts) j U

theorem omittedColumn_continuous (j : QG.Scalar.Evaporation.ClockTest) :
    Continuous (omittedColumn D F accept H e j) :=
  QG.Scalar.Evaporation.ClockFiniteColumns.column_continuous (ι := Index) (E := E) D F paths
    (QG.Scalar.Evaporation.ClockOmittedHistories.omitted e accepts) j

theorem full_sub_retained (j : QG.Scalar.Evaporation.ClockTest) (U : MixerTuple Dim) :
    QG.Scalar.Evaporation.ClockFiniteColumns.column D F paths e j U -
      QG.Scalar.Evaporation.ClockFiniteColumns.column D F paths (QG.Scalar.Evaporation.ClockOmittedHistories.included e accepts) j U =
      omittedColumn D F accept H e j U :=
  QG.Scalar.Evaporation.ClockOmittedHistories.full_sub_included D F paths e accepts j U

end Column

local notation "Index" => (fun (_ : QG.Scalar.Evaporation.ClockTest) (t : J) => HistoryAt Family t)
local notation "paths" => (fun (_ : QG.Scalar.Evaporation.ClockTest) (t : J) => pathAt (H := Family) (t := t))
local notation "accepts" => (acceptAt accept Family)

variable (e : ∀ (j : QG.Scalar.Evaporation.ClockTest) (t : J),
  HistoryAt (histories D stop n) t → Fin (BodyDim d start) → E j t)

/-- The Haar cost of a contractive placement of the omitted histories.
One coefficient envelope charges each omitted path's original numerical
weight, with shared prefixes controlled by `frontier_weight_le`. -/
theorem placed_omitted_integral_le (j : QG.Scalar.Evaporation.ClockTest)
    {X : Type*} [NormedAddCommGroup X]
    (place : MixerTuple Dim → BodyClock d (E j) → X)
    (hplace : ∀ U a, ‖place U a‖ ≤ ‖a‖)
    (hint : Integrable (fun U => ‖place U (omittedColumn D F accept Family e j U)‖ ^ 2)
      (mixerTupleHaar Dim)) {M : ℝ}
    (hM : ∀ t (i : HistoryAt Family t), ¬ accept j i.val.val → ∑ a, ‖e j t i a‖ ^ 2 ≤ M) :
    (∫ U, ‖place U (omittedColumn D F accept Family e j U)‖ ^ 2 ∂mixerTupleHaar Dim) ≤
      M * omittedMass D F stop n accept j := by
  have hweight (t : J) (i : HistoryAt Family t) :
      (numericalWeight (gridContact D F) (pathAt i)).re = weight D F i.val.val :=
    congrArg (weight D F) (pathAt_history i)
  calc
    _ ≤ ∑ t, ∑ i : HistoryAt Family t, if accept j i.val.val then 0 else
          (numericalWeight (gridContact D F) (pathAt i)).re * ∑ a, ‖e j t i a‖ ^ 2 :=
      QG.Scalar.Evaporation.ClockOmittedHistories.placed_omitted_integral_le D F paths e accepts
        (fun _ t => pathAt_injective Family t) j place hplace hint
    _ ≤ ∑ t, ∑ i : HistoryAt Family t,
          M * (if accept j i.val.val then 0 else weight D F i.val.val) := by
      refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun i _ => ?_
      by_cases hi : accept j i.val.val
      · simp [hi]
      · simp only [hi, ite_false, hweight]
        exact (mul_le_mul_of_nonneg_left (hM t i hi) (weight_nonneg D F i.val.val)).trans_eq
          (mul_comm _ _)
    _ = M * (∑ t, ∑ i : HistoryAt Family t, if accept j i.val.val then 0 else
          weight D F i.val.val) := by simp only [Finset.mul_sum]
    _ = _ := congrArg (M * ·)
      (sum_historyAt Family (fun q => if accept j q then 0 else weight D F q))

/-- A supplied omitted-event allowance for the selected entrance gives the
physical placement budget on the same normalized product Haar law. -/
theorem placed_omitted_integral_le_of_budget (j : QG.Scalar.Evaporation.ClockTest)
    {X : Type*} [NormedAddCommGroup X]
    (place : MixerTuple Dim → BodyClock d (E j) → X)
    (hplace : ∀ U a, ‖place U a‖ ≤ ‖a‖)
    (hint : Integrable (fun U => ‖place U (omittedColumn D F accept Family e j U)‖ ^ 2)
      (mixerTupleHaar Dim)) {M ε : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t (i : HistoryAt Family t), ¬ accept j i.val.val → ∑ a, ‖e j t i a‖ ^ 2 ≤ M)
    (hbudget : omittedMass D F stop n accept j ≤ ε) :
    (∫ U, ‖place U (omittedColumn D F accept Family e j U)‖ ^ 2 ∂mixerTupleHaar Dim) ≤ M * ε :=
  (placed_omitted_integral_le D F stop n accept e j place hplace hint hM).trans
    (mul_le_mul_of_nonneg_left hbudget hM0)

end Cut

end QG.Scalar.Microscopic.PhysicalStrictOmission
