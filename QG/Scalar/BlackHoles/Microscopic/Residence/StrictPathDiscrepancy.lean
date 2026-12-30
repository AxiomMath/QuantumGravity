import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import QG.Scalar.BlackHoles.Microscopic.Residence.HaarFiniteInstrument

/-! Finite strict prefix trees on the shared product Haar probability space. -/

noncomputable section

open MeasureTheory
open scoped BigOperators Classical ComplexOrder Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Microscopic

/-- A finite family of retained prefixes at each depth. Each listed child
extends its listed parent by one strictly descending word. A root may be
absent after truncation. -/
structure StrictHaarTree (Level : Type*) [Preorder Level]
    (Edge : Level → Level → Type*) (start : Level) where
  Node : ℕ → Type*
  finiteNode : ∀ i, Fintype (Node i)
  level : ∀ i, Node i → Level
  root_level : ∀ a, level 0 a = start
  root_unique : Subsingleton (Node 0)
  parent : ∀ i, Node (i + 1) → Node i
  descends : ∀ i b, level (i + 1) b < level i (parent i b)
  edge : ∀ i b, Edge (level i (parent i b)) (level (i + 1) b)

namespace StrictHaarTree

variable {Level : Type*} [Preorder Level] {Edge : Level → Level → Type*} {start : Level}
variable (T : StrictHaarTree Level Edge start) {dimension : Level → ℕ}
variable (A : ∀ s t, Edge s t → Matrix (Fin (dimension t)) (Fin (dimension s)) ℂ)

instance (i : ℕ) : Fintype (T.Node i) := T.finiteNode i

/-- The actual strict path associated to a listed prefix. -/
def path : (i : ℕ) → (a : T.Node i) → StrictMixerPath Edge start (T.level i a)
  | 0, a => (T.root_level a).symm ▸ StrictMixerPath.nil
  | i + 1, b => .snoc (path i (T.parent i b)) (T.descends i b) (T.edge i b)

/-- A word row at a fixed parent. -/
abbrev Child (i : ℕ) (a : T.Node i) := {b : T.Node (i + 1) // T.parent i b = a}

/-- A child contact column in the source fibre of its parent. -/
def childMatrix (i : ℕ) (a : T.Node i) (b : T.Child i a) :
    Matrix (Fin (dimension (T.level (i + 1) b.val))) (Fin (dimension (T.level i a))) ℂ :=
  Eq.mp (congrArg (fun c => Matrix (Fin (dimension (T.level (i + 1) b.val)))
    (Fin (dimension (T.level i c))) ℂ) b.property) (A _ _ (T.edge i b.val))

/-- Remainder effects for all retained word rows. This is the finite
instrument premise after any deterministic removal of children. -/
def Substochastic : Prop := ∀ i (a : T.Node i),
  (1 - ∑ b : T.Child i a, (T.childMatrix A i a b)ᴴ * T.childMatrix A i a b).PosSemidef

/-- The retained instrument at a prefix. -/
def row (hfit : T.Substochastic A) (i : ℕ) (a : T.Node i) :
    HaarInstrument (dimension (T.level i a)) (T.Child i a) where
  effect b := (T.childMatrix A i a b)ᴴ * T.childMatrix A i a b
  effect_pos b := Matrix.posSemidef_conjTranspose_mul_self (T.childMatrix A i a b)
  remainder_pos := hfit i a

variable (ρ : Matrix (Fin (dimension start)) (Fin (dimension start)) ℂ)

/-- The random positive matrix with actual prefix weight as its trace. -/
def incoming (i : ℕ) (a : T.Node i) (z : MixerTuple dimension) :
    Matrix (Fin (dimension (T.level i a))) (Fin (dimension (T.level i a))) ℂ :=
  let K := (T.path i a).amplitude A z
  K * ρ * Kᴴ

theorem incoming_pos (hρ : ρ.PosSemidef) (i : ℕ) (a : T.Node i) (z : MixerTuple dimension) :
    (T.incoming A ρ i a z).PosSemidef := hρ.mul_mul_conjTranspose_same _

theorem continuous_incoming (i : ℕ) (a : T.Node i) : Continuous (T.incoming A ρ i a) := by
  have h := StrictMixerPath.continuous_amplitude A (T.path i a)
  exact (h.matrix_mul continuous_const).matrix_mul h.matrix_conjTranspose

theorem incoming_update (i : ℕ) (a : T.Node i) (z : MixerTuple dimension)
    (u : LevelMixer (dimension (T.level i a))) :
    T.incoming A ρ i a (Function.update z (T.level i a) u) = T.incoming A ρ i a z := by
  simp only [incoming, StrictMixerPath.amplitude_update_of_le A (T.path i a) le_rfl]

/-- Actual scalar probability of the listed prefix. -/
def mass (i : ℕ) (a : T.Node i) (z : MixerTuple dimension) : ℝ :=
  (Matrix.trace (T.incoming A ρ i a z)).re

theorem mass_nonneg (hρ : ρ.PosSemidef) (i : ℕ) (a : T.Node i) (z : MixerTuple dimension) :
    0 ≤ T.mass A ρ i a z := (Complex.nonneg_iff.mp (T.incoming_pos A ρ hρ i a z).trace_nonneg).1

theorem continuous_mass (i : ℕ) (a : T.Node i) : Continuous (T.mass A ρ i a) :=
  Complex.continuous_re.comp (T.continuous_incoming A ρ i a).matrix_trace

private theorem mass_root (a : T.Node 0) (z : MixerTuple dimension) :
    T.mass A ρ 0 a z = (Matrix.trace ρ).re := by
  have h (v : Level) (hv : v = start) :
      let K := StrictMixerPath.amplitude A
        ((hv.symm ▸ (StrictMixerPath.nil : StrictMixerPath Edge start start)) :
          StrictMixerPath Edge start v) z
      (Matrix.trace (K * ρ * Kᴴ)).re = (Matrix.trace ρ).re := by
    subst v
    simp [StrictMixerPath.amplitude]
  exact h (T.level 0 a) (T.root_level a)

private theorem trace_append {r s t : Type*} [Fintype r] [Fintype s] [Fintype t]
    (V : Matrix t s ℂ) (U : Matrix s s ℂ) (K : Matrix s r ℂ) (ρ₀ : Matrix r r ℂ) :
    Matrix.trace (V * U * K * ρ₀ * (V * U * K)ᴴ) =
      Matrix.trace (Uᴴ * (Vᴴ * V) * U * (K * ρ₀ * Kᴴ)) := by
  simp only [Matrix.conjTranspose_mul]
  rw [show V * U * K * ρ₀ * (Kᴴ * (Uᴴ * Vᴴ)) =
    V * (U * K * ρ₀ * Kᴴ * Uᴴ * Vᴴ) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  rw [show U * K * ρ₀ * Kᴴ * Uᴴ * Vᴴ * V =
    (U * (K * ρ₀ * Kᴴ)) * (Uᴴ * (Vᴴ * V)) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem mass_succ (hfit : T.Substochastic A) (i : ℕ) (b : T.Node (i + 1))
    (z : MixerTuple dimension) :
    T.mass A ρ (i + 1) b z =
      (T.row A hfit i (T.parent i b)).wordMass (T.incoming A ρ i (T.parent i b) z)
        (z (T.level i (T.parent i b))) ⟨b, rfl⟩ := by
  simp only [mass, incoming, path, StrictMixerPath.amplitude, row, childMatrix, HaarInstrument.wordMass]
  rw [trace_append]
  rfl

/-- The numerical probability, multiplying normalized trace probabilities
along the same retained path. -/
def numerical (hfit : T.Substochastic A) : (i : ℕ) → T.Node i → ℝ
  | 0, _ => 1
  | i + 1, b => numerical hfit i (T.parent i b) *
      (T.row A hfit i (T.parent i b)).probability ⟨b, rfl⟩

private theorem sum_children {V : Type*} [AddCommMonoid V] (i : ℕ) (f : T.Node (i + 1) → V) :
    (∑ a : T.Node i, ∑ b : T.Child i a, f b.val) = ∑ b, f b := by
  rw [← Finset.sum_fiberwise Finset.univ (T.parent i)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.subtype_univ (fun b => T.parent i b = a), Finset.sum_subtype_eq_sum_filter]

private theorem mass_child (hfit : T.Substochastic A) {i : ℕ} {a : T.Node i}
    (b : T.Child i a) (z : MixerTuple dimension) :
    T.mass A ρ (i + 1) b.val z =
      (T.row A hfit i a).wordMass (T.incoming A ρ i a z) (z (T.level i a)) b := by
  obtain ⟨b, hb⟩ := b
  subst a
  exact T.mass_succ A ρ hfit i b z

private theorem numerical_child (hfit : T.Substochastic A) {i : ℕ} {a : T.Node i} (b : T.Child i a) :
    T.numerical A hfit (i + 1) b.val =
      T.numerical A hfit i a * (T.row A hfit i a).probability b := by
  obtain ⟨b, hb⟩ := b
  subst a
  rfl

/-- The retained prefixes carry total incoming mass at most one at every depth. -/
theorem mass_sum_le_one (hfit : T.Substochastic A) (hρ : ρ.PosSemidef)
    (htrace : Matrix.trace ρ = 1) (i : ℕ) (z : MixerTuple dimension) :
    ∑ a : T.Node i, T.mass A ρ i a z ≤ 1 := by
  induction i with
  | zero =>
    simp only [T.mass_root A ρ, htrace, Complex.one_re, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, mul_one]
    exact_mod_cast (Fintype.card_le_one_iff_subsingleton.mpr T.root_unique)
  | succ i ih =>
    refine le_trans ?_ ih
    rw [← T.sum_children i]
    refine Finset.sum_le_sum fun a _ => ?_
    simp_rw [T.mass_child A ρ hfit]
    exact (T.row A hfit i a).wordMass_sum_le (T.incoming_pos A ρ hρ i a z) (z (T.level i a))

/-- The path trace mean in the finite-tree indexing. -/
theorem mass_mean [Fintype Level] (hfit : T.Substochastic A) (hρ : ρ.PosSemidef)
    (htrace : Matrix.trace ρ = 1) (i : ℕ) (a : T.Node i) :
    (∫ z, T.mass A ρ i a z ∂mixerTupleHaar dimension) = T.numerical A hfit i a := by
  induction i with
  | zero => simp [T.mass_root A ρ, htrace, numerical, probReal_univ]
  | succ i ih =>
    simp_rw [T.mass_succ A ρ hfit i a]
    rw [(T.row A hfit i (T.parent i a)).conditional_wordMass_mean
      (T.incoming A ρ i (T.parent i a)) (T.continuous_incoming A ρ i (T.parent i a))
      (T.incoming_pos A ρ hρ i (T.parent i a)) (T.incoming_update A ρ i (T.parent i a))]
    change _ * (∫ z, T.mass A ρ i (T.parent i a) z ∂mixerTupleHaar dimension) = _
    rw [ih, numerical, mul_comm]

section FirstZero

variable [Fintype Level]

/-- The Born mass of a first zero in the first `N` contacts. The prefix
tree consists of strict words. `active` marks prefixes before terminal entry. -/
def firstZeroMass (zero : ∀ s, HaarInstrument (dimension s) PUnit)
    (active : ∀ i, T.Node i → Prop) (N : ℕ) (z : MixerTuple dimension) : ℝ :=
  ∑ i ∈ Finset.range N, ∑ a : T.Node i,
    if active i a then
      (zero (T.level i a)).wordMass (T.incoming A ρ i a z) (z (T.level i a)) PUnit.unit
    else 0

/-- The expected first-zero mass before terminal entry is at most the
step count times a uniform upper bound on the normalized zero effect. -/
theorem firstZero_mean_le (hfit : T.Substochastic A) (hρ : ρ.PosSemidef) (htrace : Matrix.trace ρ = 1)
    (zero : ∀ s, HaarInstrument (dimension s) PUnit) (active : ∀ i, T.Node i → Prop)
    {p₀ : ℝ} (hzero : ∀ s, (zero s).probability PUnit.unit ≤ p₀) (N : ℕ) :
    (∫ z, T.firstZeroMass A ρ zero active N z ∂mixerTupleHaar dimension) ≤ (N : ℝ) * p₀ := by
  let read (i : ℕ) (a : T.Node i) (z : MixerTuple dimension) :=
    (zero (T.level i a)).wordMass (T.incoming A ρ i a z) (z (T.level i a)) PUnit.unit
  let hit (i : ℕ) (a : T.Node i) (z : MixerTuple dimension) := if active i a then read i a z else 0
  have hp₀ : 0 ≤ p₀ := ((zero start).probability_nonneg PUnit.unit).trans (hzero start)
  have hcont (i : ℕ) (a : T.Node i) : Continuous (hit i a) := by
    by_cases h : active i a
    · simpa only [hit, h, ite_true] using
        (zero (T.level i a)).continuous_wordMass_apply
          (T.continuous_incoming A ρ i a) (continuous_apply (T.level i a)) PUnit.unit
    · simp only [hit, h, ite_false, continuous_const]
  have hint (i : ℕ) (a : T.Node i) : Integrable (hit i a) (mixerTupleHaar dimension) :=
    (hcont i a).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hmass (i : ℕ) (a : T.Node i) : Integrable (T.mass A ρ i a) (mixerTupleHaar dimension) :=
    (T.continuous_mass A ρ i a).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hhit (i : ℕ) (a : T.Node i) :
      (∫ z, hit i a z ∂mixerTupleHaar dimension) ≤
        p₀ * ∫ z, T.mass A ρ i a z ∂mixerTupleHaar dimension := by
    have hm : 0 ≤ ∫ z, T.mass A ρ i a z ∂mixerTupleHaar dimension :=
      integral_nonneg (T.mass_nonneg A ρ hρ i a)
    by_cases h : active i a
    · simp only [hit, h, ite_true]
      change (∫ z, (zero (T.level i a)).wordMass (T.incoming A ρ i a z) (z (T.level i a)) PUnit.unit
        ∂mixerTupleHaar dimension) ≤ _
      rw [(zero (T.level i a)).conditional_wordMass_mean (T.incoming A ρ i a)
        (T.continuous_incoming A ρ i a) (T.incoming_pos A ρ hρ i a) (T.incoming_update A ρ i a)]
      exact mul_le_mul_of_nonneg_right (hzero (T.level i a)) hm
    · simpa only [hit, h, ite_false, integral_zero] using mul_nonneg hp₀ hm
  change (∫ z, ∑ i ∈ Finset.range N, ∑ a, hit i a z ∂mixerTupleHaar dimension) ≤ _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun a _ => hint i a))]
  calc
    _ ≤ ∑ _ ∈ Finset.range N, p₀ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [integral_finsetSum _ (fun a _ => hint i a)]
      refine (Finset.sum_le_sum (fun a _ => hhit i a)).trans ?_
      rw [← Finset.mul_sum, ← integral_finsetSum _ (fun a _ => hmass i a)]
      refine (mul_le_mul_of_nonneg_left ?_ hp₀).trans_eq (mul_one _)
      simpa only [integral_const, probReal_univ, one_smul] using
        (integral_mono (integrable_finsetSum _ fun a _ => hmass i a) (integrable_const (1 : ℝ))
          (T.mass_sum_le_one A ρ hfit hρ htrace i))
    _ = _ := by simp [nsmul_eq_mul]

/-- For a terminal range of levels at or below `terminal`, use the largest
normalized zero-effect trace over the finite energy space. -/
theorem firstZero_beforeTerminal_mean_le (hfit : T.Substochastic A) (hρ : ρ.PosSemidef)
    (htrace : Matrix.trace ρ = 1) (zero : ∀ s, HaarInstrument (dimension s) PUnit)
    (terminal : Level) (N : ℕ) :
    (∫ z, T.firstZeroMass A ρ zero (fun i a => terminal < T.level i a) N z
        ∂mixerTupleHaar dimension) ≤
      (N : ℝ) * Finset.univ.sup' ⟨start, Finset.mem_univ start⟩ (fun s => (zero s).probability PUnit.unit) :=
  T.firstZero_mean_le A ρ hfit hρ htrace zero (fun i a => terminal < T.level i a)
    (fun s => Finset.le_sup' (fun s => (zero s).probability PUnit.unit) (Finset.mem_univ s)) N

end FirstZero

section Discrepancy

variable (keep : Level → Prop)

/-- The sum of absolute changes between actual and numerical prefix masses. -/
def discrepancy (hfit : T.Substochastic A) (i : ℕ) (z : MixerTuple dimension) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a : T.Node i => keep (T.level i a)), |T.mass A ρ i a z - T.numerical A hfit i a|

/-- The total one-step error propagated with actual incoming masses. -/
def charge (hfit : T.Substochastic A) (i : ℕ) (z : MixerTuple dimension) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a : T.Node i => keep (T.level i a)), ∑ b : T.Child i a,
    |(T.row A hfit i a).wordError (T.incoming A ρ i a z) (z (T.level i a)) b|

private theorem continuous_discrepancy (hfit : T.Substochastic A) (i : ℕ) :
    Continuous (T.discrepancy A ρ keep hfit i) :=
  continuous_finsetSum _ fun a _ => ((T.continuous_mass A ρ i a).sub continuous_const).abs

private theorem continuous_charge (hfit : T.Substochastic A) (i : ℕ) :
    Continuous (T.charge A ρ keep hfit i) := by
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
  let I := T.row A hfit i a
  have hscore : Continuous (fun z => I.wordMass (T.incoming A ρ i a z) (z (T.level i a)) b) :=
    I.continuous_wordMass_apply (T.continuous_incoming A ρ i a) (continuous_apply (T.level i a)) b
  exact (hscore.sub (continuous_const.mul (T.continuous_mass A ρ i a))).abs

/-- Deterministic telescoping at one depth. The numerical suffix weights
are substochastic, so truncation costs no extra factor. -/
theorem discrepancy_succ_le (hkeep : ∀ ⦃v w⦄, v < w → keep v → keep w)
    (hfit : T.Substochastic A) (i : ℕ) (z : MixerTuple dimension) :
    T.discrepancy A ρ keep hfit (i + 1) z ≤
      T.charge A ρ keep hfit i z + T.discrepancy A ρ keep hfit i z := by
  let err (b : T.Node (i + 1)) := |T.mass A ρ (i + 1) b z - T.numerical A hfit (i + 1) b|
  let q (a : T.Node i) := |T.mass A ρ i a z - T.numerical A hfit i a|
  let localError (a : T.Node i) (b : T.Child i a) :=
    |(T.row A hfit i a).wordError (T.incoming A ρ i a z) (z (T.level i a)) b|
  let p (a : T.Node i) (b : T.Child i a) := (T.row A hfit i a).probability b
  have hchild (a : T.Node i) (b : T.Child i a) :
      err b.val ≤ localError a b + q a * p a b := by
    dsimp only [err, localError, q, p]
    rw [T.mass_child A ρ hfit, T.numerical_child A hfit, HaarInstrument.wordError]
    let M := T.mass A ρ i a z
    let P := T.numerical A hfit i a
    let W := (T.row A hfit i a).wordMass (T.incoming A ρ i a z) (z (T.level i a)) b
    change |W - P * p a b| ≤ |W - p a b * M| + |M - P| * p a b
    have hp : 0 ≤ p a b := (T.row A hfit i a).probability_nonneg b
    rw [show W - P * p a b = (W - p a b * M) + (M - P) * p a b by ring]
    simpa only [abs_mul, abs_of_nonneg hp] using abs_add_le (W - p a b * M) ((M - P) * p a b)
  let retained := Finset.univ.filter (fun a : T.Node i => keep (T.level i a))
  let ends := Finset.univ.filter (fun b : T.Node (i + 1) => keep (T.level (i + 1) b))
  have hend {a : T.Node i} (b : T.Child i a) (hb : b.val ∈ ends) : a ∈ retained := by
    simp only [ends, retained, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    rw [← b.property]
    exact hkeep (T.descends i b.val) hb
  change (∑ b ∈ ends, err b) ≤ (∑ a ∈ retained, ∑ b, localError a b) + ∑ a ∈ retained, q a
  rw [Finset.sum_filter, ← T.sum_children i]
  calc
    _ ≤ ∑ a, if a ∈ retained then ∑ b, (localError a b + q a * p a b) else 0 := by
      refine Finset.sum_le_sum fun a _ => ?_
      by_cases ha : a ∈ retained
      · simp only [ha, ite_true]
        refine Finset.sum_le_sum fun b _ => ?_
        by_cases hb : b.val ∈ ends
        · have hy : keep (T.level (i + 1) b.val) := (Finset.mem_filter.mp hb).2
          simpa only [hy, ite_true] using hchild a b
        · have hn : ¬ keep (T.level (i + 1) b.val) := by simpa [ends] using hb
          simp only [hn, ite_false]
          exact add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) ((T.row A hfit i a).probability_nonneg b))
      · have hn (b : T.Child i a) : ¬ keep (T.level (i + 1) b.val) :=
          fun hb => ha (hend b (by simpa [ends] using hb))
        simp [ha, hn]
    _ ≤ _ := by
      rw [← Finset.sum_filter]
      have hfilter : Finset.univ.filter (fun a => a ∈ retained) = retained := by ext a; simp
      rw [hfilter]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      refine add_le_add_right (Finset.sum_le_sum fun a _ => ?_) _
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (T.row A hfit i a).probability_sum_le_one (abs_nonneg _)

variable [Fintype Level]

set_option maxHeartbeats 1000000 in
/-- One depth contributes at most `2 B / floor` to the squared telescope.
The Jensen weights are actual prefix masses and may have sum below one. -/
theorem charge_secondMoment_le (hfit : T.Substochastic A) (hρ : ρ.PosSemidef)
    (htrace : Matrix.trace ρ = 1) (i : ℕ) (B : ℕ) {floor : ℝ} (hfloor : 0 < floor)
    (hd : ∀ a, keep (T.level i a) → 2 ≤ dimension (T.level i a))
    (hdim : ∀ a, keep (T.level i a) → floor ≤ (dimension (T.level i a) : ℝ))
    (hwords : ∀ a, keep (T.level i a) → Fintype.card (T.Child i a) ≤ B) :
    (∫ z, (T.charge A ρ keep hfit i z) ^ 2 ∂mixerTupleHaar dimension) ≤ 2 * B / floor := by
  let retained := Finset.univ.filter (fun a : T.Node i => keep (T.level i a))
  have hkeep {a} (ha : a ∈ retained) : keep (T.level i a) := (Finset.mem_filter.mp ha).2
  let m (a : T.Node i) (z : MixerTuple dimension) := T.mass A ρ i a z
  let e (a : T.Node i) (b : T.Child i a) (z : MixerTuple dimension) :=
    (T.row A hfit i a).wordError (T.incoming A ρ i a z) (z (T.level i a)) b
  let q (a : T.Node i) (z : MixerTuple dimension) := ∑ b, |e a b z|
  let r (a : T.Node i) (b : T.Child i a) (z : MixerTuple dimension) := (e a b z) ^ 2 / m a z
  let d (a : T.Node i) : ℝ := dimension (T.level i a)
  let count (a : T.Node i) : ℝ := Fintype.card (T.Child i a)
  let μ := mixerTupleHaar dimension
  have hm (a) (z) : 0 ≤ m a z := T.mass_nonneg A ρ hρ i a z
  have htotal (z : MixerTuple dimension) : ∑ a ∈ retained, m a z ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun a _ _ => hm a z)).trans
      (T.mass_sum_le_one A ρ hfit hρ htrace i z)
  have hmassInt (a) : Integrable (m a) μ :=
    (T.continuous_mass A ρ i a).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hratioInt (a) (b) : Integrable (r a b) μ :=
    ((T.row A hfit i a).continuous_wordErrorDivMass (T.continuous_incoming A ρ i a)
      (continuous_apply (T.level i a)) (T.incoming_pos A ρ hρ i a) b).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have hpoint (z : MixerTuple dimension) : (T.charge A ρ keep hfit i z) ^ 2 ≤
      ∑ a ∈ retained, count a * ∑ b, r a b z := by
    have hn (a) : 0 ≤ q a z ^ 2 / m a z := div_nonneg (sq_nonneg _) (hm a z)
    have heq (a) : q a z ^ 2 ≤ m a z * (q a z ^ 2 / m a z) := by
      by_cases hzero : m a z = 0
      · have he (b : T.Child i a) : |e a b z| = 0 :=
          le_antisymm ((T.row A hfit i a).abs_wordError_le (T.incoming_pos A ρ hρ i a z)
            (z (T.level i a)) b |>.trans_eq hzero) (abs_nonneg _)
        simp [q, he, hzero]
      · rw [mul_div_cancel₀ _ hzero]
    change (∑ a ∈ retained, q a z) ^ 2 ≤ _
    calc
      _ ≤ (∑ a ∈ retained, m a z) * ∑ a ∈ retained, q a z ^ 2 / m a z :=
        Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul retained
          (fun a _ => hm a z) (fun a _ => hn a) (fun a _ => heq a)
      _ ≤ ∑ a ∈ retained, q a z ^ 2 / m a z := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (htotal z) (Finset.sum_nonneg fun a _ => hn a)
      _ ≤ _ := by
        refine Finset.sum_le_sum fun a _ => ?_
        have hw := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun b : T.Child i a => |e a b z|)
        simp only [Finset.card_univ, sq_abs] at hw
        calc
          _ ≤ count a * (∑ b, e a b z ^ 2) / m a z := div_le_div_of_nonneg_right hw (hm a z)
          _ = _ := by simp only [r, ← Finset.sum_div, mul_div_assoc]
  have hnode (a : T.Node i) (ha : a ∈ retained) :
      (∑ b, ∫ z, r a b z ∂μ) ≤ (2 / d a) * ∫ z, m a z ∂μ := by
    let I := T.row A hfit i a
    have hInt0 : 0 ≤ ∫ z, m a z ∂μ := integral_nonneg (hm a)
    have hdp : 0 < d a := hfloor.trans_le (hdim a (hkeep ha))
    have hOne (b : T.Child i a) := I.conditional_wordErrorDivMass_le (hd a (hkeep ha))
      (T.incoming A ρ i a) (T.continuous_incoming A ρ i a) (T.incoming_pos A ρ hρ i a)
      (T.incoming_update A ρ i a) b
    calc
      _ ≤ ∑ b, (2 * I.probability b / d a) * ∫ z, m a z ∂μ :=
        Finset.sum_le_sum fun b _ => hOne b
      _ = ((2 / d a) * ∫ z, m a z ∂μ) * ∑ b, I.probability b := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      _ ≤ _ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left I.probability_sum_le_one
          (mul_nonneg (div_nonneg (by norm_num) hdp.le) hInt0)
  have hcInt : Integrable (fun z => (T.charge A ρ keep hfit i z) ^ 2) μ :=
    ((T.continuous_charge A ρ keep hfit i).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hB0 : 0 ≤ (B : ℝ) := Nat.cast_nonneg _
  have hconst : 0 ≤ 2 * (B : ℝ) / floor := div_nonneg (mul_nonneg (by norm_num) hB0) hfloor.le
  change (∫ z, (T.charge A ρ keep hfit i z) ^ 2 ∂μ) ≤ _
  calc
    _ ≤ ∫ z, ∑ a ∈ retained, count a * ∑ b, r a b z ∂μ :=
      integral_mono hcInt (integrable_finsetSum _ fun a _ =>
        (integrable_finsetSum _ fun b _ => hratioInt a b).const_mul (count a)) hpoint
    _ = ∑ a ∈ retained, count a * ∑ b, ∫ z, r a b z ∂μ := by
      rw [integral_finsetSum _ (fun a _ => (integrable_finsetSum _ fun b _ => hratioInt a b).const_mul _)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_const_mul, integral_finsetSum _ (fun b _ => hratioInt a b)]
    _ ≤ ∑ a ∈ retained, (2 * B / floor) * ∫ z, m a z ∂μ := by
      refine Finset.sum_le_sum fun a ha => ?_
      have hc0 : 0 ≤ count a := Nat.cast_nonneg _
      have hcB : count a ≤ (B : ℝ) := Nat.cast_le.mpr (hwords a (hkeep ha))
      have hd0 : 0 < d a := hfloor.trans_le (hdim a (hkeep ha))
      have hcoef : count a * (2 / d a) ≤ 2 * B / floor := calc
        _ ≤ (B : ℝ) * (2 / d a) := mul_le_mul_of_nonneg_right hcB (by positivity)
        _ ≤ (B : ℝ) * (2 / floor) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by norm_num) hfloor (hdim a (hkeep ha))) hB0
        _ = _ := by ring
      exact (mul_le_mul_of_nonneg_left (hnode a ha) hc0).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hcoef (integral_nonneg (hm a)))
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← integral_finsetSum _ (fun a _ => hmassInt a)]
      have htotalInt : (∫ z, ∑ a ∈ retained, m a z ∂μ) ≤ 1 := by
        simpa only [integral_const, probReal_univ, one_smul] using
          integral_mono (integrable_finsetSum _ fun a _ => hmassInt a) (integrable_const (1 : ℝ))
            htotal
      simpa only [mul_one] using mul_le_mul_of_nonneg_left htotalInt hconst

/-- The depth-`N` total-variation telescope in squared `L²` form. The
dimension floor and row cardinality apply to the retained prefix tree. -/
theorem discrepancy_secondMoment_le (hkeep : ∀ ⦃v w⦄, v < w → keep v → keep w)
    (hfit : T.Substochastic A) (hρ : ρ.PosSemidef)
    (htrace : Matrix.trace ρ = 1) (N B : ℕ) {floor : ℝ} (hfloor : 0 < floor)
    (hd : ∀ i < N, ∀ a, keep (T.level i a) → 2 ≤ dimension (T.level i a))
    (hdim : ∀ i < N, ∀ a, keep (T.level i a) → floor ≤ (dimension (T.level i a) : ℝ))
    (hwords : ∀ i < N, ∀ a, keep (T.level i a) → Fintype.card (T.Child i a) ≤ B) :
    (∫ z, (T.discrepancy A ρ keep hfit N z) ^ 2 ∂mixerTupleHaar dimension) ≤
      (N : ℝ) ^ 2 * (2 * B / floor) := by
  have htele (n : ℕ) (z : MixerTuple dimension) : T.discrepancy A ρ keep hfit n z ≤
      ∑ i ∈ Finset.range n, T.charge A ρ keep hfit i z := by
    induction n with
    | zero => simp [discrepancy, T.mass_root A ρ, htrace, numerical]
    | succ i ih =>
      rw [Finset.sum_range_succ]
      exact (T.discrepancy_succ_le A ρ keep hkeep hfit i z).trans
        ((add_le_add_right ih _).trans_eq (add_comm _ _))
  have habs (z : MixerTuple dimension) : 0 ≤ T.discrepancy A ρ keep hfit N z :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hint (i : ℕ) : Integrable (fun z => (T.charge A ρ keep hfit i z) ^ 2) (mixerTupleHaar dimension) :=
    ((T.continuous_charge A ρ keep hfit i).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have herr : Integrable (fun z => (T.discrepancy A ρ keep hfit N z) ^ 2) (mixerTupleHaar dimension) :=
    ((T.continuous_discrepancy A ρ keep hfit N).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  simpa only [Finset.card_range] using
    mixerPathDiscrepancy_secondMoment_le (Finset.range N) (T.discrepancy A ρ keep hfit N)
      (T.charge A ρ keep hfit) (B : ℝ) floor
      (fun z => by simpa only [abs_of_nonneg (habs z)] using htele N z) (fun i _ => hint i)
      (fun i hi => T.charge_secondMoment_le A ρ keep hfit hρ htrace i B hfloor
        (hd i (Finset.mem_range.mp hi)) (hdim i (Finset.mem_range.mp hi))
        (hwords i (Finset.mem_range.mp hi))) herr

/-- The strict-path total-variation estimate of Volume V under the one-mixer
product Haar law. The discrepancy is the full sum of absolute errors. -/
theorem discrepancy_lpNorm_le (hkeep : ∀ ⦃v w⦄, v < w → keep v → keep w)
    (hfit : T.Substochastic A) (hρ : ρ.PosSemidef)
    (htrace : Matrix.trace ρ = 1) (N B : ℕ) {floor : ℝ} (hfloor : 0 < floor)
    (hd : ∀ i < N, ∀ a, keep (T.level i a) → 2 ≤ dimension (T.level i a))
    (hdim : ∀ i < N, ∀ a, keep (T.level i a) → floor ≤ (dimension (T.level i a) : ℝ))
    (hwords : ∀ i < N, ∀ a, keep (T.level i a) → Fintype.card (T.Child i a) ≤ B) :
    lpNorm (T.discrepancy A ρ keep hfit N) 2 (mixerTupleHaar dimension) ≤
      (N : ℝ) * Real.sqrt (2 * B / floor) := by
  have h := Real.sqrt_le_sqrt (T.discrepancy_secondMoment_le A ρ keep hkeep hfit hρ htrace N B hfloor hd hdim hwords)
  rw [Real.sqrt_mul (sq_nonneg (N : ℝ)), Real.sqrt_sq (Nat.cast_nonneg N)] at h
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp)
    (T.continuous_discrepancy A ρ keep hfit N).aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, ← one_div,
    ← Real.sqrt_eq_rpow] using h

/-- The length-`N` sum over exactly those paths whose endpoint is at least
`l`. Monotonicity of the level dimensions supplies the dimension floor. -/
theorem discrepancy_above_lpNorm_le (hfit : T.Substochastic A) (hρ : ρ.PosSemidef)
    (htrace : Matrix.trace ρ = 1) (N B : ℕ) (l : Level) (hmono : Monotone dimension)
    (hl : 2 ≤ dimension l)
    (hwords : ∀ i < N, ∀ a, l ≤ T.level i a → Fintype.card (T.Child i a) ≤ B) :
    lpNorm (T.discrepancy A ρ (fun s => l ≤ s) hfit N) 2 (mixerTupleHaar dimension) ≤
      (N : ℝ) * Real.sqrt (2 * B / (dimension l : ℝ)) :=
  T.discrepancy_lpNorm_le A ρ (fun s => l ≤ s) (fun {_ _} h hs => hs.trans h.le) hfit hρ htrace N B
    (Nat.cast_pos.mpr (by omega)) (fun _ _ _ ha => hl.trans (hmono ha))
    (fun _ _ _ ha => Nat.cast_le.mpr (hmono ha)) hwords

end Discrepancy
end StrictHaarTree
end QG.Scalar.Microscopic
