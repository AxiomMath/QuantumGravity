import QG.ScalarModel.BlackHoles.PrivateWrite
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! Radial profiles for the seven intervals of Volume V, at `sp:V:intervals`. -/

noncomputable section

open MeasureTheory Set
open QG.ScalarModel

namespace QG.Scalar.Binding

/-- A concrete width schedule for the radial construction. The installed reserve
can use narrower widths selected on the supplied pre-encoding columns. -/
def reserveWidth (k : ℕ) : ℝ := (2 : ℝ) ^ (-((k : ℝ) + 2) ^ 2 : ℝ)

theorem reserveWidth_small (k : ℕ) :
    reserveWidth k ∈ Ioo 0 ((2 : ℝ) ^ (-(k : ℝ) ^ 2)) ∧
      reserveWidth (k + 1) < reserveWidth k / 4 := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  constructor
  · refine ⟨Real.rpow_pos_of_pos (by norm_num) _, ?_⟩
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    nlinarith
  · unfold reserveWidth
    have he : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rw [← he, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    push_cast
    nlinarith

private def widthsBelow (upper : ℕ → ℝ) : ℕ → ℝ
  | 0 => min (upper 0 / 2) (reserveWidth 0)
  | k + 1 => min (upper (k + 1) / 2) (min (reserveWidth (k + 1)) (widthsBelow upper k / 8))

private lemma widthsBelow_spec {upper : ℕ → ℝ} (hupper : ∀ k, 0 < upper k) (k : ℕ) :
    0 < widthsBelow upper k ∧ widthsBelow upper k ≤ reserveWidth k ∧ widthsBelow upper k < upper k := by
  induction k with
  | zero =>
    rw [widthsBelow]
    refine ⟨lt_min (by linarith [hupper 0]) (reserveWidth_small 0).1.1, min_le_right _ _, ?_⟩
    exact (min_le_left _ _).trans_lt (by linarith [hupper 0])
  | succ k ih =>
    rw [widthsBelow]
    have hp := hupper (k + 1)
    refine ⟨lt_min (by linarith) (lt_min (reserveWidth_small (k + 1)).1.1 (by linarith [ih.1])),
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    exact (min_le_left _ _).trans_lt (by linarith)

private def intervalBump {a b : ℝ} (h : a < b) : ContDiffBump ((a + b) / 2) :=
  ⟨(b - a) / 8, (b - a) / 4, by linarith, by linarith⟩

private lemma bump_tsupport {a b : ℝ} (h : a < b) :
    tsupport (intervalBump h) ⊆ Ioo a b := by
  rw [ContDiffBump.tsupport_eq]
  intro x hx
  have hdist : |x - (a + b) / 2| ≤ (b - a) / 4 := by
    simpa only [intervalBump, Metric.mem_closedBall, Real.dist_eq] using hx
  exact ⟨by linarith [(abs_le.mp hdist).1], by linarith [(abs_le.mp hdist).2]⟩

private def bumpMass {a b : ℝ} (h : a < b) : ℝ :=
  ∫ x, (intervalBump h x) ^ 2

private lemma bumpMass_pos {a b : ℝ} (h : a < b) : 0 < bumpMass h := by
  let g := intervalBump h
  have hc : Continuous (fun x => (g x) ^ 2) := g.continuous.pow 2
  have hs : HasCompactSupport (fun x => (g x) ^ 2) := by
    rw [show (fun x => (g x) ^ 2) = (⇑g : ℝ → ℝ) * ⇑g by
      funext x
      exact pow_two (g x)]
    exact g.hasCompactSupport.mul_right
  apply integral_pos_of_integrable_nonneg_nonzero hc (hc.integrable_of_hasCompactSupport hs)
    (fun x => sq_nonneg (g x)) (x := (a + b) / 2)
  rw [g.one_of_mem_closedBall (Metric.mem_closedBall_self g.rIn_pos.le)]
  norm_num

private def normalizedBump {a b : ℝ} (h : a < b) (t : ℝ) : ℂ :=
  ((Real.sqrt (bumpMass h))⁻¹ * intervalBump h t : ℝ)

private lemma normalizedBump_smooth {a b : ℝ} (h : a < b) (p : ℕ) :
    ContDiff ℝ p (normalizedBump h) := by
  exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (intervalBump h).contDiff)

private lemma normalizedBump_tsupport {a b : ℝ} (h : a < b) :
    tsupport (normalizedBump h) ⊆ Ioo a b := by
  refine (closure_mono ?_).trans (bump_tsupport h)
  intro x hx
  contrapose! hx
  simp [normalizedBump, Function.notMem_support.mp hx]

private lemma normalizedBump_norm {a b : ℝ} (h : a < b) :
    (∫ t, ‖normalizedBump h t‖ ^ 2) = 1 := by
  simp only [normalizedBump, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, integral_const_mul]
  change (Real.sqrt (bumpMass h))⁻¹ ^ 2 * bumpMass h = 1
  rw [inv_pow, Real.sq_sqrt (bumpMass_pos h).le, inv_mul_cancel₀ (bumpMass_pos h).ne']

-- Consecutive endpoints give intervals strictly below the upper edge and
-- suffice for every natural-number digit in a width interval.
private def digitEndpoint (d : ℝ) (i : ℕ) : ℝ := d - d / ((i : ℝ) + 2)

private lemma digitEndpoint_strictMono {d : ℝ} (hd : 0 < d) : StrictMono (digitEndpoint d) := by
  intro i j hij
  unfold digitEndpoint
  exact sub_lt_sub_left
    (div_lt_div_of_pos_left hd (by positivity) (by exact_mod_cast Nat.add_lt_add_right hij 2)) d

private lemma digitEndpoint_zero (d : ℝ) : digitEndpoint d 0 = d / 2 := by
  simp [digitEndpoint]
  ring

private lemma digitEndpoint_lt {d : ℝ} (hd : 0 < d) (i : ℕ) : digitEndpoint d i < d := by
  unfold digitEndpoint
  exact sub_lt_self d (by positivity)

private lemma digitSubset {d : ℝ} (hd : 0 < d) (i : ℕ) :
    Ioo (digitEndpoint d i) (digitEndpoint d (i + 1)) ⊆ Ioo (d / 2) d := by
  intro x hx
  refine ⟨?_, hx.2.trans (digitEndpoint_lt hd _)⟩
  rw [← digitEndpoint_zero d]
  exact ((digitEndpoint_strictMono hd).monotone (Nat.zero_le i)).trans_lt hx.1

private lemma digitIntervals_disjoint {d : ℝ} (hd : 0 < d) {i j : ℕ} (h : i ≠ j) :
    Disjoint (Ioo (digitEndpoint d i) (digitEndpoint d (i + 1)))
      (Ioo (digitEndpoint d j) (digitEndpoint d (j + 1))) := by
  apply Set.disjoint_left.2
  intro x hx hy
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact not_lt_of_ge ((digitEndpoint_strictMono hd).monotone hlt) (hy.1.trans hx.2)
  · exact not_lt_of_ge ((digitEndpoint_strictMono hd).monotone hgt) (hx.1.trans hy.2)

/-- Construct every radial digit after the width schedule has been selected. -/
def reserveOfWidths (H : Null.Harmonics) (δ : ℕ → ℝ)
    (small : ∀ k : ℕ, δ k ∈ Ioo (0 : ℝ) ((2 : ℝ) ^ (-(k : ℝ) ^ 2)) ∧ δ (k + 1) < δ k / 4) :
    BH.Body.Reserve H where
  δ := δ
  small := small
  g k i := normalizedBump (digitEndpoint_strictMono (small k).1.1 (Nat.lt_succ_self i))
  profiles k i := by
    have hd := (small k).1.1
    have hi := digitEndpoint_strictMono hd (Nat.lt_succ_self i)
    refine ⟨normalizedBump_smooth hi, (normalizedBump_tsupport hi).trans (digitSubset hd i),
      normalizedBump_norm hi, ?_⟩
    intro j hij
    have hj := digitEndpoint_strictMono hd (Nat.lt_succ_self j)
    exact (digitIntervals_disjoint hd hij).mono (normalizedBump_tsupport hi) (normalizedBump_tsupport hj)

/-- A radial reserve on any supplied harmonic basis. -/
def reserve (H : Null.Harmonics) : BH.Body.Reserve H :=
  reserveOfWidths H reserveWidth reserveWidth_small

/-- Construct a reserve below supplied positive upper bounds at each dyad.
The bounds can incorporate requirements from the pre-encoding columns. -/
def reserveBelow (H : Null.Harmonics) (upper : ℕ → ℝ) (hupper : ∀ k, 0 < upper k) :
    BH.Body.Reserve H :=
  reserveOfWidths H (widthsBelow upper) fun k => by
    have ⟨hpos, hcap, _⟩ := widthsBelow_spec hupper k
    refine ⟨⟨hpos, hcap.trans_lt (reserveWidth_small k).1.2⟩, ?_⟩
    have hnext : widthsBelow upper (k + 1) ≤ widthsBelow upper k / 8 :=
      (min_le_right _ _).trans (min_le_right _ _)
    exact hnext.trans_lt (by linarith)

theorem reserveBelow_width_lt (H : Null.Harmonics) (upper : ℕ → ℝ) (hupper : ∀ k, 0 < upper k) (k : ℕ) :
    (reserveBelow H upper hupper).δ k < upper k :=
  (widthsBelow_spec hupper k).2.2

/-- Every radial profile of a canonical reserve has compact support. -/
theorem reserveProfile_compact {H : Null.Harmonics} (A : BH.Body.Reserve H) (k i : ℕ) :
    HasCompactSupport (A.g k i) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := A.δ k / 2) (b := A.δ k))
  exact (subset_tsupport (A.g k i)).trans ((A.profiles k i).2.1.trans Ioo_subset_Icc_self)

private lemma reserveWidth_strictAnti {H : Null.Harmonics} (A : BH.Body.Reserve H) :
    StrictAnti A.δ := by
  apply strictAnti_nat_of_succ_lt
  intro k
  exact (A.small k).2.trans (by linarith [(A.small k).1.1])

/-- Distinct dyads have disjoint reserved radial intervals. -/
theorem reserveIntervals_disjoint {H : Null.Harmonics} (A : BH.Body.Reserve H) {k l : ℕ} (h : k ≠ l) :
    Disjoint (Ioo (A.δ k / 2) (A.δ k)) (Ioo (A.δ l / 2) (A.δ l)) := by
  have separated {j m : ℕ} (hjm : j < m) : A.δ m < A.δ j / 2 :=
    ((reserveWidth_strictAnti A).antitone (show j + 1 ≤ m from hjm)).trans_lt
      ((A.small j).2.trans (by linarith [(A.small j).1.1]))
  apply Set.disjoint_left.2
  intro t ht hu
  rcases lt_or_gt_of_ne h with hk | hl
  · exact (not_lt_of_ge ht.1.le) (hu.2.trans (separated hk))
  · exact (not_lt_of_ge hu.1.le) (ht.2.trans (separated hl))

/-- The whole family has disjoint supports across distinct pairs of dyad and digit. -/
theorem reserveProfiles_disjoint {H : Null.Harmonics} (A : BH.Body.Reserve H)
    {k l i j : ℕ} (h : (k, i) ≠ (l, j)) :
    Disjoint (tsupport (A.g k i)) (tsupport (A.g l j)) := by
  by_cases hkl : k = l
  · subst l
    exact (A.profiles k i).2.2.2 j (fun hij => h (by rw [hij]))
  · exact (reserveIntervals_disjoint A hkl).mono (A.profiles k i).2.1 (A.profiles l j).2.1

/-- A reserved dyad lies at most three dyad indices away. -/
theorem mem_reserve_neighbours_iff {j k : ℕ} :
    k ∈ BH.Body.neighbours j ↔ k ≤ j + 3 ∧ j ≤ k + 3 := by
  rw [BH.Body.neighbours, Finset.mem_Icc]
  omega

/-- At an eligible dyad the canonical seven addresses are distinct radial intervals. -/
theorem reserveSeven_disjoint {H : Null.Harmonics} (A : BH.Body.Reserve H) (j : ℕ) (hj : 3 ≤ j) :
    (BH.Body.neighbours j).card = 7 ∧ (↑(BH.Body.neighbours j) : Set ℕ).PairwiseDisjoint
      (fun k => Ioo (A.δ k / 2) (A.δ k)) :=
  ⟨BH.Body.reserveSeven j hj, fun _ _ _ _ h => reserveIntervals_disjoint A h⟩

end QG.Scalar.Binding
