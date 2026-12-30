import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOldScore
import QG.Scalar.BlackHoles.Microscopic.Residence.ContactProbability
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryReached
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-! Volume V, `sp:V:manyscore`. The exact threshold on the original
word walk through the given number of completed slots. -/

noncomputable section

open scoped Classical BigOperators ENNReal
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (Bin Mesh Gates transition index dimension part)
open QG.Canonical QG.Canonical.BH.IdleLaw QG.Scalar.Microscopic

namespace QG.Scalar.Evaporation.TerminalWalkScore

open private dimension_pos from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates
open private cavityWords_finite from QG.Scalar.BlackHoles.Microscopic.Residence.CavityCapacity

/-- Exactly one original emitted word at each contact, in chronological order. -/
abbrev WordPath (n : ℕ) := Fin n → QG.ScalarModel.BH.IdleLaw.Word

private def consEquiv (n : ℕ) : QG.ScalarModel.BH.IdleLaw.Word × WordPath n ≃ WordPath (n + 1) :=
  Fin.consEquiv fun _ => QG.ScalarModel.BH.IdleLaw.Word

private theorem consEquiv_apply {n : ℕ} (a : QG.ScalarModel.BH.IdleLaw.Word × WordPath n) :
    consEquiv n a = Fin.cons a.1 a.2 := rfl

variable {s : QG.ScalarModel.BH.IdleLaw.Setting} {d : Mesh s} {F : Barrier}

def terminalLevel : (n m : ℕ) → WordPath n → ℕ
  | 0, m, _ => m
  | n + 1, m, w => terminalLevel n (m - index (w 0)) (Fin.tail w)

/-- Product of the contact probabilities on the same succession of levels. -/
def pathWeight (g : Gates F d) : (n m : ℕ) → WordPath n → ℝ
  | 0, _, _ => 1
  | n + 1, m, w =>
    transition g m (w 0) * pathWeight g n (m - index (w 0)) (Fin.tail w)

/-- Sum of negative log transition probabilities on the same path.
Paths with a zero factor have zero mass. -/
def pathSurprisal (g : Gates F d) : (n m : ℕ) → WordPath n → ℝ
  | 0, _, _ => 0
  | n + 1, m, w =>
    -Real.log (transition g m (w 0)) + pathSurprisal g n (m - index (w 0)) (Fin.tail w)

private theorem transition_nonneg (g : Gates F d) (m : ℕ) (a : QG.ScalarModel.BH.IdleLaw.Word) :
    0 ≤ transition g m a := by
  unfold QG.ScalarModel.BH.IdleLaw.transition
  exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Nat.cast_nonneg _)

theorem pathWeight_nonneg (g : Gates F d) (n m : ℕ) (w : WordPath n) :
    0 ≤ pathWeight g n m w := by
  induction n generalizing m with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg (transition_nonneg g _ _) (ih _ _)

private theorem transition_ofReal_total (g : Gates F d) (m : ℕ) :
    (∑' a, ENNReal.ofReal (transition g m a)) = 1 := by
  have ht := transition_hasSum_one g m (dimension_pos d m)
  rw [← ENNReal.ofReal_tsum_of_nonneg (transition_nonneg g m) ht.summable,
    ht.tsum_eq, ENNReal.ofReal_one]

private theorem pathWeight_ofReal_total (g : Gates F d) (n m : ℕ) :
    (∑' w : WordPath n, ENNReal.ofReal (pathWeight g n m w)) = 1 := by
  induction n generalizing m with
  | zero =>
    let : Unique (WordPath 0) :=
      ⟨⟨Fin.elim0⟩, fun _ => funext fun j => Fin.elim0 j⟩
    simp [pathWeight]
  | succ n ih =>
    rw [← (consEquiv n).tsum_eq, ENNReal.tsum_prod']
    simp only [consEquiv_apply, pathWeight, Fin.cons_zero, Fin.tail_cons]
    simp_rw [ENNReal.ofReal_mul (transition_nonneg g m _), ENNReal.tsum_mul_left, ih, mul_one]
    exact transition_ofReal_total g m

/-- The probability mass function on original length-`n` word paths. -/
def walkLaw (g : Gates F d) (n m : ℕ) : PMF (WordPath n) :=
  ⟨fun w => ENNReal.ofReal (pathWeight g n m w),
    ENNReal.summable.hasSum_iff.mpr (pathWeight_ofReal_total g n m)⟩

private theorem pathWeight_summable (g : Gates F d) (n m : ℕ) :
    Summable (pathWeight g n m) := by
  have h := ENNReal.summable_toReal ((walkLaw g n m).tsum_coe_ne_top)
  have he (w : WordPath n) : ((walkLaw g n m) w).toReal = pathWeight g n m w :=
    ENNReal.toReal_ofReal (pathWeight_nonneg g n m w)
  exact h.congr he

/-- The strict information threshold uses the terminal dimension of this same draw. -/
def thresholdEvent (g : Gates F d) (n m : ℕ) (b : ℝ) : Set (WordPath n) :=
  {w | Real.log (dimension d (terminalLevel n m w)) < b + pathSurprisal g n m w}

/-- The path's mass when it passes the strict threshold. -/
def thresholdWeight (g : Gates F d) (n m : ℕ) (b : ℝ) (w : WordPath n) : ℝ :=
  if w ∈ thresholdEvent g n m b then pathWeight g n m w else 0

private theorem thresholdWeight_summable (g : Gates F d) (n m : ℕ) (b : ℝ) :
    Summable (thresholdWeight g n m b) :=
  Summable.of_nonneg_of_le
    (fun w => by unfold thresholdWeight; split <;> simp [pathWeight_nonneg])
    (fun w => by unfold thresholdWeight; split <;> simp [pathWeight_nonneg])
    (pathWeight_summable g n m)

private theorem thresholdWeight_cons (g : Gates F d) (n m : ℕ) (b : ℝ)
    (a : QG.ScalarModel.BH.IdleLaw.Word) (w : WordPath n) :
    thresholdWeight g (n + 1) m b (Fin.cons a w) =
      transition g m a * thresholdWeight g n (m - index a) (b - Real.log (transition g m a)) w := by
  have he : Fin.cons a w ∈ thresholdEvent g (n + 1) m b ↔
      w ∈ thresholdEvent g n (m - index a) (b - Real.log (transition g m a)) := by
    simp only [thresholdEvent, Set.mem_ofPred_eq, terminalLevel, pathSurprisal, Fin.cons_zero, Fin.tail_cons]
    rw [sub_eq_add_neg, add_assoc]
  simp only [thresholdWeight, he, pathWeight, Fin.cons_zero, Fin.tail_cons]
  split <;> simp

variable {c : Constants} {x : Realized c} {f : Factors x} {v : Field x} {J : ℝ}
variable {B : QG.Canonical.BH.System v f J F} (P : Opening B s)

/-- Unroll the canonical recursion on all original paths of the specified length. -/
theorem score_eq_tsum (n m : ℕ) (b : ℝ) :
    score P n m b = ∑' w : WordPath n, thresholdWeight P.gates n m b w := by
  induction n generalizing m b with
  | zero =>
    let : Unique (WordPath 0) :=
      ⟨⟨Fin.elim0⟩, fun _ => funext fun j => Fin.elim0 j⟩
    simp [score, thresholdWeight, thresholdEvent, pathWeight, terminalLevel, pathSurprisal]
  | succ n ih =>
    let e := consEquiv n
    have hs := (thresholdWeight_summable P.gates (n + 1) m b).comp_injective e.injective
    rw [← e.tsum_eq]
    change score P (n + 1) m b = ∑' q, (thresholdWeight P.gates (n + 1) m b ∘ e) q
    rw [hs.tsum_prod]
    simp only [score, ih, Function.comp_apply, e, consEquiv_apply, thresholdWeight_cons,
      tsum_mul_left]

/-- The probability of the strict event in the discrete word law. -/
def thresholdProbability (g : Gates F d) (n m : ℕ) (b : ℝ) : ℝ :=
  ((@PMF.toMeasure (WordPath n) ⊤ (walkLaw g n m)) (thresholdEvent g n m b)).toReal

/-- The original word law gives the canonical score as the probability of
the strict threshold, on the discrete measurable space of word paths. -/
theorem score_eq_probability (n m : ℕ) (b : ℝ) :
    score P n m b = thresholdProbability P.gates n m b := by
  unfold thresholdProbability
  let : MeasurableSpace (WordPath n) := ⊤
  have hm : MeasurableSet (thresholdEvent P.gates n m b) := trivial
  rw [PMF.toMeasure_apply _ hm, ENNReal.tsum_toReal_eq, score_eq_tsum]
  · apply tsum_congr
    intro w
    by_cases hw : w ∈ thresholdEvent P.gates n m b
    · simp only [thresholdWeight, ite_eq_left hw, Set.indicator_of_mem hw]
      exact (ENNReal.toReal_ofReal (pathWeight_nonneg _ _ _ _)).symm
    · simp [thresholdWeight, hw]
  · intro w
    by_cases hw : w ∈ thresholdEvent P.gates n m b
    · rw [Set.indicator_of_mem hw]
      exact (walkLaw P.gates n m).apply_ne_top w
    · simp [hw]

private theorem stationary_positiveWords_finite (g : Gates F d) {m : ℕ}
    (hm : m ∈ stationaryUsed d) :
    {a : QG.ScalarModel.BH.IdleLaw.Word | 0 < transition g m a}.Finite := by
  have ordinary (h : QG.ScalarModel.BH.IdleLaw.main d m ∨ QG.ScalarModel.BH.IdleLaw.lowRange d m) :
      {a : QG.ScalarModel.BH.IdleLaw.Word | 0 < transition g m a}.Finite := by
    let : Finite (CavityWords (g.slots.I m) m) :=
      cavityWords_finite fun j hj => ((g.slots.bands m j).mp hj).1
    apply (Set.finite_range (fun a : CavityWords (g.slots.I m) m => a.val)).subset
    intro a ha
    exact ⟨⟨a, (stationaryTransition_ordinary h ha).2, (stationaryTransition_charge ha).1⟩, rfl⟩
  rcases hm with hzero | hmain | hlow | hboundary
  · apply (Set.finite_singleton (0 : QG.ScalarModel.BH.IdleLaw.Word)).subset
    intro a ha
    change a = 0
    by_contra hne
    have hlt := stationaryTransition_strict ha hne
    have hm0 : m = 0 := hzero
    omega
  · exact ordinary (Or.inl hmain)
  · exact ordinary (Or.inr hlow)
  · obtain ⟨fit, hfit⟩ := g.last m hboundary
    apply ((Set.finite_range fit).insert 0).subset
    intro a ha
    obtain ⟨j, k, hC⟩ := stationaryTransition_pos_iff.mp ha
    rcases (hfit j).2.2 _ hC with h | h
    · exact Or.inl (congrArg (fun b : QG.ScalarModel.BH.IdleLaw.Address => b.2.2) h)
    · exact Or.inr ⟨j, (congrArg (fun b : QG.ScalarModel.BH.IdleLaw.Address => b.2.2) h).symm⟩

private theorem stationary_positivePaths_finite (g : Gates F d)
    (hs : 0 < QG.ScalarModel.BH.IdleLaw.spacing s) (hR : 0 ≤ s.2.1)
    (hsep : d.C * Real.sqrt (QG.ScalarModel.BH.IdleLaw.length₂ s) < d.x₀ * s.2.1)
    (n m : ℕ) (hm : m ∈ stationaryUsed d) :
    {w : WordPath n | 0 < pathWeight g n m w}.Finite := by
  induction n generalizing m with
  | zero =>
    let : Unique (WordPath 0) :=
      ⟨⟨Fin.elim0⟩, fun _ => funext fun j => Fin.elim0 j⟩
    exact Set.toFinite _
  | succ n ih =>
    let paths (a : QG.ScalarModel.BH.IdleLaw.Word) :=
      (fun w : WordPath n => (Fin.cons a w : WordPath (n + 1))) ''
        {w : WordPath n | 0 < pathWeight g n (m - index a) w}
    have hf := (stationary_positiveWords_finite g hm).biUnion (t := paths) fun a ha =>
      (ih _ (stationaryUsed_step hs hR hsep hm ha)).image _
    apply hf.subset
    intro w hw
    change 0 < transition g m (w 0) * pathWeight g n (m - index (w 0)) (Fin.tail w) at hw
    have ha := pos_of_mul_pos_left hw (pathWeight_nonneg g n (m - index (w 0)) (Fin.tail w))
    have htail := pos_of_mul_pos_right hw (transition_nonneg g m (w 0))
    exact Set.mem_iUnion₂.mpr ⟨w 0, ha, Fin.tail w, htail, Fin.cons_self_tail w⟩

/-- Exactly the positive original histories, on the stationary levels.
The finite ordinary lists come from the cavity occupation box. -/
def stationaryPaths (g : Gates F d)
    (hs : 0 < QG.ScalarModel.BH.IdleLaw.spacing s) (hR : 0 ≤ s.2.1)
    (hsep : d.C * Real.sqrt (QG.ScalarModel.BH.IdleLaw.length₂ s) < d.x₀ * s.2.1)
    (n m : ℕ) (hm : m ∈ stationaryUsed d) : Finset (WordPath n) :=
  (stationary_positivePaths_finite g hs hR hsep n m hm).toFinset

theorem mem_stationaryPaths (g : Gates F d)
    (hs : 0 < QG.ScalarModel.BH.IdleLaw.spacing s) (hR : 0 ≤ s.2.1)
    (hsep : d.C * Real.sqrt (QG.ScalarModel.BH.IdleLaw.length₂ s) < d.x₀ * s.2.1)
    (n m : ℕ) (hm : m ∈ stationaryUsed d) (w : WordPath n) :
    w ∈ stationaryPaths g hs hR hsep n m hm ↔ 0 < pathWeight g n m w := by
  simp [stationaryPaths]

/-- The stationary score is the finite mass of the positive original paths
that pass the strict information threshold. -/
theorem score_eq_sum_stationary
    (hs : 0 < QG.ScalarModel.BH.IdleLaw.spacing s) (hR : 0 ≤ s.2.1)
    (hsep : P.d.C * Real.sqrt (QG.ScalarModel.BH.IdleLaw.length₂ s) < P.d.x₀ * s.2.1)
    (n m : ℕ) (hm : m ∈ stationaryUsed P.d) (b : ℝ) :
    score P n m b =
      ∑ w ∈ stationaryPaths P.gates hs hR hsep n m hm, thresholdWeight P.gates n m b w := by
  rw [score_eq_tsum]
  apply tsum_eq_sum
  intro w hw
  have hz : pathWeight P.gates n m w = 0 :=
    le_antisymm (le_of_not_gt (fun h => hw ((mem_stationaryPaths ..).mpr h)))
      (pathWeight_nonneg P.gates n m w)
  simp [thresholdWeight, hz]

section Aggregate

open TerminalOldScore

variable {i : Bool} {R : ℝ} {r₀ : Radius} {p : Body.Calibration r₀}
  {Y : Body.Assignment f p} {T : Table B} {D : Placement Y T}
  {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first} {L : Chart D} {N : Link D L}
  (Z : Sorted N A i h)

/-- The bare setting weights and old Gram eigenvalues mix independent draws
from the opening's original word law through the canonical date. -/
def walkProb (y : ℝ) : ℝ :=
  ∑ a ∈ Z.settings, if 0 < Z.bareWeight a then
    let P := T.atKey a
    Z.bareWeight a * ∑ j : Fin P.orient,
      let u := bareEigenvalue Z a j
      u * thresholdProbability P.gates (stepAt P R (QG.Canonical.BH.origin B.Y i R) y)
        P.initial (-Real.log u)
  else 0

theorem scores_prob_eq_walkProb (y : ℝ) : (scores Z).prob y = walkProb Z y := by
  rw [scores_prob]
  simp only [gramProb, walkProb, score_eq_probability]

/-- The reached peak comparison expressed with the exact word-walk probability. -/
theorem aggregate_iff_walkProb (ξ ε : ℝ) :
    aggregate (scores Z) ξ ε ↔
      ∀ ρ : State Letters, ∀ τ, Reduced Z.Y.record.pull ρ τ →
        ∀ y, Page.peak Z.Y.d τ Z.Y.last y (ξ * R) →
          |walkProb Z y - Page.fraction F| ≤ ε ∧ Page.peakRead (Z.Y.bit y) (walkProb Z y) ε := by
  simp only [aggregate, scores_prob_eq_walkProb]

end Aggregate

end QG.Scalar.Evaporation.TerminalWalkScore
