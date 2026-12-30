import QG.Scalar.BlackHoles.Records.Histories.ThermalMassWindow
import QG.Scalar.BlackHoles.Records.Histories.ThermalEntropyQuadrature
import QG.Scalar.BlackHoles.Records.Histories.HistoryWindowTests

/-! Retained prefixes with both mass and surprisal restricted. -/

noncomputable section
open Filter
open scoped Classical Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Records
open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- The two-sided mass and surprisal test of a single prefix. -/
def thermalWindowTest (m floor : ℕ) (radius a b : ℝ) (π : Path t) : Prop :=
  floor ≤ prior t π m ∧
  |d.δ * (prior t π m : ℝ) - thermalPrefixReference t m| ≤ radius ∧
  0 < pathLaw t π m ∧ -Real.log (pathLaw t π m) ∈ Set.Icc a b

/-- Take a single representative of every retained prefix. -/
def thermalRetainedHistoryPaths (m floor : ℕ) (τ : Path t) (radius a b : ℝ) : Finset (Path t) :=
  (fixedSuffixHistories t m τ).filter (thermalWindowTest t m floor radius a b)

/-- A bad mass trajectory leaves the floor or the tracking window at some prefix. -/
def thermalHistoryMassBad (m floor : ℕ) (radius : ℝ) (π : Path t) : Prop :=
  ∃ j : Fin (m + 1), prior t π j.val < floor ∨
    radius < |d.δ * (prior t π j.val : ℝ) - thermalPrefixReference t j.val|

/-- The stopped surprisal leaves its predictable window at some prefix. -/
def thermalHistorySurprisalBad (m floor : ℕ) (β : ℝ) (π : Path t) : Prop :=
  probability t π ≠ 0 ∧ ∃ j : Fin (m + 1), (∀ i < j.val, floor ≤ prior t π i) ∧
    β ≤ |-Real.log (pathLaw t π j.val) - contactMeanPrefix t (contactSurprisalIncrement t) π j.val|

theorem thermalRetained_suffix {m floor : ℕ} {τ : Path t} {radius a b : ℝ}
    {π : Path t} (hπ : π ∈ thermalRetainedHistoryPaths t m floor τ radius a b) :
    ∀ j : t.Port, m ≤ j.val → π j = τ j :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).2

theorem thermalRetainedHistoryPaths_weight_eq (hR : 0 < R) {m floor : ℕ}
    (hm : m ≤ t.slots * t.rounds) (τ : Path t) (radius a b : ℝ) :
    (∑ π ∈ thermalRetainedHistoryPaths t m floor τ radius a b, pathLaw t π m) =
      pathEventWeight t (thermalWindowTest t m floor radius a b) := by
  unfold thermalRetainedHistoryPaths
  refine historySelection_weight_eq t hR hm τ (thermalWindowTest t m floor radius a b) ?_
  intro π π' h
  unfold thermalWindowTest
  rw [pathLaw_prefix_congr t h, prior_eq_of_prefix_agrees t h]

theorem thermalRetainedHistoryPaths_bounds (hR : 0 < R) {m floor : ℕ}
    (hm : m ≤ t.slots * t.rounds) (τ : Path t) (radius a b : ℝ) :
    let S := thermalRetainedHistoryPaths t m floor τ radius a b
    (S.card : ℝ) ≤ Real.exp b ∧ ∀ π ∈ S, pathLaw t π m ≤ Real.exp (-a) := by
  exact historySurprisal_window_bounds t hR _ hm τ (fun _ hπ => thermalRetained_suffix t hπ)
    (fun _ hπ => (Finset.mem_filter.mp hπ).2.2.2)

/-- A joint mass and predictable entropy estimate gives a two-sided retained
window for the same numerical and Born ensembles. -/
theorem thermalRetainedHistoryPaths_mass_ge (hR : 0 < R) {m floor : ℕ}
    (hm : m ≤ t.slots * t.rounds) (τ : Path t) (z : Draw t)
    (ρ : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ)
    {radius β ε pMass pSurprisal : ℝ}
    (hmass : pathEventWeight t (thermalHistoryMassBad t m floor radius) ≤ pMass)
    (hsurprisal : pathEventWeight t (thermalHistorySurprisalBad t m floor β) ≤ pSurprisal)
    (hpredictable : ∀ π, probability t π ≠ 0 → ¬ thermalHistoryMassBad t m floor radius π →
      |contactMeanPrefix t (contactSurprisalIncrement t) π m - thermalEntropyReference t m| ≤ ε) :
    let a := thermalEntropyReference t m - (β + ε)
    let b := thermalEntropyReference t m + (β + ε)
    let S := thermalRetainedHistoryPaths t m floor τ radius a b
    1 - (pMass + pSurprisal) ≤ (∑ π ∈ S, pathLaw t π m) ∧
      1 - (pMass + pSurprisal) - matrixHistoryDiscrepancy t z ρ m floor ≤
        ∑ π ∈ S, matrixHistoryMass t z π m ρ := by
  let a := thermalEntropyReference t m - (β + ε)
  let b := thermalEntropyReference t m + (β + ε)
  let E := thermalWindowTest t m floor radius a b
  let A := thermalHistoryMassBad t m floor radius
  let B := thermalHistorySurprisalBad t m floor β
  have hselect (π : Path t) (hπ : probability t π ≠ 0) (hA : ¬ A π) (hB : ¬ B π) : E π := by
    have hmass (j : ℕ) (hj : j ≤ m) : floor ≤ prior t π j ∧
        |d.δ * (prior t π j : ℝ) - thermalPrefixReference t j| ≤ radius := by
      have hx := not_or.mp (fun h => hA ⟨⟨j, Nat.lt_succ_of_le hj⟩, h⟩)
      exact ⟨le_of_not_gt hx.1, le_of_not_gt hx.2⟩
    have hpath : 0 < pathLaw t π m := by
      unfold pathLaw
      refine Finset.prod_pos fun u _ => ?_
      by_cases hu : u.val < m
      · rw [ite_eq_left hu]
        exact lt_of_le_of_ne (contactLaw_nonneg t hR u _ _)
          (fun h => hπ (Finset.prod_eq_zero (Finset.mem_univ u) h.symm))
      · rw [ite_eq_right hu]
        exact zero_lt_one
    have hfluct : |-Real.log (pathLaw t π m) -
        contactMeanPrefix t (contactSurprisalIncrement t) π m| ≤ β :=
      (lt_of_not_ge (fun h => hB ⟨hπ, ⟨m, Nat.lt_succ_self m⟩,
        fun j hj => (hmass j hj.le).1, h⟩)).le
    have herror : |-Real.log (pathLaw t π m) - thermalEntropyReference t m| ≤ β + ε := by
      rw [show -Real.log (pathLaw t π m) - thermalEntropyReference t m =
        (-Real.log (pathLaw t π m) - contactMeanPrefix t (contactSurprisalIncrement t) π m) +
          (contactMeanPrefix t (contactSurprisalIncrement t) π m - thermalEntropyReference t m) by ring]
      exact (abs_add_le ..).trans (add_le_add hfluct (hpredictable π hπ hA))
    obtain ⟨hl, hu⟩ := abs_le.mp herror
    refine ⟨(hmass m le_rfl).1, (hmass m le_rfl).2, hpath, ?_⟩
    exact ⟨by dsimp only [a]; linarith only [hl], by dsimp only [b]; linarith only [hu]⟩
  let w (P : Path t → Prop) (π : Path t) := if P π then probability t π else 0
  have hw (P : Path t → Prop) (π : Path t) : 0 ≤ w P π := by
    unfold w
    split
    · exact path_probability_nonneg t hR π
    · rfl
  have hpoint (π : Path t) : probability t π ≤ w E π + w A π + w B π := by
    by_cases hπ : probability t π = 0
    · rw [hπ]
      exact add_nonneg (add_nonneg (hw _ _) (hw _ _)) (hw _ _)
    by_cases hA : A π
    · simp only [w, ite_eq_left hA]
      linarith only [hw E π, hw B π]
    by_cases hB : B π
    · simp only [w, ite_eq_right hA, ite_eq_left hB, add_zero]
      linarith only [hw E π]
    · simp [w, hA, hB, hselect π hπ hA hB]
  have htotal := Finset.sum_le_sum (s := Finset.univ) (fun π _ => hpoint π)
  simp only [path_probability_sum t hR, Finset.sum_add_distrib] at htotal
  change 1 ≤ pathEventWeight t E + pathEventWeight t A + pathEventWeight t B at htotal
  have hweights := thermalRetainedHistoryPaths_weight_eq t hR (floor := floor) hm τ radius a b
  have hnum : 1 - (pMass + pSurprisal) ≤
      ∑ π ∈ thermalRetainedHistoryPaths t m floor τ radius a b, pathLaw t π m := by
    rw [hweights]
    linarith only [htotal, hmass, hsurprisal]
  have hborn := historySelection_mass_error t z hm τ
    (thermalRetainedHistoryPaths t m floor τ radius a b)
    (fun _ hπ => thermalRetained_suffix t hπ) (fun _ hπ => (Finset.mem_filter.mp hπ).2.1) ρ
  exact ⟨hnum, by linarith only [hnum, (abs_le.mp hborn).1]⟩

end QG.Scalar.Records
