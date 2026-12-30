import QG.Scalar.BlackHoles.Records.Histories.BottomContact
import QG.Scalar.BlackHoles.Records.Histories.LowMassContraction
import QG.Scalar.BlackHoles.Records.Histories.JointEvent

/-! Exact mean terminal Born probabilities and the depletion event on one draw. -/

noncomputable section
open scoped Classical ComplexOrder MatrixOrder

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- The Born weight of an event on the full histories of the canonical tape. -/
def terminalBornEvent (z : Draw t) (ρ : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ)
    (E : Path t → Prop) : ℝ :=
  ∑ π : Path t, if E π then matrixHistoryMass t z π (t.slots * t.rounds) ρ else 0

/-- The average Born weight of any full-history event is its numerical
weight. The event may use the first passage to the terminal regime. -/
theorem terminalBornEvent_average (hR : 0 < R)
    (ρ : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) (E : Path t → Prop) :
    realAverage (fun z => terminalBornEvent t z ρ E) = pathEventWeight t E := by
  rw [realAverage_formula]
  unfold terminalBornEvent pathEventWeight
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases h : E π
  · simp only [h, ite_true]
    rw [← realAverage_formula, matrixHistoryMass_average t hR π le_rfl ρ hρ htr, pathLaw_full]
  · simp [h]

/-- On one draw, the true Born weight of any fixed classical bad set is
small for every input density in a supplied finite family. -/
theorem terminalBornEvent_simultaneous {I : Type} [Fintype I] (hR : 0 < R)
    (ρ : I → Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ)
    (hρ : ∀ a, (ρ a).PosSemidef) (htr : ∀ a, (ρ a).trace = 1)
    (E : Path t → Prop) {q : ℝ} (hq : 0 < q) :
    1 - (Fintype.card I : ℝ) * (pathEventWeight t E / q) ≤
      probabilityOf (fun z => ∀ a, terminalBornEvent t z (ρ a) E ≤ q) := by
  let _ := draw_nonempty t
  apply probabilityOf_forall_fintype_lower _
    (bound := fun _ => pathEventWeight t E / q)
  · intro a
    have hm := probabilityOf_markov (fun z => terminalBornEvent t z (ρ a) E)
      (fun z => Finset.sum_nonneg fun π _ => by
        split_ifs
        · exact matrixHistoryMass_nonneg t z π _ _ (hρ a)
        · rfl) hq
    rw [← realAverage_formula, terminalBornEvent_average t hR _ (hρ a) (htr a)] at hm
    exact (probabilityOf_mono (fun _ h => (lt_of_not_ge h).le)).trans hm
  · simp

/-- After entry below the small-product cap, the killed-energy estimate and
the deterministic bottom rule bound the terminal nonempty event. The
remaining error is the probability of missing the cap at the entry round. -/
theorem terminalNonempty_le_smallProduct (hR : 0 < R) (hj : 1 ≤ jMax d R)
    {r m cap : ℕ} (hrm : r ≤ m) (hmt : m ≤ t.rounds)
    (hsmall : massLevel d R cap * massLevel d R (jMax d R) ≤ 1 / 4 ∧
      2 * (massLevel d R cap * massLevel d R (jMax d R)) ≤
        min (Real.log 2 / d.rate) (1 / (2 * d.rate)))
    (hbudget : ∀ π : Path t, D d R (prior t π (t.slots * m)) = 1 →
      m + prior t π (t.slots * m) ≤ t.rounds) :
    pathEventWeight t (fun π => prior t π (t.slots * t.rounds) ≠ 0) ≤
      pathEventWeight t (fun π => cap < prior t π (t.slots * r)) +
      (Real.exp (-(lowMassContractionRate d * (((m - r : ℕ) : ℝ) * lowMassRoundExposure d R))) *
        (massLevel d R cap * pathEventWeight t (fun π => prior t π (t.slots * r) ≤ cap))) /
        Real.sqrt (Real.log 2 / d.rate) := by
  let E (π : Path t) := prior t π (t.slots * t.rounds) ≠ 0
  let A (π : Path t) := cap < prior t π (t.slots * r)
  let B (π : Path t) := prior t π (t.slots * r) ≤ cap ∧ 1 < D d R (prior t π (t.slots * m))
  have hcharge : pathEventWeight t E ≤ pathEventWeight t A + pathEventWeight t B := by
    unfold pathEventWeight
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro π _
    have hp := path_probability_nonneg t hR π
    by_cases hπ : probability t π = 0
    · simp [hπ]
    by_cases he : E π
    · by_cases ha : A π
      · simp only [he, ha, ite_true, le_add_iff_nonneg_right]
        split_ifs <;> first | exact hp | exact le_rfl
      · have hD : D d R (prior t π (t.slots * m)) ≠ 1 :=
          fun hd => he (bottomContact_terminal_zero t hR hj π hπ le_rfl hd (hbudget π hd))
        have hb : B π := ⟨le_of_not_gt ha, by
          have hd := dim_pos d R (prior t π (t.slots * m))
          omega⟩
        simp [he, ha, hb]
    · simp only [he, ite_false]
      exact add_nonneg (by split_ifs <;> first | exact hp | exact le_rfl) (by split_ifs <;> first | exact hp | exact le_rfl)
  exact hcharge.trans (add_le_add le_rfl (lowMassAlive_completeRounds_le_exp t hR hrm hmt hsmall))

end QG.Scalar.Records
