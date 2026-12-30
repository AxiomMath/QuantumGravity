import QG.Canonical.OperatedLimits
import QG.Witness.HistoryBounds

/-! Transfer a bound on the entire recorded ensemble to the certified
disjoint event readings, with the idle retained throughout. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration

open QG.ScalarModel QG.Recognition QG.Witness
open QG.Canonical QG.Canonical.OperatedLimits

variable {c : Constants} {x : Realized c} {r : Request x.H}
  {R : Type} [Countable R] {n : ℕ}

/-- The disjoint tests read the new record while retaining the original
record and the quantum spectator. -/
def wholeRecordTest (D : Fin n → Set r.outcome) (B : Fin n → Op (joint r.port R))
    (z : OperatedLimits.History × r.outcome) : Op (joint r.port R) :=
  ∑ j, (Prod.snd ⁻¹' D j).indicator (fun _ => B j) z

theorem wholeRecordTest_measurable (D : Fin n → Set r.outcome)
    (hD : ∀ j, MeasurableSet (D j)) (B : Fin n → Op (joint r.port R))
    (u v : (joint r.port R).E) :
    Measurable fun z => ⟪u, wholeRecordTest D B z v⟫_ℂ := by
  simp only [wholeRecordTest, sum_apply, inner_sum]
  apply Finset.measurable_fun_sum
  intro j _
  have he (z : OperatedLimits.History × r.outcome) :
      ⟪u, (Prod.snd ⁻¹' D j).indicator (fun _ => B j) z v⟫_ℂ =
        (Prod.snd ⁻¹' D j).indicator (fun _ => ⟪u, B j v⟫_ℂ) z := by
    by_cases hz : z ∈ Prod.snd ⁻¹' D j <;> simp [hz]
  simp_rw [he]
  exact measurable_const.indicator (measurable_snd (hD j))

theorem wholeRecordTest_bound (D : Fin n → Set r.outcome)
    (hPair : Pairwise fun j k => Disjoint (D j) (D k))
    (B : Fin n → Op (joint r.port R)) (hB : ∀ j, ‖B j‖ ≤ 1)
    (z : OperatedLimits.History × r.outcome) : ‖wholeRecordTest D B z‖ ≤ 1 := by
  classical
  unfold wholeRecordTest
  by_cases hz : ∃ j, z.2 ∈ D j
  · obtain ⟨j, hj⟩ := hz
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [Set.indicator_of_mem (show z ∈ Prod.snd ⁻¹' D j from hj)]
      exact hB j
    · intro k _ hkj
      have hk : z ∉ Prod.snd ⁻¹' D k := fun hm => Set.disjoint_left.mp (hPair hkj) hm hj
      exact Set.indicator_of_notMem hk _
  · have hzero (j : Fin n) : (Prod.snd ⁻¹' D j).indicator (fun _ => B j) z = 0 :=
      Set.indicator_of_notMem (show z ∉ Prod.snd ⁻¹' D j from fun hj => hz ⟨j, hj⟩) _
    rw [Finset.sum_eq_zero fun j _ => hzero j, norm_zero]
    exact zero_le_one

/-- Evaluation of the joint record test equals the finite sum of the
actual amplified event readings at the stored history. -/
theorem read_eq_advance_evaluate (P : Run x r) (ρ : State (joint x.H R))
    (D : Fin n → Set r.outcome) (hD : ∀ j, MeasurableSet (D j))
    (B : Fin n → Op (joint r.port R)) :
    OperatedLimits.read P ρ D B =
      (advance (initial r.history ρ) (extendInstrument R P)).evaluate (wholeRecordTest D B) := by
  let W := advance (initial r.history ρ) (extendInstrument R P)
  let E : Fin n → Set (OperatedLimits.History × r.outcome) := fun j => Prod.snd ⁻¹' D j
  have hE (j : Fin n) : MeasurableSet (E j) := measurable_snd (hD j)
  have he (j : Fin n) (z : OperatedLimits.History × r.outcome) :
      (W.state z).read ((E j).indicator (fun _ => B j) z) =
        (E j).indicator (fun y => (W.state y).read (B j)) z := by
    by_cases hz : z ∈ E j <;> simp [hz, Density.read]
  symm
  change (∫ z, readFunctional (W.state z) (∑ j, (E j).indicator (fun _ => B j) z) ∂W.law) = _
  simp only [map_sum]
  change (∫ z, ∑ j, (W.state z).read ((E j).indicator (fun _ => B j) z) ∂W.law) = _
  rw [integral_finsetSum _ (fun j _ => by
    simp_rw [he j]
    exact (W.integrable (B j)).indicator (hE j))]
  unfold OperatedLimits.read
  refine Finset.sum_congr rfl fun j _ => ?_
  change W.evaluate ((E j).indicator (fun _ => B j)) = _
  rw [W.evaluateOn (hE j)]
  have hsection : Prod.mk r.history ⁻¹' E j = D j := by
    ext y
    rfl
  simpa only [W, initial, integral_dirac, hsection] using
    advanceRead (initial r.history ρ) (extendInstrument R P) (hE j) (B j)

/-- A bound on the full advanced ensembles controls all finite disjoint
tests with the same constant. The two states can have different stocks. -/
theorem read_sub_le_of_advanced {P Q : Run x r} {ρ σ : State (joint x.H R)} {δ : ℝ}
    (h : ReadingBound (advance (initial r.history ρ) (extendInstrument R P))
      (advance (initial r.history σ) (extendInstrument R Q)) δ)
    (D : Fin n → Set r.outcome) (hD : ∀ j, MeasurableSet (D j))
    (hPair : Pairwise fun j k => Disjoint (D j) (D k))
    (B : Fin n → Op (joint r.port R)) (hB : ∀ j, ‖B j‖ ≤ 1) :
    ‖OperatedLimits.read P ρ D B - OperatedLimits.read Q σ D B‖ ≤ δ := by
  rw [read_eq_advance_evaluate P ρ D hD B, read_eq_advance_evaluate Q σ D hD B]
  exact h (wholeRecordTest D B) (wholeRecordTest_measurable D hD B)
    (wholeRecordTest_bound D hPair B hB)

/-- A common whole instrument contracts an input predual estimate even
when the output observable varies over the recorded events. -/
theorem read_sub_le_of_predual (P : Run x r) {ρ σ : State (joint x.H R)} {δ : ℝ}
    (h : predual ρ σ ≤ δ) (D : Fin n → Set r.outcome) (hD : ∀ j, MeasurableSet (D j))
    (hPair : Pairwise fun j k => Disjoint (D j) (D k))
    (B : Fin n → Op (joint r.port R)) (hB : ∀ j, ‖B j‖ ≤ 1) :
    ‖OperatedLimits.read P ρ D B - OperatedLimits.read P σ D B‖ ≤ δ :=
  read_sub_le_of_advanced ((ReadingBound.initialBound r.history h).next (extendInstrument R P))
    D hD hPair B hB

/-- The bound is uniform over every countable idle and all joint inputs
with the promised marginal. -/
theorem completeAt_of_advanced {P : Run x r} {δ ε : ℝ} (hδε : δ < ε)
    (h : ∀ (R : Type) [Countable R] (ρ : State (joint x.H R)), HasMarginal ρ r.stock →
      ReadingBound (advance (initial r.history ρ) (extendInstrument R P))
        (advance (initial r.history ρ) (extendInstrument R r.proposed)) δ) :
    CompleteAt P ε := by
  intro R _ ρ hρ n D hD hPair B hB
  exact (read_sub_le_of_advanced (h R ρ hρ) D hD hPair B hB).trans_lt hδε

/-- For each positive tolerance, use the same native count rectangle for
every allowed idle, input and disjoint record test. -/
theorem wholeLimit_of_advanced {whole : Native.Family x r}
    (h : ∀ δ > (0 : ℝ), Native.EventuallyBoth fun i =>
      ∀ (R : Type) [Countable R] (ρ : State (joint x.H R)), HasMarginal ρ r.stock →
        ReadingBound (advance (initial r.history ρ) (extendInstrument R (whole i)))
          (advance (initial r.history ρ) (extendInstrument R r.proposed)) δ) :
    WholeLimit whole := by
  intro ε hε bg bs
  obtain ⟨Ng, Ns, hN⟩ := h (ε / 2) (half_pos hε) bg bs
  exact ⟨Ng, Ns, fun i hg hs => completeAt_of_advanced (half_lt_self hε) (hN i hg hs)⟩

end QG.Scalar.Integration
