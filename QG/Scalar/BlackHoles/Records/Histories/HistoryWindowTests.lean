import QG.Scalar.BlackHoles.Records.Histories.EarlyHistoryTest
import QG.Scalar.BlackHoles.Records.Histories.HistorySurprisal
import QG.Scalar.BlackHoles.Records.Histories.LateHistoryTest

/-! The early and late finite variance bounds on the actual retained window. -/

noncomputable section
open scoped Classical ComplexOrder Matrix MatrixOrder Matrix.Norms.Frobenius

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

private theorem retainedWindow_suffix {m floor : ℕ} (τ : Path t) (a b : ℝ) :
    ∀ π ∈ retainedHistoryPaths t m floor τ a b, ∀ j : t.Port, m ≤ j.val → π j = τ j :=
  fun _ hπ => (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).2

private theorem retainedWindow_floor {m floor : ℕ} (τ : Path t) (a b : ℝ) :
    ∀ π ∈ retainedHistoryPaths t m floor τ a b, floor ≤ prior t π m :=
  fun _ hπ => (Finset.mem_filter.mp hπ).2.1

/-- The pre-peak mean-square trace error on the actual retained radiation
support. The early purity subtraction cancels the identical-path term. -/
theorem retainedHistoryColumn_trace_variance
    (hR : 0 < R) {m floor : ℕ} (hm : m ≤ t.slots * t.rounds) (hfloor : 0 < floor)
    (τ : Path t) (a b : ℝ) {A : Type*} [Fintype A]
    (V : Matrix (Fin (D d R s₀)) A ℂ) :
    let S := retainedHistoryPaths t m floor τ a b
    let T (z : Draw t) := (selectedHistoryColumn t z S m V)ᴴ * selectedHistoryColumn t z S m V
    realAverage (fun z => matrixTraceNorm (T z - uniformMatrixAverage T) ^ 2) ≤
      (Real.exp b * Fintype.card A) *
        ((s₀ + 1 : ℝ) ^ 2 * (4 * matrixTraceNorm (V * Vᴴ) ^ 2 / (D d R floor : ℝ)) * m) := by
  let S := retainedHistoryPaths t m floor τ a b
  have hcard := (retainedHistoryPaths_bounds t hR m floor hm τ a b).1
  refine (selectedHistoryColumn_trace_variance t hR S hm τ (retainedWindow_suffix t τ a b)
    hfloor (retainedWindow_floor t τ a b) V).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _)) (by positivity)

/-- The late centered entry on the actual retained selection and every possible
end at or above the floor. Each retained path weight is at most `exp (-a)`. -/
theorem retainedHistoryInputEntry_late_secondMoment
    (hR : 0 < R) {m floor : ℕ} (hm : m ≤ t.slots * t.rounds) (hfloor : 0 < floor)
    (τ : Path t) (a b : ℝ) {A i : Type*} [Fintype A] [DecidableEq i]
    (V : i → Matrix (Fin (D d R s₀)) A ℂ) (ρ : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ)
    (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1)
    (hV : ∀ p q, ((V q)ᴴ * V p).trace = if p = q then 1 else 0) (p q : i) :
    let S := retainedHistoryPaths t m floor τ a b
    let E := Finset.Icc floor s₀
    let X := historyInputEntry V ρ p q
    realAverage (fun z => (∑ e ∈ E,
      matrixTraceNorm (selectedHistoryMatrix t z S m e (fun _ => X))) ^ 2) ≤
      (E.card : ℝ) * ∑ e ∈ E,
        let dim := (D d R e : ℝ)
        dim * (Real.exp (-a) * (1 + 2 * (s₀ + 1) / dim) ^ m) * ‖X‖ ^ 2 +
          (32 * (s₀ + 2) * (s₀ + 1) ^ 3 * (m : ℝ) ^ 3 / dim) * (1 + 2 / dim) ^ m := by
  let S := retainedHistoryPaths t m floor τ a b
  let E := Finset.Icc floor s₀
  have hE (e : ℕ) (he : e ∈ E) : 0 < e ∧ e ≤ s₀ := by
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp he
    exact ⟨hfloor.trans_le hl, hu⟩
  have hweight := (retainedHistoryPaths_bounds t hR m floor hm τ a b).2
  exact historyInputEntry_late_secondMoment t hR hm E hE S τ (retainedWindow_suffix t τ a b)
    V ρ hρ htrace hV p q (fun _ => Real.exp (-a)) (fun _ _ => (Real.exp_pos _).le)
    (fun π hπ _ _ _ => hweight π hπ)

end QG.Scalar.Records
