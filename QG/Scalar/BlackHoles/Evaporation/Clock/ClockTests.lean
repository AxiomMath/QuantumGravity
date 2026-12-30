import QG.Canonical.BlackHoles.ClockSpace

/-! The terminal clock coordinate and tests available before mixer selection. -/

noncomputable section

open MeasureTheory
open QG.ScalarModel
open QG.Canonical.BH.IdleLaw
open scoped Classical ENNReal

namespace QG.Scalar.Evaporation

/-- The nonzero terminal carrier with the multiplication resolution of the full
translated four-coordinate. The measure on the frame is the given `μ`. -/
structure TerminalCarrier (μ : Measure Mat3) [IsProbabilityMeasure μ] where
  clock : Spectral (Terminal.carrier μ) Four
  restore : ∀ U, MeasurableSet U → ∀ v,
    ∀ᵐ p ∂terminalMeasure μ,
      Terminal.view μ (clock.P U v) p = if p.1 ∈ U then Terminal.view μ v p else 0
  occupied : ∃ v : (Terminal.carrier μ).E, 0 < ‖Terminal.view μ v‖

/-- The carrier exists for any frame probability, before any orbit is chosen. -/
def clockBasis (μ : Measure Mat3) (hμ : IsProbabilityMeasure μ) : @TerminalCarrier μ hμ :=
  letI := hμ
  let h := Terminal.resolution μ
  ⟨Classical.choose h, Classical.choose_spec h, Terminal.occupied μ⟩

/-- Every check uses the complete columns on the indicated outputs. The joint
checks retain coherences and failure outputs. The last check refers to the clock
and residual label data returned to the last old cell before any prefix. -/
inductive ClockTest
  | oldOutput
  | newOutput
  | jointOutput
  | oldInverse
  | newInverse
  | jointInverse
  | lastOldInverse
  deriving DecidableEq

instance : Fintype ClockTest :=
  ⟨{.oldOutput, .newOutput, .jointOutput, .oldInverse, .newInverse, .jointInverse,
    .lastOldInverse}, by intro j; cases j <;> simp⟩

theorem clockTest_card : Fintype.card ClockTest = 7 := by decide

/-- Preselection comparisons for one fixed setting, sign, input and mesh point.
Each comparison uses the same frame probability for the four-coordinate, frame
and sign representation. Failure components may be kept in the fibre. -/
structure ClockTests (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Mat3)
    (fibre : ClockTest → Hilbert) where
  actual : ∀ j, Ω → Lp (fibre j).E 2 (terminalMeasure μ)
  ideal : ∀ j, Ω → Lp (fibre j).E 2 (terminalMeasure μ)
  actual_measurable : ∀ j, StronglyMeasurable (actual j)
  ideal_measurable : ∀ j, StronglyMeasurable (ideal j)

namespace ClockTests

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Mat3} {fibre : ClockTest → Hilbert}
    (D : ClockTests Ω μ fibre)

/-- Squared joint norm on the terminal comparison, before any normalization by
an occupation weight. -/
def loss (j : ClockTest) (ω : Ω) : ℝ := ‖D.actual j ω - D.ideal j ω‖ ^ 2

theorem measurable_loss (j : ClockTest) : Measurable (D.loss j) :=
  (((D.actual_measurable j).sub (D.ideal_measurable j)).norm.measurable).pow_const 2

/-- The allowance is expressed in column norm. -/
def bad (j : ClockTest) (δ : ℝ) : Set Ω := {ω | δ ^ 2 < D.loss j ω}

theorem measurable_bad (j : ClockTest) (δ : ℝ) : MeasurableSet (D.bad j δ) :=
  measurableSet_lt measurable_const (D.measurable_loss j)

theorem not_mem_bad_iff (j : ClockTest) {δ : ℝ} (hδ : 0 ≤ δ) (ω : Ω) :
    ω ∉ D.bad j δ ↔ ‖D.actual j ω - D.ideal j ω‖ ≤ δ := by
  change ¬δ ^ 2 < ‖D.actual j ω - D.ideal j ω‖ ^ 2 ↔ _
  rw [not_lt, pow_le_pow_iff_left₀ (norm_nonneg _) hδ (by decide : (2 : ℕ) ≠ 0)]

/-- A first-moment estimate on the squared discrepancy gives the stated budget
for the norm test under the law `ν` of the candidate mixers. -/
theorem mul_measure_bad_le (ν : Measure Ω) (j : ClockTest) (δ : ℝ) :
    ENNReal.ofReal (δ ^ 2) * ν (D.bad j δ) ≤
      ∫⁻ ω, ENNReal.ofReal (D.loss j ω) ∂ν := by
  refine le_trans ?_ (mul_meas_ge_le_lintegral (μ := ν)
    (D.measurable_loss j).ennreal_ofReal (ENNReal.ofReal (δ ^ 2)))
  apply mul_le_mul_of_nonneg_left (measure_mono ?_) bot_le
  intro ω hω
  exact ENNReal.ofReal_le_ofReal (le_of_lt hω)

/-- The loss changes by at most `2 * K` times the sum of the changes in the two
columns, where `K` bounds each residual. Apply this with the telescoped changes
in the forward or inverse columns on the product mixer metric. -/
theorem loss_variation (j : ClockTest) (ω ω' : Ω) {K A B : ℝ}
    (hω : ‖D.actual j ω - D.ideal j ω‖ ≤ K)
    (hω' : ‖D.actual j ω' - D.ideal j ω'‖ ≤ K)
    (hA : ‖D.actual j ω - D.actual j ω'‖ ≤ A)
    (hB : ‖D.ideal j ω - D.ideal j ω'‖ ≤ B) :
    |D.loss j ω - D.loss j ω'| ≤ 2 * K * (A + B) := by
  let u := D.actual j ω - D.ideal j ω
  let v := D.actual j ω' - D.ideal j ω'
  have hsum : ‖u‖ + ‖v‖ ≤ 2 * K := by linarith
  have hdiff : |‖u‖ - ‖v‖| ≤ A + B := calc
    _ ≤ ‖u - v‖ := abs_norm_sub_norm_le _ _
    _ = ‖(D.actual j ω - D.actual j ω') - (D.ideal j ω - D.ideal j ω')‖ := by
      dsimp [u, v]
      congr 1
      abel
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hA hB)
  change |‖u‖ ^ 2 - ‖v‖ ^ 2| ≤ _
  rw [show ‖u‖ ^ 2 - ‖v‖ ^ 2 = (‖u‖ + ‖v‖) * (‖u‖ - ‖v‖) by ring, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul hsum hdiff (abs_nonneg _) (by linarith [norm_nonneg u])

end ClockTests

end QG.Scalar.Evaporation
