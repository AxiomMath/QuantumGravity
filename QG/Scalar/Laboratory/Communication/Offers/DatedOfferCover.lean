import QG.Scalar.Laboratory.Communication.Offers.DatedCover

/-! Dated pilot coverage of the native retained rows at reached offers. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition Canonical.Timing

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {P : Pilot ι} {J : Unitary x.H x.H} {n j : ℕ} {δ t s : ℝ}
  {ρ σ : State x.H}

private theorem datedPilot_opening_budget {d : ℕ} (hd : d ≤ 32) (n : ℕ) (δ : ℝ) :
    4 * (d : ℝ) * (clockProjectionBudget n 32 δ + clockProjectionBudget n 32 δ) ≤
      (δ / ((n : ℝ) + 1) ^ 8) ^ 2 := by
  have hd' : (d : ℝ) ≤ 32 := by exact_mod_cast hd
  calc
    _ ≤ 4 * (32 : ℝ) * (clockProjectionBudget n 32 δ + clockProjectionBudget n 32 δ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd' (by norm_num))
        (add_nonneg (clockProjectionBudget_nonneg n 32 δ) (clockProjectionBudget_nonneg n 32 δ))
    _ ≤ _ := clockProjectionBudget_opening (d := 32) le_rfl le_rfl

/-- The actual main opening gives pilot coverage on the reached state
for every mixed input, using the two retained flag comparisons. -/
theorem covers_of_datedPilot_opening (D : Ordinary A) (W : Dials A P)
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J) (a : Shear c) (B : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary B b) (y : Means ι) (u : ℝ) (hn : 2 ≤ n) (target : Values)
    (hCenter : ∀ i : Fin 10, y (P i) u = gain n * target i)
    (o : Opening A) {input : State (Register ScalarModel.Lab.Letter)}
    (hStock : Reduced (waitMap x ((t + physicalS j) * c.length)) ρ o.supply.stock)
    (hOut : Reduced (o.localOutput (s - t)) input σ)
    (v : ScalarModel.Lab.Letter → Flag → ℕ → x.H.E)
    (hMass : ∀ l (accept : Bool), let f := if accept then none else some l
      (∑' k, ENNReal.ofReal (‖v l f k‖ ^ 2)) ≤ 1)
    (hv : ∀ l (accept : Bool), let f := if accept then none else some l
      ∀ k i, v l f k ∈ zeroOccupation D.toColumns (P i))
    (hError : ∀ l (accept : Bool), let f := if accept then none else some l
      centreColumnError (fun k => x.wait (c.length * (s - t)) (branch o l f (bareColumn ρ j t k)))
        (fun k => J (x.F.D (datedPilotLabel A y u) (v l f k))) ≤
          ENNReal.ofReal (clockProjectionBudget n 32 δ))
    (hTail : 90 / (n : ℝ) ^ 28 ≤ clockProjectionBudget n 32 δ) :
    covers W σ n target δ := by
  apply (covers_iff_failure_probability W σ n target δ).mpr
  have hCard : Fintype.card ScalarModel.Lab.Letter ≤ 32 := by
    norm_num [ScalarModel.Lab.Letter, Fintype.card_prod, Fintype.card_fin]
  have hb := clockProjectionBudget_nonneg n 32 δ
  refine (opening_projection_probability_le o W.joint (QG.Scalar.Laboratory.measurableSet_passes n target 1).compl
    hStock hOut (fun l f k => J (x.F.D (datedPilotLabel A y u) (v l f k)))
    hb hb ?_ hError).trans (datedPilot_opening_budget hCard n δ)
  intro l accept
  exact (datedPilot_projected_columns_le D W hJ a B b hx y u hn target hCenter _
    (hMass l accept) (hv l accept)).trans (ENNReal.ofReal_le_ofReal hTail)

/-- The actual supplementary opening gives pilot coverage for both
retained flags of every input, including the ready record input. -/
theorem covers_of_datedPilot_trialOpening {β : Type} [Fintype β]
    {press : β → (ι → ℕ) → ι → ℕ} (D : Ordinary A) (W : Dials A P)
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J) (a : Shear c) (B : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary B b) (y : Means ι) (u : ℝ) (hn : 2 ≤ n) (target : Values)
    (hCenter : ∀ i : Fin 10, y (P i) u = gain n * target i) (hCard : Fintype.card β ≤ 32)
    (o : Fresh A press) {input : State (Register β)}
    (hStock : Reduced (waitMap x ((t + physicalS j) * c.length)) ρ o.supply.stock)
    (hOut : Reduced (o.output (s - t)) input σ)
    (v : β → Option β → ℕ → x.H.E)
    (hMass : ∀ l (accept : Bool), let f := if accept then none else some l
      (∑' k, ENNReal.ofReal (‖v l f k‖ ^ 2)) ≤ 1)
    (hv : ∀ l (accept : Bool), let f := if accept then none else some l
      ∀ k i, v l f k ∈ zeroOccupation D.toColumns (P i))
    (hError : ∀ l (accept : Bool), let f := if accept then none else some l
      centreColumnError
        (fun k => x.wait (c.length * (s - t)) (freshBranch o l f (bareColumn ρ j t k)))
        (fun k => J (x.F.D (datedPilotLabel A y u) (v l f k))) ≤
          ENNReal.ofReal (clockProjectionBudget n 32 δ))
    (hTail : 90 / (n : ℝ) ^ 28 ≤ clockProjectionBudget n 32 δ) :
    covers W σ n target δ := by
  apply (covers_iff_failure_probability W σ n target δ).mpr
  have hb := clockProjectionBudget_nonneg n 32 δ
  refine (trialOpening_projection_probability_le o W.joint (QG.Scalar.Laboratory.measurableSet_passes n target 1).compl
    hStock hOut (fun l f k => J (x.F.D (datedPilotLabel A y u) (v l f k)))
    hb hb ?_ hError).trans (datedPilot_opening_budget hCard n δ)
  intro l accept
  exact (datedPilot_projected_columns_le D W hJ a B b hx y u hn target hCenter _
    (hMass l accept) (hv l accept)).trans (ENNReal.ofReal_le_ofReal hTail)

end QG.Scalar.Measurements.Laboratory
