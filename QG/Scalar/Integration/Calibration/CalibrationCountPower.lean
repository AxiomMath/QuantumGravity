import QG.Scalar.Integration.Calibration.CalibrationCountGraph
import QG.Scalar.Fields.Occupation.LocalizerSum

/-! Free-energy power graphs under the literal ordinary count projection. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Integration

open ScalarModel Boson Recognition QG.Spectral
open private columnNormSq columnSquareSummable from QG.Scalar.Integration.Calibration.CalibrationCountGraph

set_option autoImplicit false

/-- Count and free-energy events multiply on the same physical shell,
so the literal projections commute for all measurable events. -/
theorem fockNumber_event_commutes_energy {H : Hilbert} {ħ : ℝ} (F : Fock H ħ)
    {D E : Set ℝ} (hD : MeasurableSet D) (hE : MeasurableSet E) :
    Commute (F.number.P D) (F.energy.P E) := by
  apply ContinuousLinearMap.ext
  intro v
  change F.number.P D (F.energy.P E v) = F.energy.P E (F.number.P D v)
  rw [F.totalEnergy E hE]
  let S : Sectors H := ⟨F.wave, F.valid, F.inner, F.full⟩
  apply S.ext
  intro j
  let U : Set Four := Prod.fst ⁻¹' E
  have hU : MeasurableSet U := measurable_fst hE
  change F.wave j (F.number.P D (F.charge.P U v)) =ᵐ[volume]
    F.wave j (F.charge.P U (F.number.P D v))
  filter_upwards [F.count D hD j (F.charge.P U v), F.particles U hU j v,
    F.particles U hU j (F.number.P D v), F.count D hD j v] with k h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  by_cases hn : (j : ℝ) ∈ D <;> by_cases he : freeTotal ħ k ∈ U <;> simp [hn, he]

/-- Ordinary occupation projection reduces the maximal free-energy graph,
including its unbounded shifted powers. -/
theorem fockNumber_project_energyPowerGraph {H : Hilbert} {ħ : ℝ} (F : Fock H ħ)
    {D : Set ℝ} (hD : MeasurableSet D) {q : ℝ} {v y : H.E}
    (h : Graph (F.energy.power q) v y) :
    Graph (F.energy.power q) (F.number.P D v) (F.number.P D y) := by
  change Graph (F.energy.mult (powerSymbol q)) v y at h
  change Graph (F.energy.mult (powerSymbol q)) (F.number.P D v) (F.number.P D y)
  rw [graphCuts F.energy (powerMeas q)] at h ⊢
  apply (((F.number.P D).continuous.tendsto y).comp h).congr
  intro j
  exact DFunLike.congr_fun (QG.Scalar.Fields.bounded_commutes_of_events F.energy (F.number.P D)
    (fun _ hE => fockNumber_event_commutes_energy F hD hE) (cutBB (powerMeas q) j)).eq v

/-- An ordinary count projection preserves the square-summed input bound
at the same order and with the same constant. -/
theorem calibrationCountColumns_powerGraph {H : Hilbert} {ħ : ℝ} (F : Fock H ħ)
    {D : Set ℝ} (hD : MeasurableSet D) {q : ℝ} (v : ℕ → H.E)
    (y : lp (fun _ : ℕ => H.E) 2) (h : ∀ j, Graph (F.energy.power q) (v j) (y j)) :
    (∀ j, Graph (F.energy.power q) (F.number.P D (v j)) (calibrationCountColumns F hD y j)) ∧
      ‖calibrationCountColumns F hD y‖ ≤ ‖y‖ := by
  refine ⟨fun j => fockNumber_project_energyPowerGraph F hD (h j), ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [columnNormSq, columnNormSq]
  have hcontraction (j : ℕ) :
      ‖calibrationCountColumns F hD y j‖ ≤ ‖y j‖ := (fromSpectral F.number).contract hD _
  exact Summable.tsum_le_tsum
    (fun j => pow_le_pow_left₀ (norm_nonneg _) (hcontraction j) 2)
    (columnSquareSummable _) (columnSquareSummable _)

end QG.Scalar.Integration
