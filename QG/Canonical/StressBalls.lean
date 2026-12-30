import QG.ScalarModel.ResolvedStress

/-! Volume III · The outer radius multiple is fixed first. The constant in the stress
estimate can depend on that choice. One dyadic installation covers the entire size bin. -/

noncomputable section
open MeasureTheory
namespace QG.Canonical.Lab
open ScalarModel ScalarModel.Lab

variable {c : Constants}

/-- The price includes the uncertainty even on the vacuum. Coordinates
for smoothing and integration are physical. S, L and d are in Planck units. -/
def Resolved (x : Realized c) (R : Smoothing) (I : Set ℝ) (S d outer C ε : ℝ)
    (g : Metric4) (t : ℝ) (σ : State x.H) : Prop :=
  ∃ T : Function3, (∀ r, 0 ≤ T r ∧ d^2*T r ≤ S ^ (-1+ε) ∧ ∀ i j,
    ∃ A, properAverage x R C I (d*c.length) g (t*c.length,r) i j A ∧
      appliesRms σ A 0 (T r / c.length^2)) ∧
    ∀ L ∈ Set.Ico S (2*S),
      weakCost (fun r => spatialBlock (g (t*c.length,r))) c.G (d*c.length)
        (outer*L*c.length) (C*c.G*S^(-0.4 : ℝ)*(S/d)^2)
        (fun r => T r / c.length^2 + S^(-0.4 : ℝ)/(d*c.length)^2)

variable {x : Realized c} {R : Smoothing} {I : Set ℝ} {S d outer C ε : ℝ}
    {g : Metric4} {t : ℝ} {σ : State x.H}

/-- Restriction of the tested balls preserves the same frame rows,
uncertainty, estimate constant and strict compactness bound. -/
theorem Resolved.restrict (h : Resolved x R I S d outer C ε g t σ)
    {a : ℝ} (ha : a ≤ outer) (hS : 0 ≤ S) :
    Resolved x R I S d a C ε g t σ := by
  obtain ⟨T, rows, costs⟩ := h
  refine ⟨T, rows, fun L hL r hr => costs L hL r ⟨hr.1, hr.2.trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (hS.trans hL.1))
    (Real.sqrt_nonneg _)

end QG.Canonical.Lab
