import QG.Scalar.Fields.Newton.Activation.NewtonRawReduction
import QG.Scalar.Fields.Newton.Activation.NewtonSignedGradient

/-! A rate for the selected trial, before choosing either the
polynomial witnesses or the windows that pay for their use. -/

noncomputable section

open Filter
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering
open private validStage from QG.Scalar.Fields.Newton.Spin.NewtonWickCost

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- The six raw prices depend only on the common physical parameters. -/
def newtonRawPrice (c : Constants) (a : ℝ) (b : ℕ → ℕ) (ℓ : ℕ → ℝ) (j : ℕ) : ℝ :=
  if h : 0 < a ∧ validStage (fun k => (b k : ℝ)) ℓ j then
    (newton_raw_stage c h.1 b ℓ j h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).choose
  else 1

/-- The actual Taylor, unit Gram and reserve Gram readings at
both edges on every active near dyad of the Newton interval. -/
theorem newton_raw_rows (c : Constants) (a : ℝ) (b : ℕ → ℕ) (ℓ : ℕ → ℝ) :
    NewtonRawRows c a b ℓ (newtonRawPrice c a b ℓ) := by
  intro j _ _ L r hL hr hLo hHi f hf hw h322 he _ e _ hNear hUpper hj ha hb hbj hℓ hr'
  have valid : 0 < a ∧ validStage (fun k => (b k : ℝ)) ℓ j := ⟨ha,hj,hb,hbj,hℓ⟩
  rw [newtonRawPrice, dite_eq_left valid]
  exact (newton_raw_stage c ha b ℓ j hj hb hbj hℓ).choose_spec.2 hL hr hLo hHi hf hw
    (Geometry.Dirichlet.amplitude_norm_of_X he).1 h322 hNear hUpper.le hj ha hb hbj hℓ hr'

/-- The signed rate is `newtonRowRate` evaluated at `newtonRawPrice`. -/
def newtonSignedRate (c : Constants) (C₀ : ℝ) (ℓ : ℕ → ℝ) (a : ℝ) (b : ℕ → ℕ) : ℕ → ℝ :=
  newtonRowRate c a C₀ b ℓ (newtonRawPrice c a b ℓ)

end QG.Scalar.Fields
