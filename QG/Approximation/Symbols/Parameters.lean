import QG.ScalarModel.FitLaw

/-! Bounded parameters with the original coordinates independent of the containing box. -/

noncomputable section
namespace QG.Approximation
open ScalarModel

abbrev Parameter := {θ : ShapeData // boundedShape θ}

def parameter {b : ℕ} (θ : Shape b) : Parameter :=
  ⟨fun i => θ i, b, fun i => abs_le.mpr (θ i).property⟩

def siteParameters (a : Site) : Parameter × Parameter :=
  (⟨a.tensor, a.tensorBound⟩, ⟨a.scalar, a.scalarBound⟩)

def boxParameters {bg bs : ℕ} (p : Shape bg × Shape bs) : Parameter × Parameter :=
  (parameter p.1, parameter p.2)

theorem as_box (p : Parameter) : ∃ b : ℕ, ∃ θ : Shape b, parameter θ = p := by
  obtain ⟨b, hb⟩ := p.property
  exact ⟨b, fun i => ⟨p.val i, abs_le.mp (hb i)⟩, rfl⟩

end QG.Approximation
