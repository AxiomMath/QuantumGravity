import QG.Canonical.BlackHoles.EmissionRest

/-! Cutoffs for Theorem 16. Reapply the travelling cut before packing and the small-body
cut to the full packed output. -/

noncomputable section
open MeasureTheory
open scoped Classical

namespace QG.Canonical.PostCut
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw

def Travel (c : Constants) (s : ScalarModel.BH.IdleLaw.Setting) (C : ℝ) (m : ℕ)
    {n : ℕ} (k : Shell n) : Prop :=
  (0 < m → ∀ i, frequency c (k i) ∉ BodyPlacement.occupiedBands s (mass s m) C) ∧
    (threshold s < mass s m →
      (n : ℝ) ≤ r s.1^4 ∧ Body.energy c k ≤ 6*r s.1 ∧
      ∀ i, frequency c (k i) ≤ C*r s.1^(-9/10:ℝ))

variable {c : Constants}

def Before (x : Realized c) (s : ScalarModel.BH.IdleLaw.Setting) (C : ℝ) (m : ℕ)
    (v w : x.H.E) : Prop :=
  ∀ n, ∀ᵐ k ∂volume, x.F.wave n w k = if Travel c s C m k then x.F.wave n v k else 0

def After (x : Realized c) (s : ScalarModel.BH.IdleLaw.Setting) (m : ℕ) (w y : x.H.E) : Prop :=
  if threshold s < mass s m then y = w
  else ∀ n, ∀ᵐ k ∂volume, x.F.wave n y k = if EmissionRest.Low c s k then x.F.wave n w k else 0

end QG.Canonical.PostCut
