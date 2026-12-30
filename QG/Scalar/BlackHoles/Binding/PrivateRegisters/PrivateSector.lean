import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftedRow

/-! On one fixed ordered sector the entire remaining dependence on
the added digit is through its momentum, before the hard recoil. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct

namespace QG.Scalar.Binding.PrivateSector

open MovingBlockSymmetrization (orderedCoefficient)

abbrev Weight (t h : ℕ) := Shell t → Spins t → Shell h → Space3 → ℂ

variable {t h l : ℕ}

def weighted (c : Constants) (A : Weight t h) (u : Sector l) : Sector (t+(h+l)) :=
  orderedCoefficient fun k σ ρ => A k.1 σ k.2.1 (Body.momentum c k.2.2) * u k.2.2 ρ

def Allowed (c : Constants) (a : Cell) (A : Weight t a.hardCount) : Prop :=
  ∀ k σ y q, A k σ y q ≠ 0 →
    a.enlarged (Body.energy c y) (Body.momentum c y + q) t k c ∧
      ∀ i, frequency c (y i) / Body.energy c y ∈ Set.Ioo (1/10:ℝ) (15/100)

theorem size (t h l : ℕ) : t + (h+(l+3)) = t + (h+l) + 3 := by omega

end QG.Scalar.Binding.PrivateSector
