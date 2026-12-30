import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkEntry

/-! Fixed-spin operations with the free energy of the live legs
removed. At a join or split only the local energy difference remains. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Fields

variable {m : ℕ}

def softMarkPerm (σ : Equiv.Perm (Fin m)) (v : ℕ → Shell m → ℂ) : ℕ → Shell m → ℂ :=
  fun j k => v j (k ∘ σ)

def softMarkStart (U : ℕ → Sector 2) (i : Spins 2) (σ : Equiv.Perm (Fin 2)) :
    ℕ → Shell 2 → ℂ := fun j k => U j (k ∘ σ) i

def softMarkSplit (c : Constants) (D : RareGapCut) (X : SoftMarkArrow) (r : ℕ → ℝ)
    (v : ℕ → Shell (m+1) → ℂ) : ℕ → Shell (m+2) → ℂ :=
  fun j k => cis (r j * (‖k 0‖ + ‖k 1‖ - ‖k 0 + k 1‖)) *
    (X.value c D j 1 (k 0,k 1) * v j (fastTreeIncident k))

def softMarkJoin (c : Constants) (D : RareGapCut) (X : SoftMarkArrow) (r : ℕ → ℝ)
    (v : ℕ → Shell (m+2) → ℂ) : ℕ → Shell (m+1) → ℂ :=
  fun j k => ∫ p : Space3, cis (r j * (‖k 0‖ - (‖p‖ + ‖k 0 - p‖))) *
    (X.value c D j 1 (p,k 0 - p) * v j (fastTreeDaughters k p))

def softMarkContraction (cross : Bool) (c : Constants) (D : RareGapCut) (X Y : SoftMarkArrow)
    (r s : ℕ → ℝ) (U : ℕ → Sector 2) (i : Spins 2) (σ : Equiv.Perm (Fin 2)) :
    ℕ → Shell 2 → ℂ :=
  fun j q => ∫ p, cis (softMarkAngle cross (r j) (s j) q p) *
    (softMarkProduct cross X Y c D j 1 q p * U j (softMarkInput cross q p ∘ σ) i)

end QG.Scalar.Scattering
