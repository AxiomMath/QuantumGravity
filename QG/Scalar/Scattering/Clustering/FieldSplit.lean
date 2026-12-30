import QG.Scalar.Scattering.LateTime.Waves.FieldGap

/-! Finite sums of split outputs, in the spectral representation
after the free flight has been undone at the indicated date. -/

noncomputable section
open Filter MeasureTheory
namespace QG.Scalar.Scattering
open ScalarModel

variable {n : ℕ} {c : Constants}

structure SplitCoefficients (f : SignedPhasePartition n → Sector n) : Prop where
  finite : ∀ p i, MemLp (fun k => f p k i) 2 volume
  split : ∀ p, ¬ IsSplitPartition p → f p = 0

def splitSector (c : Constants) (t : ℝ) (f : SignedPhasePartition n → Sector n) : Sector n :=
  fun k i => ∑ p, cis (t * splitGap c p k) * f p k i

def SplitOutput (x : Realized c) (u : ℝ → x.H.E) : Prop :=
  ∃ N : ℕ, (∀ n, N < n → ∀ t, x.F.wave n (u t) =ᵐ[volume] 0) ∧
    ∀ n, ∃ f : SignedPhasePartition n → Sector n, SplitCoefficients f ∧
      ∀ t, x.F.wave n (u t) =ᵐ[volume] splitSector c t f

end QG.Scalar.Scattering
