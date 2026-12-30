import QG.Scalar.Fields.SplitStress.LabSplitPairCut
import QG.Scalar.Laboratory.Communication.Probes.CutPrice
import QG.Scalar.Laboratory.Communication.Probes.SplitFrame

/-! Once the spatial entries are controlled, symmetry leaves four pairs to estimate,
one time-time and three time-space. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Fields Canonical.AppliedStress
open private labSplitPairAt from QG.Scalar.Fields.SplitStress.LabSplitPairCut

set_option autoImplicit false

variable {c : Constants} {x : Realized c}
    (V : Label → x.H.E) (T : ℝ → Label → Label → fifth x →ₗ[ℂ] x.H.E)
    (hVc : Continuous V)
    (hTc : ∀ v, Continuous (fun p : ℝ × Label × Label => T p.1 p.2.1 p.2.2 v))

/-- Interchange of the two tensor indices takes place inside the
symmetric pair. Both terms use the same point, free offset and cutoff. -/
theorem pair_swap (R : Smoothing) (p : SplitFrame) (n : ℕ) (r : Space3) (i j : Index) :
    labSplitPairCut V T hVc hTc R p.positive p.posDef n r i j =
      labSplitPairCut V T hVc hTc R p.positive p.posDef n r j i := by
  have swap (s : ℝ) (z w : Label) : labSplitPair V T s z w = labSplitPair V T s w z := by
    have hv : (⟪V z,V w⟫_ℂ).re = (⟪V w,V z⟫_ℂ).re := by
      rw [← inner_conj_symm (V z), Complex.conj_re]
    rw [labSplitPair, labSplitPair, add_comm (T s z w), hv]
  apply LinearMap.ext
  intro v
  rw [labSplitPairCut, labSplitPairCut, labSplitAverage_apply, labSplitAverage_apply,
    labSplitIntegral, labSplitIntegral]
  apply integral_congr_ae (ae_of_all _ fun q => ?_)
  dsimp only [labSplitPairAt]
  rw [swap]

/-- A price for the time-time and three time-space entries, with no
frame-row coefficients or centre derivatives. -/
def TimePrice (R : Smoothing) : Prop :=
  ∃ (B : ℝ) (M K : ℝ → ℝ), 0 ≤ B ∧ (∀ ρ, 0 < ρ → 0 ≤ M ρ) ∧
    (∀ ρ, 0 < ρ → 0 ≤ K ρ) ∧ ∀ (p : SplitFrame) r j,
      CutPrice (x := x) p.ρ B (M p.ρ) (K p.ρ)
        (fun n => labSplitPairCut V T hVc hTc R p.positive p.posDef n r 0 j)

end QG.Scalar.Measurements.Laboratory
