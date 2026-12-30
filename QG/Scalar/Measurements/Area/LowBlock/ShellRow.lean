import QG.Scalar.Measurements.Area.LowBlock.ShellFit
import QG.Scalar.Measurements.Area.LowBlock.Balance
import QG.Scalar.Measurements.Area.Exterior.ShellPlacement
import QG.Scalar.Measurements.Area.Exterior.ShellPolar
import QG.Scalar.Measurements.Area.Exterior.ShellContraction

/-! Exact moments and angular separation for the physical pairs on one band. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Boson.Removal
open QG.Scalar.Measurements.Area.Exterior QG.Scalar.Measurements.Area.Synthesis
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Area.LowBlock

open private mixedNormalization from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickExteriorSlice

variable {c : Constants}

/-- The shell fit on an actual physical band, with every other angular row
vanishing to every order. -/
theorem exists_shellRow (shear : Shear c) :
    ∃ A : ℝ, ∀ a ≥ A, ∀ {L R t : ℝ}, a^400 ≤ R →
      ∀ b : BandScale shear.cut L R t, ∀ j : ModeIndex, (j.degree : ℝ) ≤ a →
      ∀ y : realFrameSpace, ‖y‖ ≤ 1 →
      let m := ⌈a^8⌉₊
      ∃ w : PairTerm (jointDegree m) → ℝ,
        (∀ e, |w e| ≤ Real.exp (((m : ℝ)+2+1/64)*R)) ∧
        ∀ (l : ModeIndex) (s : ℕ), (l ≠ j ∨ s ≤ m) →
          (∑ e, w e * scaledShear shear b.Lpos (shellLeg b.pos none e.2.1)
            (shellLeg b.pos (some e.1) e.2.2) (whiteMomentGenerator (lowRadius R) l s)) =
          if l = j then ⟪radialMoment a s, whiteRadialEquiv y j⟫_ℝ else 0 := by
  obtain ⟨A, hA⟩ := exists_shellFit c
  refine ⟨A, fun a ha L R t hR b j hj y hy => ?_⟩
  obtain ⟨Q, _, hFit, d, hBound, hExpand⟩ := hA a ha hR b j hj y hy
  refine ⟨fun e => d e.1 e.2.1 e.2.2, fun e => hBound e.1 e.2.1 e.2.2, ?_⟩
  intro l s hs
  have hReduction := congrArg Complex.re
    (shellProfile_sum_eq_integral_reduction j l s Q d hExpand)
  simp only [Complex.re_sum, Complex.re_ofReal_mul] at hReduction
  let F := -2*mixedNormalization c*t^(s+2)
  calc
    _ = F * (∑ e : PairTerm (jointDegree ⌈a^8⌉₊),
        d e.1 e.2.1 e.2.2 * (∫ p, shellProfile l s e.1 e.2.1 e.2.2 p).re) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [scaledShear_shellLeg_moment shear b b.double]
      exact mul_left_comm _ _ _
    _ = F * (∫ k, reduction j l s Q k).re := by
      simpa only [Fintype.sum_prod_type] using congrArg (fun v : ℝ => F * v) hReduction
    _ = _ := by
      rw [integral_reduction_real]
      by_cases hl : l = j
      · subst l
        simpa [F] using hFit s (hs.resolve_left (fun h => h rfl))
      · simp [hl]

end QG.Scalar.Measurements.Area.LowBlock
