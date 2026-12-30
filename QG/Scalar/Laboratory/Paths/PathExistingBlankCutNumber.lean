import QG.Scalar.Laboratory.Paths.PathStoredCutNumber
import QG.Scalar.Laboratory.Paths.PathStoredSplitEquality

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Paths Boson Oscillator Approximation Recognition Witness

variable {c : Constants} {x : Realized c} {l : Layout} {r L : ℝ}

set_option maxHeartbeats 1200000 in
/-- The already stored physical blank has an (O(L^2)) capped number
charge. One coefficient works for all positive caps, both fractions,
all input paths and all scales (L>8) on the fixed original join. -/
theorem pathReset_fractionalCutNumber {f : Factors x} (hf : Assigned x f)
    (w : Field x) (R : Reset l r c) (S : Sectors x.H) (A : Shear c) (e : WhiteBasis)
    (hc : x.θ.boundary = A.boundary S e) (hS : x.F = S.fock c.hbar)
    {Y : Hilbert} (J : Split x.H pathMemory Y) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (L : ℝ), 8 < L → ∀ {K : Hilbert} (F : Split pathMemory K x.H)
      (hF : ∀ a b, F.left.pull (unitaryOp (pathMemoryWeyl a b)) = unitaryOp (displacement w R L a b)),
      let s := pathStored_of_field_split w R F J hF
      ∀ (t : Bool → ℝ) (i : Path) (d : ℝ), 0 < d →
        let T := pullOp x.J.symm (x.F.number.bounded (cost d))
        (∑ a : Path, let M := Canonical.Paths.encoding s t i a
          (s.blank.read (M.adjoint * s.J.left.pull T * M)).re) ≤ B * L ^ 2 := by
  obtain ⟨K,D,B,hB,_,_,hFamily⟩ := pathReset_fractionalCutNumberFamily hf w R S A e hc hS J
  refine ⟨B,hB,fun L hL K' F hF => ?_⟩
  obtain ⟨F',hF',hCaps⟩ := hFamily L hL
  rw [pathStored_eq_of_resetWeyls w R F F' J hF hF']
  exact hCaps

end QG.Scalar.Laboratory
