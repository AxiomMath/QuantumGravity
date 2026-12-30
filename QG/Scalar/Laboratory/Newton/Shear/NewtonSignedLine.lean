import QG.Scalar.Fields.Operators.MarkedMovingDisplacement
import QG.Scalar.Laboratory.Newton.Localizers.NewtonWeight

/-! Linear Stone columns for a finite list on the joint energy graph. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition QG.Spectral Fields
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false

/-- A joint graph input of order at least one supplies all the linear
columns with a common norm price. Every Stone spectrum for the same
displacement line has the same column. -/
theorem newton_signed_line {H : Hilbert} (c : Constants) (S : Sectors H) :
    ∃ C > (0 : ℝ), ∀ {p : ℝ}, 1 ≤ p →
      ∀ {v y : H.E}, Graph ((S.jointEnergy c.hbar 1).power p) v y →
        ∀ (I : Finset ℕ) (P : ℕ → Amp),
          (∀ i ∈ I, Amplitude (P i) ∧ Amplitude (weightAmp (labelWeight 1) (P i))) →
          ∃ l : ℕ → H.E, ∀ i ∈ I,
            (∃ Y : Spectrum H, Stone Y (fun r => S.displacement (r • P i)) ∧
              Graph Y.operator v (l i)) ∧
            ‖l i‖ ≤ C * normAmp (weightAmp (labelWeight 1) (P i)) * ‖y‖ ∧
            ∀ Y : Spectrum H, Stone Y (fun r => S.displacement (r • P i)) →
              Graph Y.operator v (l i) := by
  obtain ⟨C, hC, price⟩ := marked_ordinary_stone_graph_price S c.quantum
  refine ⟨C, hC, ?_⟩
  intro p hp v y hy I P hP
  have hJoint := powerMono (NewtonWeight.joint.nonnegative c S) hp hy
  obtain ⟨z, hz, hzNorm⟩ := NewtonWeight.joint.free (c := c) (S := S) (p := 1) zero_le_one hJoint
  have hColumn (i : ℕ) (hi : i ∈ I) : ∃ l : H.E,
      (∃ Y : Spectrum H, Stone Y (fun r => S.displacement (r • P i)) ∧
        Graph Y.operator v l) ∧
      ‖l‖ ≤ C * normAmp (weightAmp (labelWeight 1) (P i)) * ‖y‖ ∧
      ∀ Y : Spectrum H, Stone Y (fun r => S.displacement (r • P i)) →
        Graph Y.operator v l := by
    obtain ⟨hOrd, hWeighted⟩ := hP i hi
    obtain ⟨Y, hY⟩ := ordinaryStone_exists S hOrd
    obtain ⟨l, hl, hNorm⟩ := price hOrd hWeighted hY hz
    refine ⟨l, ⟨Y, hY, hl⟩, hNorm.trans (mul_le_mul_of_nonneg_left hzNorm ?_), ?_⟩
    · exact mul_nonneg hC.le (Real.sqrt_nonneg _)
    · intro Z hZ
      exact (hZ.2 v l).mp ((hY.2 v l).mpr hl)
  let l (i : ℕ) : H.E := if hi : i ∈ I then (hColumn i hi).choose else 0
  refine ⟨l, fun i hi => ?_⟩
  simpa only [l, dite_eq_left hi] using (hColumn i hi).choose_spec

end QG.Scalar.Laboratory
