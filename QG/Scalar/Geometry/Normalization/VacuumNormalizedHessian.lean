import QG.Scalar.Geometry.Normalization.ScalarVacuumPrerequisites
import Mathlib.Topology.Sequences

/-! The compact normalized Hessian obstruction. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry

/-- A uniformly bounded sequence of symmetric trace-one matrices
cannot have its vacuum projection defect converge to zero. -/
theorem vacuum_normalized_hessian_defect_nonvanishing (A : ℕ → Mat3)
    (hS : ∀ n, (A n).transpose = A n) (hTr : ∀ n, (A n).trace = 1)
    {M : ℝ} (hBound : ∀ᶠ n in atTop, ∀ i j, ‖A n i j‖ ≤ M)
    (hDefect : ∀ i j, Tendsto (fun n => 3 * (A n * A n) i j - 2 * A n i j)
      atTop (𝓝 0)) : False := by
  let C (n : ℕ) (i j : Axis) : ℝ := A n i j
  let K : Set (Axis → Axis → ℝ) := {D | ∀ i j, D i j ∈ Icc (-M) M}
  have hK : IsCompact K :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc
  have hAK : ∀ᶠ n in atTop, C n ∈ K := hBound.mono fun n hn i j => abs_le.mp (hn i j)
  obtain ⟨D, _, s, hs, hLim⟩ := hK.tendsto_subseq' hAK.frequently
  let B : Mat3 := Matrix.of D
  have hEntry (i j : Axis) : Tendsto (fun n => A (s n) i j) atTop (𝓝 (B i j)) :=
    (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hLim) i)) j
  have hSym : B.transpose = B := by
    ext i j
    exact tendsto_nhds_unique (hEntry j i)
      ((hEntry i j).congr fun n => (congrFun (congrFun (hS (s n)) i) j).symm)
  have hTrB : B.trace = 1 := by
    have htrace := tendsto_finsetSum Finset.univ fun i _ => hEntry i i
    exact tendsto_nhds_unique htrace (tendsto_const_nhds.congr fun n => (hTr (s n)).symm)
  have hB (i j : Axis) : 3 * (B * B) i j - 2 * B i j = 0 := by
    have hM := tendsto_finsetSum Finset.univ fun k _ => (hEntry i k).mul (hEntry k j)
    have hL := (hM.const_mul (3 : ℝ)).sub ((hEntry i j).const_mul (2 : ℝ))
    simp only [← Matrix.mul_apply] at hL
    exact tendsto_nhds_unique hL ((hDefect i j).comp hs.tendsto_atTop)
  have hMat : (3 : ℝ) • (B * B) = (2 * B.trace) • B := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, hTrB, mul_one]
    exact sub_eq_zero.mp (hB i j)
  rw [quadratic_vacuum_hessian_eq_zero B hSym hMat, Matrix.trace_zero] at hTrB
  exact zero_ne_one hTrB

end QG.Scalar.Geometry
