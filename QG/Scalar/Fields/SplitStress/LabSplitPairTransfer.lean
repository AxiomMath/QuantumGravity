import QG.Scalar.Fields.SplitStress.LabSplitNormalPairCore
import QG.Boson.Removal.Pair.Lift

/-! Transfer of momentum-pair convergence to kernels on the fixed spin fibres. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Removal
open private costly_zero_pairLift pairLift_sub plane_norm from QG.Scalar.Fields.SplitStress.LabSplitNormalPairCore

set_option autoImplicit false

variable {d e : ℕ}

/-- Lifting a kernel to a fixed spin pair preserves its L² norm. -/
theorem labSplit_pairLift_norm (hde : d + e = 2) (i j : Component) {K : MomentumPair → ℂ}
    (hK : MemLp K 2 volume) : ‖(pairLift_memLp hde i j hK).toLp _‖ = ‖hK.toLp _‖ := by
  let hL := pairLift_memLp hde i j hK
  let f := hL.toLp _
  have hSq : ‖f‖ ^ 2 = ∫ p, ‖pairLift hde i j K p‖ ^ 2 ∂(dm d).prod (dm e) := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
    apply integral_congr_ae
    filter_upwards [hL.coeFn_toLp] with p hp
    rw [← norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hp
  change ‖f‖ = _
  rw [← plane_norm K hK, ← pairLift_normSq hde i j K, ← hSq, Real.sqrt_sq (norm_nonneg _)]

/-- Weighting the lifted kernels by order-zero removal costs preserves
the strong L² convergence and the stage bound of the weighted planes. -/
theorem labSplit_pairLift_transfer (hde : d + e = 2) (i j : Component)
    {K : ℕ → MomentumPair → ℂ} {F : MomentumPair → ℂ} {B : ℝ}
    (hn : ∀ n, MemLp (weightedPlane (K n)) 2 volume) (hf : MemLp (weightedPlane F) 2 volume)
    (ht : Tendsto (fun n => (hn n).toLp _) atTop (𝓝 (hf.toLp _)))
    (hB : ∀ n, ‖(hn n).toLp _‖ ≤ B) :
    ∃ (hh : ∀ n, MemLp (costly 0 (pairLift hde i j (K n))) 2 ((dm d).prod (dm e)))
      (hg : MemLp (costly 0 (pairLift hde i j F)) 2 ((dm d).prod (dm e))),
      Tendsto (fun n => (hh n).toLp _) atTop (𝓝 (hg.toLp _)) ∧ ∀ n, ‖(hh n).toLp _‖ ≤ B := by
  have hCost (Q : MomentumPair → ℂ) (hQ : MemLp (weightedPlane Q) 2 volume) :
      MemLp (costly 0 (pairLift hde i j Q)) 2 ((dm d).prod (dm e)) := by
    rw [costly_zero_pairLift]
    exact pairLift_memLp hde i j hQ
  have hRepr (Q : MomentumPair → ℂ) (hQ : MemLp (weightedPlane Q) 2 volume) :
      (hCost Q hQ).toLp _ = (pairLift_memLp hde i j hQ).toLp _ :=
    (hCost Q hQ).toLp_congr (pairLift_memLp hde i j hQ)
      (ae_of_all _ (congrFun (costly_zero_pairLift hde i j Q)))
  have hDist (n : ℕ) :
      dist ((hCost (K n) (hn n)).toLp _) ((hCost F hf).toLp _) =
        dist ((hn n).toLp _) (hf.toLp _) := by
    rw [hRepr (K n) (hn n), hRepr F hf]
    simp only [dist_eq_norm]
    let hP := pairLift_memLp hde i j (hn n)
    let hQ := pairLift_memLp hde i j hf
    let hD := pairLift_memLp hde i j ((hn n).sub hf)
    have hSub : hD.toLp _ = hP.toLp _ - hQ.toLp _ :=
      (hD.toLp_congr (hP.sub hQ) (ae_of_all _ (congrFun (pairLift_sub hde i j _ _)))).trans
        (MemLp.toLp_sub hP hQ)
    rw [← hSub, labSplit_pairLift_norm hde i j ((hn n).sub hf), MemLp.toLp_sub (hn n) hf]
  refine ⟨fun n => hCost (K n) (hn n), hCost F hf, ?_, ?_⟩
  · exact tendsto_iff_dist_tendsto_zero.mpr
      ((tendsto_iff_dist_tendsto_zero.mp ht).congr fun n => (hDist n).symm)
  · intro n
    rw [hRepr (K n) (hn n), labSplit_pairLift_norm hde i j (hn n)]
    exact hB n

end QG.Scalar.Fields
