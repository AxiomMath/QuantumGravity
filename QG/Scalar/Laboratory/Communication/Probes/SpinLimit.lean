import QG.Scalar.Laboratory.Communication.Probes.SpinKernel

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {d e : ℕ}

theorem spinKernel_tendsto (s : Spins d) (t : Spins e)
    {F : ℕ → Shell d × Shell e → ℂ} {L : Shell d × Shell e → ℂ}
    (hF : ∀ n, MemLp (F n) 2 volume) (hL : MemLp L 2 volume)
    (h : Tendsto (fun n => (hF n).toLp _) atTop (𝓝 (hL.toLp _))) :
    Tendsto (fun n => (spinKernel_mem s t (hF n)).toLp _)
      atTop (𝓝 ((spinKernel_mem s t hL).toLp _)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine (tendsto_iff_norm_sub_tendsto_zero.mp h).congr fun n => ?_
  let hDiff := (hF n).sub hL
  have hSub : spinKernel s t (F n - L) = spinKernel s t (F n) - spinKernel s t L := by
    unfold spinKernel
    exact Set.indicator_sub' _ _ _
  have hLp : (spinKernel_mem s t hDiff).toLp _ =
      (spinKernel_mem s t (hF n)).toLp _ - (spinKernel_mem s t hL).toLp _ := by
    rw [← MemLp.toLp_sub]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall (congrFun hSub))
  rw [← MemLp.toLp_sub (hF n) hL, ← hLp]
  exact (spinKernel_norm s t hDiff).symm

end QG.Scalar.Measurements.Laboratory
