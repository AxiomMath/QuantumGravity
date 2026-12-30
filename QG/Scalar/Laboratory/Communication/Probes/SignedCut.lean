import QG.Scalar.Laboratory.Communication.Probes.SignedKernel
import QG.Scalar.Laboratory.Communication.Probes.SignWeight
import QG.Scalar.Laboratory.Communication.Probes.SpinLimit

/-! Apply the same signed permutation and spin inclusion to the
finite cuts and the limiting kernel, with all removal weights. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {m d e : ℕ} {a : Fin m → Bool}

namespace SignSplit

variable (P : SignSplit a d e) (s : Spins m)

theorem kernel_tendsto {F : ℕ → Shell m → ℂ} {L : Shell m → ℂ}
    (hF : ∀ n, MemLp (F n) 2 volume) (hL : MemLp L 2 volume)
    (h : Tendsto (fun n => (hF n).toLp _) atTop (𝓝 (hL.toLp _))) :
    Tendsto (fun n => (P.kernel_mem s (hF n)).toLp _) atTop
      (𝓝 ((P.kernel_mem s hL).toLp _)) := by
  refine spinKernel_tendsto (P.left s) (P.right s)
    (fun n => (hF n).comp_measurePreserving P.collect_preserving)
    (hL.comp_measurePreserving P.collect_preserving) ?_
  exact ((Lp.compMeasurePreservingₗᵢ ℂ _ P.collect_preserving (p := 2)).continuous.tendsto
    (hL.toLp L)).comp h

theorem kernel_weighted (F : Shell m → ℂ) :
    costly 0 (P.kernel s F) = P.kernel s (fun q => (shellWeight q : ℂ) * F q) :=
  P.weighted (P.left s) (P.right s) F

/-- The ordinary L² test in the input list gives the costly-zero
convergence and the same stage bound in mode measure. -/
theorem costly_tendsto {F : ℕ → Shell m → ℂ} {L : Shell m → ℂ} {A : ℝ}
    (hF : ∀ n, MemLp (fun q => (shellWeight q : ℂ) * F n q) 2 volume)
    (hL : MemLp (fun q => (shellWeight q : ℂ) * L q) 2 volume)
    (h : Tendsto (fun n => (hF n).toLp _) atTop (𝓝 (hL.toLp _)))
    (bound : ∀ n, ‖(hF n).toLp _‖ ≤ A) :
    ∃ (hn : ∀ n, MemLp (costly 0 (P.kernel s (F n))) 2 ((dm d).prod (dm e)))
      (hl : MemLp (costly 0 (P.kernel s L)) 2 ((dm d).prod (dm e))),
      Tendsto (fun n => (hn n).toLp _) atTop (𝓝 (hl.toLp _)) ∧ ∀ n, ‖(hn n).toLp _‖ ≤ A := by
  simp_rw [P.kernel_weighted]
  exact ⟨fun n => P.kernel_mem s (hF n), P.kernel_mem s hL, P.kernel_tendsto s hF hL h,
    fun n => (P.kernel_norm s (hF n)).trans_le (bound n)⟩

end SignSplit

end QG.Scalar.Measurements.Laboratory
