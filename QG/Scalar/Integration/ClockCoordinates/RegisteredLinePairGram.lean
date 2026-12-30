import QG.Scalar.Integration.Placement.RegisteredClockBlocks
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFibreEmbedding
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Construct the released coefficient and its square budget from the pair Gram identity. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel Boson
open QG.Recognition (onTotal)
open QG.Witness (pairTotal)
open private isometryOfGram_exists from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFibreEmbedding

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 750000

/-- The Gram identity of the read and the prescribed store on joined pairs
determines a coefficient on the full block with its exact square budget. -/
theorem linePair_extension (Z : RegisteredClockBlocks) (j : ℕ)
    {α : Type} [MeasurableSpace α] {ν : Measure α} {K : Hilbert}
    (store : Between (Z.H j) K)
    (read : completedHilbert.E → Z.line.H.E → Lp completedHilbert.E 2 ν)
    (h : ∀ u a v b,
      ⟪read u a, read v b⟫_ℂ +
          ⟪store ((Z.join j).pair u a), store ((Z.join j).pair v b)⟫_ℂ =
        ⟪(Z.join j).pair u a, (Z.join j).pair v b⟫_ℂ) :
    ∃ C : (Z.H j).E →L[ℂ] Lp completedHilbert.E 2 ν,
      (∀ u a, C ((Z.join j).pair u a) = read u a) ∧
        (∀ v, ‖C v‖ ^ 2 + ‖store v‖ ^ 2 = ‖v‖ ^ 2) := by
  let pairRead (p : completedHilbert.E × Z.line.H.E) :
      WithLp 2 (Lp completedHilbert.E 2 ν × K.E) :=
    WithLp.toLp 2 (read p.1 p.2, store ((Z.join j).pair p.1 p.2))
  obtain ⟨U, hU⟩ := isometryOfGram_exists pairRead (pairTotal (Z.join j))
    (Matrix.ext fun p q => by
      simpa only [Matrix.gram_apply, pairRead, WithLp.prod_inner_apply,
        WithLp.toLp_fst, WithLp.toLp_snd] using (h p.1 p.2 q.1 q.2).symm)
  have hStore : (WithLp.sndL 2 ℂ (Lp completedHilbert.E 2 ν) K.E).comp
      U.toContinuousLinearMap = store := by
    apply onTotal (pairTotal (Z.join j))
    intro p
    exact congrArg (fun w => w.snd) (hU p)
  refine ⟨(WithLp.fstL 2 ℂ (Lp completedHilbert.E 2 ν) K.E).comp U.toContinuousLinearMap, ?_, ?_⟩
  · intro u a
    exact congrArg (fun w => w.fst) (hU (u, a))
  · intro v
    have hv : (U v).snd = store v := DFunLike.congr_fun hStore v
    change ‖(U v).fst‖ ^ 2 + ‖store v‖ ^ 2 = ‖v‖ ^ 2
    rw [← hv, ← WithLp.prod_norm_sq_eq_of_L2, U.norm_map]

end QG.Scalar.Integration.RegisteredClockBlocks
