import QG.Scalar.Geometry.ForwardRates.ForwardOriginalSlab
import QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierTail

/-! The order-five continuity statement for the installed buffered launch. -/

noncomputable section
open Set

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 900000

/-- The continuation supplies an open buffer, one order-six stationary
chart and an entrance radius for every compact interval. The actual
propagator at each admissible fixed entrance is strongly continuous in
order five on that compact interval. -/
theorem radial_forward_buffered_launch_orderFive
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) (hc : Convex ℝ K) :
    ∃ I : Set ℝ, IsOpen I ∧ OrdConnected I ∧ K ⊆ I ∧
      ∃ d > (0 : ℝ), ∃ ε > (0 : ℝ), ε ≤ d ∧
        ∀ t ∈ K, ∀ z, admissible (A.y t) ε z →
          slab I A.y d (fun s => A.flow t s z) A.solve ∧
          ContinuousOn (fun s => coordinates 5 (A.flow t s z)) K := by
  obtain ⟨I,hI,hOrd,hKI,_,_,_,d,hd,ε,hε,hεd,⟨M,hChart⟩,hSolve,_,hMove⟩ :=
    A.moves K hK
  obtain ⟨B,hB,hNorm⟩ := continuation_compact_xNorm_bound A hK 6
  refine ⟨I,hI,hOrd,hKI,d,hd,ε,hε,hεd,fun t ht z hz => ?_⟩
  let f (s : ℝ) := A.flow t s z
  have hSlab : slab I A.y d f A.solve := ((hMove t ht).2.2.2.1 z hz).2
  refine ⟨hSlab, radial_forward_original_slab_orderFive hI hK hc hKI hSlab
    (A := M) ?_ (B := B+d) (by positivity) ?_⟩
  · intro s hs
    rw [hSolve s (hKI hs)]
    exact hChart s (hKI hs)
  · intro s hs
    have hf := (hSlab.2 s (hKI hs)).1
    have hy := (A.lift s).2.1
    calc
      xNorm 6 (f s) = xNorm 6 ((f s - A.y s) + A.y s) := by rw [sub_add_cancel]
      _ ≤ xNorm 6 (f s - A.y s) + xNorm 6 (A.y s) := xNorm_add_le (x_sub (hf.1 6) (hy 6)) (hy 6)
      _ ≤ B+d := (add_le_add hf.2.le (hNorm s hs)).trans_eq (add_comm _ _)

end QG.Scalar.Geometry.Dirichlet
