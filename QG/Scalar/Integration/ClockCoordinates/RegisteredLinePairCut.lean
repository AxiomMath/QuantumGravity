import QG.Scalar.Integration.ClockLines.RegisteredLinePutCut
import QG.Scalar.Integration.Placement.RegisteredClockBlocks

/-! Joint translation of the spatial read and the put fixes each pure pair
in a positive summand under the physical momentum cut. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Witness
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open Canonical.SpatialInput (translate)

set_option autoImplicit false

variable (Z : RegisteredClockBlocks) (c : Constants) (μ : Measure Front.Fine)
variable (j : ℕ)

local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)
local notation "ν" => (μ.prod (volume : Measure Space3))
set_option quotPrecheck false in
local notation "putPair" => (fun (u : completedHilbert.E) (a : Z.line.H.E) =>
  Z.put j ((Z.join j).pair u a))

/-- A common spatial read of the translated inputs determines the physical
momentum support of the pure puts on this summand. -/
theorem linePair_cut [IsFiniteMeasure μ] {P : Op completedHilbert}
    (R : completedHilbert.E →L[ℂ] Lp completedHilbert.E 2 ν)
    (hR : ∀ u, ‖R u‖ = ‖P u‖) (hRange : R.range ≤ spatialSpace μ j)
    (hact : ∀ (Y : Space3) (u : completedHilbert.E), ∃ z : completedHilbert.E,
      (∀ a, translate X Y (putPair (P u) a) = putPair (P z) a) ∧
        (∀ᵐ q ∂ν, R z q = R u (q.1, q.2 - Y))) :
    ∀ u a, QG.Scalar.Binding.RowMomentum.cut X (Metric.closedBall 0 (r j / 50)) (putPair (P u) a) =
      putPair (P u) a := by
  have hInner (u z : completedHilbert.E) : ⟪R u, R z⟫_ℂ = ⟪P u, P z⟫_ℂ := by
    simp only [inner_eq_sum_norm_sq_div_four, ← map_smul, ← map_add, ← map_sub, hR]
  intro u a
  refine linePut_cut c μ j (putPair (P u) a) (R u) (hRange ⟨u, rfl⟩) ‖a‖ ?_
  intro Y
  obtain ⟨z, hPairs, hShift⟩ := hact Y u
  refine ⟨R z, hShift, ?_⟩
  calc
    _ = ⟪putPair (P u) a, putPair (P z) a⟫_ℂ :=
      congrArg (fun w : completedHilbert.E => ⟪putPair (P u) a, w⟫_ℂ) (hPairs a)
    _ = _ := by
      rw [(Z.put j).inner_map_map, (Z.join j).inner, ← hInner,
        inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]

end QG.Scalar.Integration.RegisteredClockBlocks
