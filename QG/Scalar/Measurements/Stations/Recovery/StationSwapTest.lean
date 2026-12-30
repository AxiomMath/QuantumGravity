import QG.Scalar.Measurements.Stations.Recovery.StationSwapRows

/-! A swap comparison on a supplied split gives an accessible channel. -/

noncomputable section

open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Records
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Processing the first insertion after the left unitary gives access in the
generated algebra, with the matrix error bounded by the two vector errors. -/
theorem stationSwapTest {H R : Hilbert} (J : Split H H R) (M N : Algebra H)
    (U V : Unitary R R) (a b : H.E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hU : ∀ T ∈ commutant (M ∪ (fun A : Op H => A.adjoint) '' M),
      Commute (unitaryOp U) (J.left.pull T))
    (hV : ∀ T ∈ N, Commute (unitaryOp V) (J.right.pull T)) :
    ∃ F : Channel H H, Accessible (generated M) F.pull ∧
      ∀ (u v : H.E), ‖u‖ = 1 → ‖v‖ = 1 → ∀ T ∈ N, ‖T‖ ≤ 1 →
        ‖⟪u, (F.pull T - T) v⟫_ℂ‖ ≤
          ‖U (J.pair u a) - V (J.pair b u)‖ + ‖U (J.pair v a) - V (J.pair b v)‖ := by
  have hRows : ∀ v : H.E, ∑ _ : Unit, ‖(1 : Op H) v‖ ^ 2 = ‖v‖ ^ 2 := by simp
  obtain ⟨F,hF,hBound⟩ := stationSwapRows J M N U V (fun _ : Unit => a)
    (fun _ => b) (fun _ => ha) (fun _ => hb) (fun _ => 1) hRows
    (fun T hT => ⟨hU T hT,fun _ => Commute.one_right _⟩)
    (fun T hT => ⟨hV T hT,fun _ => Commute.one_right _⟩)
  refine ⟨F,hF,fun u v hu hv T hT hNorm => ?_⟩
  simpa only [one_apply_eq_self, Fintype.sum_unique, Real.sqrt_sq (norm_nonneg _)]
    using hBound u v hu hv T hT hNorm

end QG.Scalar.Measurements.Stations
