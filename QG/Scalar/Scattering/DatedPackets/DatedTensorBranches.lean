import QG.Scalar.Scattering.DatedPackets.DatedTensorRow
import QG.Scalar.Scattering.DatedPackets.FastTensorJoin

/-! The dated tensor row supplies the finite Cartesian branches of the fast join. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering

open ScalarModel Fields

/-- Package the dated row as a fast tensor join. The input permutation
is inverse to the order of the active legs and spectator in the dated row. -/
theorem FastTensorJoin.of_row {c : Constants} {x : Realized c} {cut : ShearCut} {D : RareGapCut}
    {j : Fin 3 → MarkKind} {v : ℕ → Sector 3} {V : ℕ → x.H.E} {a t : ℕ → ℝ}
    (h : ∀ l, x.F.wave 2 (V l) =ᵐ[volume]
      datedTensorRow c cut D (a l)⁻¹ (a l * t l) j (cartesian c (v l))) :
    FastTensorJoin x cut D a t v V := by
  refine ⟨Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2) × Bool × (Axis × Axis) × (Axis × Axis),
    inferInstance,
    (fun ⟨_, π, _, _, _⟩ => π 0),
    (fun ⟨σ, _, rev, _, _⟩ => (datedJoinOrder σ rev).symm),
    (fun ⟨_, π, _, a, d⟩ s => ![tt a.1 a.2, tt d.1 d.2, s (Fin.rev (π 0))]),
    (fun ⟨_, _, _, a, _⟩ _ => a),
    (fun ⟨_, _, _, _, d⟩ _ => d),
    (fun ⟨_, π, _, _, _⟩ s => datedTensorAxes (s (π 0))),
    (fun ⟨σ, _, rev, _, _⟩ s => datedTensorWeight s (datedJoinShear c j σ rev)),
    (fun _ s => datedTensorWeight s (datedJoinGap c)), ?_, ?_⟩
  · intro branch s hs
    simp only [datedTensorWeight, ite_eq_left hs, and_self]
  · intro l
    filter_upwards [h l] with q hq s
    rw [congrFun hq s]
    have hTrial (σ : Equiv.Perm (Fin 3)) :
        datedOrder σ (cartesian c (v l)) = fastCubicTrial c σ.symm (v l) := rfl
    simp only [datedTensorRow, Fintype.sum_prod_type, datedTensorIntegral, hTrial]

end QG.Scalar.Scattering
