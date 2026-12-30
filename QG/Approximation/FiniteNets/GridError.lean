import QG.Approximation.FiniteNets.GridLines
import QG.Approximation.FiniteNets.TickError

/-! The approximation on a true input uses projections of the input and of the next true column. The line projection may be chosen after all these columns are fixed. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral QG.Recognition

variable {H : Hilbert} {E : Spectrum H} {t : ℝ} {k : ℕ} {x y : H.E}
    {v : Fin k → H.E} {d : Levels k}

namespace GridLines

variable (h : GridLines E t d v)
include h

theorem at_energy (hx : Graph E.operator x y) (hy : ‖lineSum v 1 y - y‖ ≤ t) :
    ‖lineSum v (fun i => d.val i) x - y‖ ≤ t * ‖x‖ + t := by
  obtain ⟨z,hz,hn⟩ := tick_error h.positive h.mesh hx
  have he : lineSum v (fun i => d.val i) x = lineSum v 1 z := by
    apply Finset.sum_congr rfl
    intro i _
    have hb := symmetricPair (realSymmetric E (lowerTick_meas t)) (h.cells i).tick hz
    rw [inner_smul_left,Complex.conj_ofReal] at hb
    simp only [Pi.one_apply,one_mul,hb]
  rw [he,← sub_add_sub_cancel _ (lineSum v 1 y) _,← lineSum_sub]
  exact (norm_add_le ..).trans (add_le_add ((lineSum_contract h.orthogonal _).trans hn) hy)

theorem heat_coeff (ζ : Cutoffs.Date) (i) (x : H.E) :
    ⟪v i,tickFlight E t ζ x⟫_ℂ = heatFactor ζ (d.val i) * ⟪v i,x⟫_ℂ := by
  let f := heatFactor ζ ∘ lowerTick t
  have he : E.bounded (star f) (v i) = conj (heatFactor ζ (d.val i)) • v i :=
    graphUnique (graphBounded E (bbStar (heat_composed ζ t)) _)
      ((h.cells i).graph (bbStar (heat_borel ζ)).1)
  unfold tickFlight
  rw [← ContinuousLinearMap.adjoint_inner_left,boundedAdj E (heat_composed ζ t),he,inner_smul_left]
  simp

theorem at_time (ζ : Cutoffs.Date) (hx : ‖lineSum v 1 x - x‖ ≤ t)
    (hy : ‖lineSum v 1 (flight E ζ x) - flight E ζ x‖ ≤ t) :
    ‖x + lineSum v (d.offset ζ) x - flight E ζ x‖ ≤ 2 * ‖ζ.val‖ * t * ‖x‖ + t + t := by
  let y := flight E ζ x
  let z := tickFlight E t ζ x
  have he : lineSum v (d.offset ζ) x = lineSum v 1 z - lineSum v 1 x := by
    rw [← lineSum_sub]
    apply Finset.sum_congr rfl
    intro i _
    simp only [z,Pi.one_apply,one_mul,inner_sub_right,h.heat_coeff,Levels.offset,sub_mul]
  rw [he,show x + (lineSum v 1 z - lineSum v 1 x) - flight E ζ x =
      (lineSum v 1 z - lineSum v 1 y + (lineSum v 1 y - y)) + (x - lineSum v 1 x) by
    dsimp only [y]; abel, ← lineSum_sub]
  refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add ?_ hy))
    (by rw [norm_sub_rev]; exact hx))
  exact (lineSum_contract h.orthogonal _).trans (tickFlight_error h.positive h.mesh ζ x)

end GridLines
end QG.Approximation
