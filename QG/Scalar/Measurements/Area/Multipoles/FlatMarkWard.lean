import QG.Scalar.Measurements.NullFaces.Flux.FaceWardDensity
import QG.Scalar.Measurements.Area.Multipoles.FlatMarkCoordinates

/-! The two local wave statements needed for the complete flat Ward access. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Boson

namespace QG.Scalar.Laboratory

/-- On the canonical flat inverse, the equator switch and exterior
vanishing suffice. The rescaling, coordinate inversion, and full
completion are proved on the same mark. -/
theorem flatWardData_of_local_wave {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b B C : ℝ} {H : Harmonics} {D : Diamond e b 0}
    (V : Inverse H D false C) {S : History → Tangent} (hS : QG.Canonical.Linearizes e S)
    (hB : 0 < B)
    (switch : ∀ u, pairSupport (Metric.ball 0 b) u →
      ∃ J : Source, completeIn D J ∧ V.f (V.read J) =ᵐ[volume] amplitude c.hbar u)
    (outside : ∀ u, pairSupport {r | b < ‖r‖} u →
      ∀ p ∈ D.domain,
        deriv (fun a : ℝ => metricPath c e.lift (e.flow (energyData c (0 + a • u))) p) 0 = 0 ∧
        deriv (fun a : ℝ => scalarPath (e.flow (energyData c (0 + a • u))) p) 0 = 0) :
    FlatWardData V S B := by
  have hb : 0 < b := D.regular.2.2.2.2.1
  have hlength : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  let L := B*c.length/b
  have hL : 0 < L := div_pos (mul_pos hB hlength) hb
  refine ⟨flatMark_insideSwitch_of_equator V hS hB switch, ?_, ?_,
    fun F hF => flatMark_completedDensity V S hL hF⟩
  · intro z hz
    obtain ⟨u, hu, he⟩ := flatMark_exterior_coordinates hS hL z hz
    have hradius : c.length * B / L = b := by
      dsimp [L]
      field_simp
    rw [hradius] at hu
    exact ⟨u, hu, he⟩
  · intro u hu J hJ
    apply sourcePair_eq_zero_of_vanishing
    exact fun p hp => outside u hu p (hJ.2 hp)

end QG.Scalar.Laboratory
