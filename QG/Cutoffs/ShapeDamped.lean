import QG.Cutoffs.ShapeComparison
import QG.Cutoffs.ShapeControl
import QG.Cutoffs.DampedLimit

/-! The positive square-root exponential works on the whole unit
sphere, including inputs varying jointly with degree and shape. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs.PaddedData
open ScalarModel Construction Oscillator Spectral QG.Geometry QG.Approximation

variable {c : Constants} {F : WeightedAxes} {C : Chart c} {b : Series}
    {hp : ∀ a, PlaneBounds C (liftLinear (F.basis a))}
    {q : Degrees} {r : References (F.plan C b hp)}
    (D : PaddedData (F.plan C b hp) q r)
    (A : Counts) (j : ℕ)

variable {n : ℕ} {K : Set (Sample n)} (β : Decay) (k : ℕ)

theorem uniformInput (hK : IsCompact K) (w : Mixed n) :
    TendstoUniformly (β := (axesSpace A).E)
      (fun m (a : Shapes j × K × {x : (axesSpace A).E // ‖x‖ = 1}) =>
        D.visits.damped (shapeSite A a.1) m β k n w a.2.1 a.2.2.val)
      (fun a => D.direct.damped (shapeSite A a.1) β k n w a.2.1 a.2.2.val) (shapeTail A j b) := by
  let Ω := K × {x : (axesSpace A).E // ‖x‖ = 1}
  let v := fun t : Ω => t.2.val
  let u := fun t : Ω => rootInput c.quantum (axesMap A) β.val (v t)
  refine D.uniformGraph A j hK (z := fun t : Ω => t.1)
    (X := fun i t => atInput (D.visits.damped (shapeSite A i.2) i.1 β 0) (v t))
    (x := fun _ => u) (x₀ := fun _ => u) ?_
    (D.dampedBounds A j β (x := v) (z := fun t : Ω => t.1.val) zero_le_one (fun t : Ω => t.2.property.le) hK
      (fun t : Ω => t.1.property)) ?_ w k
    (Y := fun i t => D.visits.damped (shapeSite A i.2) i.1 β k n w t.1 (v t))
    (V := fun θ t => D.direct.damped (shapeSite A θ) β k n w t.1 (v t)) ?_ ?_
  · apply eventuallyAcross.mpr
    filter_upwards [evenTail (shapeSite A (center j)) b] with m he θ t
    rw [D.finiteAt A j θ he]
    exact D.visits.dampedRuns (shapeSite A θ) he m.2 β (v t)
  · exact Metric.tendstoUniformly_iff.mpr fun ε hε => .of_forall fun _ _ => by simpa using hε
  · apply eventuallyAcross.mpr
    filter_upwards [evenTail (shapeSite A (center j)) b] with m he θ t
    exact D.visits.dampedGraph (shapeSite A θ) he m.2 β k n w t.1 (v t)
  · intro θ t
    exact (D.direct.dampedStrong (shapeSite A θ) β k (v t) w hK).2.tendsto_at t.1.property

theorem uniformDamped (hK : IsCompact K) (w : Mixed n) :
    TendstoUniformly (β := Op (axesSpace A)) (fun m (a : Shapes j × K) =>
        D.visits.damped (shapeSite A a.1) m β k n w a.2)
      (fun a => D.direct.damped (shapeSite A a.1) β k n w a.2) (shapeTail A j b) := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp (D.uniformInput A j β k hK w) _
    (half_pos hε)] with m hm a
  erw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hε).le ?_)
    (half_lt_self hε)
  intro x hx
  have h := hm (a.1,a.2,⟨x,hx⟩)
  erw [dist_eq_norm] at h
  exact h.le

end QG.Cutoffs.PaddedData
