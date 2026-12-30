import QG.Cutoffs.ShapeComparison
import QG.Cutoffs.ShapeControl

/-! Uniform comparison of the actual phase and of every oriented
mixed column. The trial vector can depend discontinuously on shape. -/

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

theorem vacuum (hj : 1 ≤ j) :
    TendstoUniformly (fun m θ => (D.law A j θ (some m)).dyn.S.vacuum)
      (fun θ => (D.law A j θ none).dyn.S.vacuum) (shapeTail A j b) := by
  let _ := degreeNonempty (shapeSite A (center j)) b
  have hf := D.trialOnBox A j hj
  have h := ((D.raw A j).projection (hf.mono fun _ h θ => (h θ).1.simple)
    (fun θ => (D.direct.site (shapeSite A θ)).1)).uniform
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [hf,Metric.tendstoUniformly_iff.mp h (ε/4) (by positivity)] with m hm hd θ
  let a := shapeSite A θ
  let v : (oscillatorSpace (A.g+A.s)).E := refVector r a
  let P := groundProjection (D.law A j θ none).dyn
  let Q := groundProjection (D.law A j θ (some m)).dyn
  obtain ⟨ht,ho⟩ := hm θ
  have hi := (D.direct.limits a).1
  have he : (D.law A j θ none).dyn.S.vacuum = NormedSpace.normalize (P v) :=
    D.direct.trials.phase a hi.projectionNe
  rw [he,ho ht.projectionNe]
  refine (normalizedDistance (x := P v) (y := Q v) hi.projectionBound ht.projectionNe).trans_lt ?_
  have hb : dist (P v) (Q v) ≤ dist P Q := by
    rw [dist_eq_norm,dist_eq_norm]
    have hn := (P-Q).le_opNorm v
    rw [show ‖v‖ = 1 from ht.unit,mul_one] at hn
    exact hn
  linarith only [hb,show dist P Q < ε/4 from hd θ]

variable {n : ℕ} {K : Set (Sample n)}

theorem uniformGround (hj : 1 ≤ j) (hK : IsCompact K) (w : Mixed n) (k : ℕ) :
    TendstoUniformly (β := (axesSpace A).E) (fun m (a : Shapes j × K) =>
      D.visits.images k (shapeSite A a.1) m n w a.2)
      (fun a => D.direct.images (shapeSite A a.1) k n w a.2) (shapeTail A j b) := by
  refine D.uniformGraph A j hK (z := id)
    (X := fun i _ => D.visits.values (shapeSite A i.2) i.1)
    (x := fun i _ => (D.law A j i.2 (some i.1)).dyn.S.vacuum)
    (x₀ := fun θ _ => (D.law A j θ none).dyn.S.vacuum)
    ((D.runs A j).mono fun _ h _ => h) (D.groundBounds A j hK) ?_ w k
    (Y := fun i z => D.visits.images k (shapeSite A i.2) i.1 n w z)
    (V := fun θ z => D.direct.images (shapeSite A θ) k n w z) ?_ ?_
  · refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    exact (Metric.tendstoUniformly_iff.mp (D.vacuum A j hj) ε hε).mono fun _ h t => h t.1
  · apply eventuallyAcross.mpr
    filter_upwards [evenTail (shapeSite A (center j)) b] with m he θ z
    exact (D.visits.number (shapeSite A θ) m.1 he m.2 k n w).2 z
  · intro θ z
    exact (D.direct.imageLimit (shapeSite A θ) k w hK).2.tendsto_at z.property

theorem uniformColumn (hj : 1 ≤ j) (hK : IsCompact K) (w : Mixed n) :
    TendstoUniformly (β := (axesSpace A).E) (fun m (a : Shapes j × K) =>
      D.visits.values (shapeSite A a.1) m n w a.2)
      (fun a => D.direct.values (shapeSite A a.1) n w a.2) (shapeTail A j b) := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp (D.uniformGround A j hj hK w 0) ε hε,
    evenTail (shapeSite A (center j)) b] with m hm he t
  have h := hm t
  rwa [(numberOp_zero _ _ _ _).mp (D.direct.graph (shapeSite A t.1) 0 w t.2),
    (numberOp_zero _ _ _ _).mp ((D.visits.number (shapeSite A t.1) m.1 he m.2 0 n w).2 t.2)] at h

end QG.Cutoffs.PaddedData
