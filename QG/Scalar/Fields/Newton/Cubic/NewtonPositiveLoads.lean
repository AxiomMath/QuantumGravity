import QG.ScalarModel.Entanglement
import QG.Scalar.Fields.Newton.Cubic.NewtonRaysEntrance

/-! Nonvanishing of the calibrated Newton trials and the joint path loads. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Paths

private theorem disjoint_scaled_tests_ne_zero {p q : Test} {a b : ℝ}
    (hp : p ≠ 0) (hSep : Disjoint (tsupport p) (tsupport q)) (ha : a ≠ 0) :
    a • p + b • q ≠ 0 := by
  intro hZero
  apply hp
  ext x
  change p x = 0
  by_contra hpx
  have hqx : q x = 0 := image_eq_zero_of_notMem_tsupport
    (fun hx => Set.disjoint_left.mp hSep (subset_tsupport _ hpx) hx)
  have hx := congrArg (fun u : Test => u x) hZero
  have hProduct : a * p x = 0 := by simpa [smul_eq_mul, hqx] using hx
  exact mul_ne_zero ha hpx hProduct

/-- Every calibrated signed scalar load, scalar reference, and tensor trial
has a nonzero launch label. -/
theorem NewtonTrial.ne_zero {p q f : Test} {E : TT} {z h : Label}
    (hz : NewtonTrial p q f E z h) (hCal : calibrationData p q f E) : z ≠ 0 := by
  obtain ⟨hp, hq, hBand, _, _, hForce⟩ := hCal
  have hSign (i : Bool) : fairSign i ≠ 0 := by cases i <;> norm_num [fairSign]
  rcases hz with ⟨i, j, rfl, _⟩ | ⟨j, rfl, _⟩ | ⟨rfl, _⟩
  · have hSep : Disjoint (tsupport p) (tsupport q) := by
      obtain ⟨d, hInside, hOutside⟩ := hBand
      refine Set.disjoint_left.mpr fun {x} hx hy => ?_
      have hin : ‖x‖ < d := by simpa only [Metric.mem_ball, dist_zero_right] using hInside hx
      exact (not_lt_of_ge hin.le) (hOutside x hy)
    intro hZero
    exact disjoint_scaled_tests_ne_zero hp.2.1 hSep (hSign i)
      (congrArg (fun u : Label => u.2.2) hZero)
  · intro hZero
    have hScalar : fairSign j • q = 0 := congrArg (fun u : Label => u.2.2) hZero
    exact hq.2.1 ((smul_eq_zero.mp hScalar).resolve_left (hSign j))
  · intro hZero
    have hf : f = 0 := congrArg (fun u : Label => u.1.2) hZero
    subst f
    have hForceZero : forcePair 0 E = 0 := by simp [forcePair, partialD]
    exact hForce.ne' hForceZero

/-- The two separated translates in each joint load give a nonzero label
at every positive strength. -/
theorem newton_joint_load_ne_zero (l : ScalarModel.Paths.Layout) {r : ℝ} (hr : 0 < r)
    (i : Path) : jointLoad l r i ≠ 0 := by
  let s : Paths.Slot := (false, i.1)
  let t : Paths.Slot := (true, i.2)
  have hs : l.f s ≠ 0 := by
    intro hZero
    apply l.compact.2.1
    ext x
    let a := (if s.2 = 0 then l.u else -l.u) • axis 0 + (if s.1 then -l.v else l.v) • axis 1
    have ht : l.f s (x + a) = l.bump x := by simpa [a] using l.translate s (x + a)
    rw [hZero] at ht
    exact ht.symm
  have hSlots : s ≠ t := by simp [s, t]
  intro hZero
  have hScalar : r • (l.f s + l.f t) = 0 := congrArg (fun u : Label => u.2.2) hZero
  exact disjoint_scaled_tests_ne_zero hs (l.separate hSlots) hr.ne'
    (by simpa only [smul_add] using hScalar)

end QG.Scalar.Fields
