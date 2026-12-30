import QG.Scalar.Geometry.Dirichlet.SpatialTT
import QG.Scalar.Geometry.Dirichlet.TensorMomentum
import QG.Scalar.Geometry.Dirichlet.TensorRateBounds
import QG.Geometry.Hamiltonian.GaugePairing

/-! The free tensor metric equation on the actual stationary branch. -/

noncomputable section
open MeasureTheory Matrix
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry QG.Geometry.Hamiltonian

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1400000

private theorem traceFree_isSymm {A : Mat3} (hA : A.IsSymm) : (traceFree A).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [traceFree, Matrix.of_apply, hA.apply i j, kr, eq_comm (a := i) (b := j)]

private theorem traceFree_isTraceless (A : Mat3) : (traceFree A).trace = 0 := by
  simp [traceFree, Matrix.trace, kr, Axis, Finset.sum_sub_distrib]
  ring

theorem velocity_spatialTT {y : Amp} (hy : SmoothEnergy y) (a : ℝ) :
    SpatialTT (fun x => Matrix.of fun i j => a * velocity y (tt i j) x) := by
  refine ⟨fun i j => contDiff_const.mul (Energy.velocity_smooth hy (tt i j)), ?_, ?_, ?_, ?_⟩
  · intro i j
    exact ((velocityDerivative_l2_xNorm_two [] (by simp) hy (tt i j)).1).const_mul a
  · intro x
    exact Matrix.IsSymm.ext fun i j => congrArg (a * ·) (congrFun (Energy.tensor_fields_symm hy j i).2 x)
  · intro x
    change (∑ i, a * velocity y (tt i i) x) = 0
    rw [← Finset.mul_sum, (free_transverse hy).2.2.1 x, mul_zero]
  · intro j x
    change (∑ i, partialD (fun r => a * velocity y (tt i j) r) i x) = 0
    have hd (i : Axis) : partialD (fun r => a * velocity y (tt i j) r) i x =
        a * partialD (velocity y (tt i j)) i x := by
      unfold partialD
      rw [fderiv_const_mul ((Energy.velocity_smooth hy (tt i j)).differentiable one_ne_zero x)]
      rfl
    simp_rw [hd, ← Finset.mul_sum, (free_transverse hy).2.2.2 j x, mul_zero]

/-- The trace-free component of the local ADM metric speed is exactly
the reconstructed free metric speed, pointwise on the common small ball. -/
theorem PhaseGradient.metric_traceFree {c : Constants} {B : StationaryEnergy c}
    (G : PhaseGradient B) : ∃ r > 0, ∀ {y : Amp}, inBall G.radius y → SmoothEnergy y →
      xNorm 2 y + ‖B.w (coordinates 2 y)‖ < r → ∀ x,
      let a := B.lift y
      let X := generator c (Energy.data y) (Energy.potentials a) (1 + a.2.1) a.2.2
      traceFree (X x).metric = Matrix.of fun i j => c.kappa * velocity (G.grad y) (tt i j) x := by
  obtain ⟨r, hr, H⟩ := G.tensor_metric_test
  obtain ⟨s, hs, K, hK, hpos, hwithin⟩ := compact_baseDensityValues c
  refine ⟨min r s, lt_min hr hs, ?_⟩
  intro y hy hys hsmall x a X
  let p := B.w (coordinates 2 y)
  let A : Metric3 := fun u => (X u).metric
  let D : Metric3 := fun u => Matrix.of fun i j => c.kappa * velocity (G.grad y) (tt i j) u
  have hb : inBall B.radius y := ⟨hy.1, hy.2.trans_le G.subset⟩
  have hstat := (B.constrained y hb hys).1
  have hreg := Energy.regularPoint_of_stationary hstat hys
  have hgauge := stationary_preserves_gauge hys hstat
  have hN : ContDiff ℝ 1 (1 + a.2.1) :=
    contDiff_const.add ((hstat.regular a.2.1 (auxiliarySlot_mem a (true,none))).1 1)
  have hV (i : Axis) := (hstat.regular (a.2.2 i) (auxiliarySlot_mem a (true,some i))).1 2
  have hA : MatSmooth 1 A := by
    intro i j
    simp only [A, X, metric_component]
    exact metricRate_smooth c (Energy.data y) (Energy.potentials a) (1 + a.2.1) a.2.2
      hreg.metric (fun u => (hreg.positive u).det_pos) hreg.momentum hN hV i j
  have hmem := metric_rate_memLp hys p hK hpos
    (hwithin y p hys (hsmall.trans_le (min_le_right _ _))) hstat
  have hAT : SpatialTT (fun u => traceFree (A u)) := by
    refine ⟨?_, ?_, fun u => traceFree_isSymm (velocity_symmetric
      ⟨fun v => Matrix.isHermitian_iff_isSymm.mp (hreg.positive v).1, hreg.symmetric⟩ _ _ u),
      fun u => traceFree_isTraceless (A u), ?_⟩
    · intro i j
      exact (hA i j).sub ((contDiff_const.mul (ContDiff.sum fun k _ => hA k k)).div_const 3)
    · intro i j
      have ht : MemLp (fun u => ∑ k, A u k k) 2 volume :=
        memLp_finsetSum Finset.univ fun k _ => hmem k k
      have hi : MemLp (fun u => A u i j) 2 volume := hmem i j
      convert hi.sub ((ht.const_mul (kr i j)).mul_const ((3 : ℝ)⁻¹)) using 1
      funext u
      exact congrArg (A u i j - ·) (div_eq_mul_inv _ _)
    · intro j u
      have hsym (v : Space3) : (traceFree (A v)).IsSymm := traceFree_isSymm
        (velocity_symmetric ⟨fun w => Matrix.isHermitian_iff_isSymm.mp (hreg.positive w).1,
          hreg.symmetric⟩ _ _ v)
      have h := congrFun hgauge (some j,u)
      change gaugeShift c (Energy.data y) (Energy.potentials a) (1 + a.2.1) a.2.2 j u = 0 at h
      rw [← metric_div] at h
      have he (i : Axis) : (fun v => traceFree (A v) j i) =
          fun v => traceFree (A v) i j := funext fun v => (hsym v).apply i j
      change (∑ i, partialD (fun v => traceFree (A v) j i) i u) = 0 at h
      simpa only [he] using h
  have hDT : SpatialTT D := velocity_spatialTT (G.grad_smoothEnergy hy hys) _
  apply congrFun (hAT.eq_of_schwartz_tests hDT ?_) x
  intro q
  have htrace (u : Space3) : (Matrix.of fun i j => q.val i j u).trace = 0 := by
    change ∑ i, q.val i i u = 0
    simpa only [_root_.sum_apply, FunLike.coe_zero, Pi.zero_apply] using
      congrArg (fun f : Test => f u) (tt_trace q)
  simp_rw [traceFree_pair _ _ (htrace _)]
  rw [H hy hys (hsmall.trans_le (min_le_left _ _)) q]
  have hi (i j : Axis) : Integrable (fun u => D u i j * q.val i j u) :=
    (hDT.squareIntegrable i j).integrable_mul ((q.val i j).memLp 2 volume)
  simp only [D, dot3, Matrix.of_apply] at hi ⊢
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j), mul_assoc, integral_const_mul,
    ← Finset.mul_sum]

end QG.Scalar.Geometry.Dirichlet
