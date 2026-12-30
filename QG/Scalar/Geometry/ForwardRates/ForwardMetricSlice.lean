import QG.Scalar.Geometry.ForwardRates.ForwardDeterminant
import QG.Scalar.Geometry.Radial.Evolution.RadialForwardLowerChart
import QG.Scalar.Geometry.MassVariation.MassRayNoEscape
import QG.Scalar.Geometry.ForwardRates.PositionInput

/-! A positive metric floor on each literal stationary slice. -/

noncomputable section
open Filter MeasureTheory Set Matrix
open scoped Topology Matrix.Norms.Elementwise
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry
open private inverseReal_tendsto_cocompact from QG.Scalar.Geometry.ForwardRates.PositionInput

set_option maxHeartbeats 1100000

/-- The canonical spatial metric tends to the identity at the spatial end.
Local positive definiteness then gives a positive spatial floor. -/
theorem radial_forward_chart_slice_determinant_floor
    {y f : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ} {solve : Amp → Aux}
    (hBranch : Canonical.BH.onBranch y a 6 d B solve)
    (hf : SmoothEnergy f) (hNear : xNorm 6 (f-y) < d) :
    ∃ e > (0 : ℝ), ∀ x, e ≤ (spatialMetric units f (solve f) x).det := by
  let H := spatialMetric units f (solve f)
  obtain ⟨v,_,hVal⟩ := radial_chart_auxiliary_representative
    (s := 4) (by decide) hBranch hf hNear (false, none)
  have hU : Tendsto (solve f).1.1 (Bornology.cobounded Space3) (𝓝 0) := by
    have he : (solve f).1.1 = dirichletValue 4 v := (funext hVal).symm
    rw [he]
    exact dirichletValue_six_tendsto_cobounded v
  have hEnd : Tendsto H (Bornology.cobounded Space3) (𝓝 (1 : Mat3)) := by
    apply tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have hPos : Tendsto (position f (tt i j)) (Bornology.cobounded Space3) (𝓝 0) := by
      rw [Metric.cobounded_eq_cocompact]
      exact inverseReal_tendsto_cocompact _
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hU).mul
      (tendsto_const_nhds (x := kr i j)) |>.add
      ((tendsto_const_nhds (x := units.kappa)).mul hPos)
    simpa only [H, spatialMetric, Matrix.of_apply, add_zero, one_mul, mul_zero,
      Matrix.one_apply, kr] using h
  have hDet : Tendsto (fun x => (H x).det) (Bornology.cobounded Space3) (𝓝 1) := by
    simpa only [Function.comp_def, id_eq, Matrix.det_one] using (continuous_id.matrix_det.continuousAt
      (x := (1 : Mat3))).tendsto.comp hEnd
  have hOuter : ∀ᶠ x in Bornology.cobounded Space3, (1 / 2 : ℝ) < (H x).det :=
    hDet.eventually (Ioi_mem_nhds (by norm_num))
  obtain ⟨R, _, hR⟩ := (atTop_basis_Ioi.cobounded_of_norm.eventually_iff).1 hOuter
  have hReg := Energy.regularPoint_of_stationary (hBranch.2 f hf hNear).1 hf
  have hPos (x : Space3) : 0 < (H x).det := by
    simpa only [H, ← Energy.metric_data] using (hReg.positive x).det_pos
  have hCont : Continuous (fun x => (H x).det) := by
    apply Continuous.matrix_det
    exact continuous_pi fun i => continuous_pi fun j => by
      simpa only [H, ← Energy.metric_data] using (hReg.metric i j).continuous
  obtain ⟨x₀, _, hx₀⟩ := (isCompact_closedBall (0 : Space3) (max R 0)).exists_isMinOn
    (Metric.nonempty_closedBall.mpr (le_max_right R 0)) hCont.continuousOn
  refine ⟨min (H x₀).det (1 / 2), lt_min (hPos x₀) (by norm_num), fun x => ?_⟩
  by_cases hx : ‖x‖ ≤ max R 0
  · exact (min_le_left _ _).trans (hx₀ (by simpa only [Metric.mem_closedBall, dist_zero_right]))
  · exact (min_le_right _ _).trans (hR ((le_max_left R 0).trans_lt (lt_of_not_ge hx))).le

/-- The same literal slab and order-six solver have a common determinant
floor once the four bounded entries of the metric equation are supplied. -/
theorem radial_forward_slab_determinant_floor {I K : Set ℝ}
    (hK : IsCompact K) (hc : Convex ℝ K) (hKI : K ⊆ I)
    {y f : ℝ → Amp} {d : ℝ} {solve : Solver} (hSlab : slab I y d f solve)
    {B : ℕ → ℝ} (hBranch : ∀ t ∈ K, Canonical.BH.onBranch (y t) (solve t (y t)) 6 d B (solve t))
    {C : ℝ}
    (hSize : ∀ t ∈ K, ∀ x, ‖((1 : ℝ) + (solve t (f t)).2.1 x,
      spatialMetric units (f t) (solve t (f t)) x, spatialMomentum units (f t) (solve t (f t)) x,
      Hamiltonian.metricLie (spatialMetric units (f t) (solve t (f t))) (solve t (f t)).2.2 x)‖ ≤ C) :
    ∃ e > (0 : ℝ), ∀ t ∈ K, ∀ x, e ≤ (spatialMetric units (f t) (solve t (f t)) x).det := by
  let H (t : ℝ) := spatialMetric units (f t) (solve t (f t))
  apply radial_metric_floor_of_adm_equation hK hc units.gamma hSize
  · intro t ht
    exact radial_forward_chart_slice_determinant_floor (hBranch t ht)
      (hSlab.2 t (hKI ht)).1.1 (hSlab.2 t (hKI ht)).1.2
  · intro t ht x
    have hS := (hSlab.2 t (hKI ht)).2.1
    have hReg := Energy.regularPoint_of_stationary hS (hSlab.2 t (hKI ht)).1.1
    simpa only [H, ← Energy.metric_data] using (hReg.positive x).1.isSymm
  · intro t ht x i j
    have h := (((hSlab.2 t (hKI ht)).2.2.2 x).1.1 i j)
    simp only [Hamiltonian.generator, Energy.metric_data, Energy.momentum_data,
      Pi.add_apply, Pi.one_apply] at h
    exact h.1

end QG.Scalar.Geometry.Dirichlet
