import QG.Geometry.Hamiltonian.SumReduction
import QG.Geometry.Hamiltonian.ParityTransport

/-! The chart restricted to the common radius of all reduction estimates. The gauge
bracket, both fluxes and the symmetry laws use the same solutions as the finite jets. -/

noncomputable section
open Filter
open scoped Topology ENNReal
namespace QG.Geometry
open ScalarModel

set_option synthInstance.maxSize 1024

theorem weighted_gauge {z : Fields} (ht : z.IsTT) (c : Constants) (p : Potentials)
    (x : Space3) :
    (∑ i, z.momentum c p x i i) = 0 ∧
    ∀ j, (∑ i, partialD (fun y => traceFree (z.metric c p y) i j) i x) = 0 := by
  have hf (i j : Axis) (y : Space3) :
      traceFree (z.metric c p y) i j = c.kappa * z.q i j y := by
    have he : (∑ k, z.metric c p y k k) = 3 * (1 + p.u y) := by
      simp [Fields.metric, kr, Finset.sum_add_distrib, ← Finset.mul_sum, ht.1.trace, Axis]
      ring
    rw [traceFree, Matrix.of_apply, he, Fields.metric, Matrix.of_apply]
    ring
  constructor
  · simp [Fields.momentum, kr, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
      ht.2.trace, Axis]
    ring
  · intro j
    simp_rw [hf, partialD_scale, ← Finset.mul_sum, ht.1.div, mul_zero]

namespace CommonReduction

variable {c : Constants} (D : CommonReduction c) {z : Label}

private theorem regular (hz : smallData D.radius z) : RegularPotential (einsteinSolve c z) := by
  rw [← congrFun (einstein_bounds c).solution z]
  exact ((einsteinChart c).branch _ (smallData_mono D.included hz)).1

def chart : Chart c where
  radius := D.radius
  ball := D.ball
  radii := ⟨D.positive.1, D.positive.2.1⟩
  solve := einsteinSolve c
  origin := (einsteinGerm c 5).atLabel_origin
  branch z hz := by
    have ht : (readData (includeLabel 5 z)).IsTT := by
      rw [readData_include]
      exact fields_tt z
    have H := D.reduced _ (smallData_include hz) ht
    have h := D.regular hz
    refine ⟨h, ?_, ?_, fun p hp hn hc => ?_⟩
    · rw [einsteinSolve, SolutionGerm.atLabel, ← fourSum_smooth _ h.1 h.2.1]
      exact (ENNReal.ofReal_lt_ofReal_iff D.positive.2.1).mpr (D.small _ (smallData_include hz))
    · have he := H.constraints
      rw [readData_include] at he
      exact he
    · obtain ⟨w, hw, hw'⟩ := potential_lift hp hn
      exact hw.symm.trans (congrArg readPotential (H.unique w hw' (by
        rw [readData_include, hw]
        exact hc)))
  positive z hz := by
    rw [← congrFun (einstein_bounds c).solution z]
    exact (einsteinChart c).positive _ (smallData_mono D.included hz)

theorem solve_eq : D.chart.solve = (einsteinChart c).solve := (einstein_bounds c).solution.symm

theorem bounds : ChartBounds D.chart := by
  have H := einstein_bounds c
  obtain ⟨K, hK, hk⟩ := H.quadratic
  obtain ⟨B, hB, hb⟩ := H.relative
  refine ⟨rfl, fun Z hz => H.analytic Z (hz.trans_le D.included),
    ⟨K, hK, fun ε he hr z hz => ?_⟩, ⟨B, hB, fun ε he hr z hz => ?_⟩⟩
  · rw [D.solve_eq]
    exact hk ε he (hr.trans D.included) z hz
  · rw [Chart.energy, D.solve_eq]
    exact hb ε he (hr.trans D.included) z hz

theorem gauge (hz : smallData D.radius z) :
    (∀ x, 0 < 1 + (multipliers c z).u x) ∧
    potentialNorm (multipliers c z) ≤ ENNReal.ofReal (D.constant * D.radius^2) ∧
    ∀ w : Unknown 5, PreservesGauge c (fields z) (D.chart.solve z) (readPotential w) ↔
      w = (einsteinGauge c 5).correction (includeLabel 5 z) := by
  have ht : (readData (includeLabel 5 z)).IsTT := by rw [readData_include]; exact fields_tt z
  have H := D.reduced _ (smallData_include hz) ht
  obtain ⟨hu, hv, _⟩ := D.multipliers_smooth (smallData_include hz)
  refine ⟨H.lapse_pos, ?_, fun w => ?_⟩
  · rw [multipliers, ← fourSum_smooth _ hu hv]
    exact ENNReal.ofReal_le_ofReal (D.estimates le_rfl ((smallData_iff z).mp hz) ht).multiplier
  · have he := H.preserves w
    rw [readData_include] at he
    exact he

theorem parity (e : Parity) (hz : smallData D.radius z) :
    multipliers c (e.act z) = e.potentials (multipliers c z) := by
  have ht : (readData (includeLabel 5 z)).IsTT := by rw [readData_include]; exact fields_tt z
  have h := (e.weighted_common D.toReductionBall ht (smallData_include hz)).2.1
  rw [e.dataMap_label, e.potentialMap_apply] at h
  exact (congrArg readPotential h).trans (e.read_unknown _)

end CommonReduction

/-- One choice of the radii and map for every positive ℏ at fixed G. -/
theorem chart_fixed_gravity (g : ℝ) (hg : 0 < g) :
    ∃ (r ρ K : ℝ) (S M : Label → Potentials),
      0 < r ∧ 0 < ρ ∧ 0 < K ∧ ∀ (t : ℝ) (ht : 0 < t),
      ∃ C : Chart ⟨g, t, hg, ht⟩, C.radius = r ∧ C.ball = ρ ∧ C.solve = S ∧
        (∀ z, smallData r z → PreservesGauge ⟨g, t, hg, ht⟩ (fields z) (S z) (M z)) ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ r → ∀ z, smallData ε z →
          |C.energy z - freeEnergy z| ≤ K * ε * freeEnergy z := by
  let c : Constants := ⟨g, 1, hg, one_pos⟩
  obtain ⟨D⟩ := common_reduction c
  obtain ⟨K, hK, h⟩ := D.bounds.relative
  refine ⟨D.radius, D.ball, K, D.chart.solve, multipliers c, D.positive.1, D.positive.2.1,
    hK, fun t ht => ?_⟩
  let C : Chart ⟨g, t, hg, ht⟩ := ⟨D.radius, D.ball, D.chart.radii, D.chart.solve,
    D.chart.origin, D.chart.branch, D.chart.positive⟩
  exact ⟨C, rfl, rfl, rfl, fun _ hz => ((D.gauge hz).2.2 _).mpr rfl, h⟩

end QG.Geometry
