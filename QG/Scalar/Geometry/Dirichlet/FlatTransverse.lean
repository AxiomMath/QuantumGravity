import QG.Scalar.Geometry.Dirichlet.FlatRate
import QG.Geometry.Constraints.Boundary
import QG.Geometry.Hamiltonian.GaugePairing

/-! The flat mixed pairing of transverse free data with compact auxiliary tests. -/

noncomputable section
open Matrix MeasureTheory
namespace QG.Scalar.Geometry
open QG.Geometry QG.Geometry.Hamiltonian QG.ScalarModel QG.Canonical

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

private theorem baseMetricGradient_zero_aux (c : Constants) (y : Amp) (x : Space3)
    (k i j : Axis) : (baseDensityRates c y 0 x).metricGrad k i j =
      c.kappa * partialD (position y (tt i j)) k x := by
  change partialD (fun z => (1 + (0 : Aux).1.1 z) * kr i j + c.kappa * position y (tt i j) z) k x = _
  simp only [Prod.fst_zero, Pi.zero_apply, add_zero, one_mul]
  unfold partialD
  rw [fderiv_const_add]
  exact congrFun (partialD_scale c.kappa (position y (tt i j)) k) x

private theorem baseMomentum_zero_aux (c : Constants) (y : Amp) (x : Space3) :
    (baseDensityRates c y 0 x).momentum =
      Matrix.of fun i j => c.kappa⁻¹ * velocity y (tt i j) x := by
  ext i j
  simp [baseDensityRates, densityRates, Fields.momentum, Energy.data, Energy.potentials,
    partialD_zero, div_eq_inv_mul]

private theorem connectionFlux_flat (G : Axis → Axis → Axis → ℝ)
    (hs : ∀ a i j, G a i j = G a j i) (k : Axis) :
    connFlux 1 G k = (∑ i, G k i i) - ∑ i, G i i k := by
  fin_cases k <;> norm_num [connFlux, Matrix.one_apply, Axis, Fin.sum_univ_succ] <;>
    simp only [hs _ 1 0, hs _ 2 0, hs _ 2 1]

private theorem conformalConnection_pair (G : Axis → Axis → Axis → ℝ)
    (hs : ∀ a i j, G a i j = G a j i) (u : Function3) (x : Space3) :
    connectionPair 1 G (gradGamma u x) + connectionPair 1 (gradGamma u x) G =
      (∑ k, ((∑ i, G i i k) - ∑ i, G k i i) * partialD u k x) / 2 := by
  norm_num [connectionPair, gradGamma, Matrix.one_apply, kr, Axis, Fin.sum_univ_succ]
  simp only [hs _ 1 0, hs _ 2 0, hs _ 2 1]
  ring

private theorem transverseConnection_traces (c : Constants) {y : Amp} (hy : SmoothEnergy y)
    (htrace : ∀ k x, ∑ i, partialD (position y (tt i i)) k x = 0)
    (hdiv : ∀ j x, ∑ i, partialD (position y (tt i j)) i x = 0) (x : Space3) :
    let G := connectionOfRates 1 (baseDensityRates c y 0 x)
    (∀ a i j, G a i j = G a j i) ∧ (∀ k, ∑ i, G k i i = 0) ∧ (∀ k, ∑ i, G i i k = 0) := by
  intro G
  have hg (a i j : Axis) : G a i j = c.kappa *
      (partialD (position y (tt a j)) i x + partialD (position y (tt a i)) j x -
        partialD (position y (tt i j)) a x) / 2 := by
    simp [G, connectionOfRates, Matrix.one_apply, baseMetricGradient_zero_aux]
    ring
  have hs (i j : Axis) := (Energy.tensor_fields_symm hy i j).1
  refine ⟨fun a i j => ?_, fun k => ?_, fun k => ?_⟩
  · rw [hg a i j, hg a j i, hs j i]
    ring
  · calc
      (∑ i, G k i i) = c.kappa * (∑ i, (partialD (position y (tt i k)) i x -
          partialD (position y (tt i i)) k x / 2)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hg, hs k i]; ring
      _ = 0 := by rw [Finset.sum_sub_distrib, ← Finset.sum_div, hdiv k x, htrace k x]; ring
  · calc
      (∑ i, G i i k) = (c.kappa / 2) * (∑ i, partialD (position y (tt i i)) k x) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hg]; ring
      _ = 0 := by rw [htrace k x, mul_zero]

private theorem longitudinal_pair_flat {P : Mat3} (hs : P.IsSymm) (ht : P.trace = 0)
    (Y : Vector3) (x : Space3) :
    dot3 P (longitudinalAt Y x) = 2 * ∑ j, ∑ i, partialD (Y j) i x * P i j := by
  have hswap : (∑ i, ∑ j, P i j * partialD (Y i) j x) =
      ∑ i, ∑ j, P i j * partialD (Y j) i x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs.apply i j]
  have hcancel : (∑ i, ∑ j, P i j * (2 / 3 * kr i j * divergence Y x)) = 0 := by
    simp only [← mul_assoc, ← Finset.sum_mul]
    simp [kr, ← Finset.sum_mul, show (∑ i, P i i) = 0 from ht]
  simp only [dot3, longitudinalAt, Matrix.of_apply, longitudinal, mul_sub, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, hcancel, sub_zero, hswap, two_mul]
  rw [Finset.sum_comm (f := fun j i => partialD (Y j) i x * P i j)]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem directionLie_flat (v : Aux) (x : Space3) :
    metricLieOfRates flatValues (densityRatesDirection v x) =
      longitudinalAt v.2.2 x + ((2 / 3) * divergence v.2.2 x) • (1 : Mat3) := by
  ext i j
  simp [metricLieOfRates, flatValues, densityRatesDirection, longitudinalAt, longitudinal,
    Matrix.one_apply, kr, Finset.sum_add_distrib]

private theorem flatTransverse_pointwise (c : Constants) {y : Amp} (hy : SmoothEnergy y)
    (hqtrace : ∀ k x, ∑ i, partialD (position y (tt i i)) k x = 0)
    (hqdiv : ∀ j x, ∑ i, partialD (position y (tt i j)) i x = 0)
    (hptrace : ∀ x, ∑ i, velocity y (tt i i) x = 0) (v : Aux) (x : Space3) :
    let P := (baseDensityRates c y 0 x).momentum
    flatRateForm c (baseDensityRates c y 0 x) (ratesOfJet (auxiliaryJetAt v x)) =
      4 * c.gamma * (∑ j, ∑ i, partialD (v.1.2 j) i x * P i j) +
        2 * (∑ j, ∑ i, partialD (v.2.2 j) i x * P i j) := by
  intro P
  let D := baseDensityRates c y 0 x
  let E := densityRatesDirection v x
  let G := connectionOfRates 1 D
  let J := connectionOfRates 1 E
  obtain ⟨hsG, htG, hdG⟩ := transverseConnection_traces c hy hqtrace hqdiv x
  change (∀ a i j, G a i j = G a j i) at hsG
  change (∀ k, ∑ i, G k i i = 0) at htG
  change (∀ k, ∑ i, G i i k = 0) at hdG
  have hflux (k : Axis) : connFlux 1 (connectionOfRates 1 D) k = 0 := by
    change connFlux 1 G k = 0
    rw [connectionFlux_flat G hsG, htG, hdG, sub_zero]
  have hbulk : connectionPair 1 G J + connectionPair 1 J G = 0 := by
    rw [show J = gradGamma v.1.1 x from flatConnection v x]
    simp only [conformalConnection_pair G hsG, htG, hdG, sub_zero, zero_mul, Finset.sum_const_zero, zero_div]
  have hbulk' : connectionPair 1 G J / c.gamma + connectionPair 1 J G / c.gamma = 0 := by
    rw [← add_div, hbulk, zero_div]
  have hDl (i : Axis) : D.lapseGrad i = 0 := congrFun (partialD_zero i) x
  have hDs (i j : Axis) : D.shiftGrad i j = 0 := congrFun (partialD_zero i) x
  have hDlie : metricLieOfRates flatValues D = 0 := by
    ext i j
    simp [metricLieOfRates, flatValues, hDs]
  have hEπ : E.scalarMomentum = 0 := rfl
  have hEφ (i : Axis) : E.scalarGrad i = 0 := rfl
  have hp : P = Matrix.of (fun i j => c.kappa⁻¹ * velocity y (tt i j) x) := baseMomentum_zero_aux c y x
  have hsP : P.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [hp, Matrix.of_apply, (Energy.tensor_fields_symm hy i j).2]
  have htP : P.trace = 0 := by
    simp only [hp, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, ← Finset.mul_sum, hptrace x, mul_zero]
  have hP : dot3 1 P = 0 := by rw [dot3_comm, trace_pair, htP]
  have hdot (M : Mat3) : dot3 0 M = 0 := by simp [dot3]
  have hPE : dot3 P E.momentum = 2 * ∑ j, ∑ i, partialD (v.1.2 j) i x * P i j :=
    longitudinal_pair_flat hsP htP v.1.2 x
  have hLie : dot3 (metricLieOfRates flatValues E) P = 2 * ∑ j, ∑ i, partialD (v.2.2 j) i x * P i j := by
    rw [directionLie_flat v x, dot3_add_left, dot3_scale, hP, mul_zero, add_zero, dot3_comm]
    exact longitudinal_pair_flat hsP htP v.2.2 x
  rw [ratesOfJet_at]
  change flatRateForm c D E = _
  unfold flatRateForm densityRatePair
  simp only [show flatValues.metric = (1 : Mat3) from rfl, Matrix.det_one, Real.sqrt_one,
    inv_one, one_smul, show flatValues.lapseCorrection = 0 from rfl,
    show flatValues.shift = 0 from rfl, div_one, add_zero, one_mul, Matrix.mul_one,
    show D.momentum = P from rfl, hP, hDl, hEπ, hEφ, mul_zero, zero_mul, zero_div, sub_zero,
    Finset.sum_const_zero, hDlie, hdot, hflux, Pi.zero_apply]
  change c.gamma * dot3 P E.momentum - connectionPair 1 G J / c.gamma +
    (c.gamma * dot3 E.momentum P - connectionPair 1 J G / c.gamma +
      dot3 (metricLieOfRates flatValues E) P) = _
  rw [dot3_comm E.momentum P, hPE, hLie]
  linarith only [hbulk']

private theorem momentum_test_integral (c : Constants) {y : Amp} (hy : SmoothEnergy y)
    (hdiv : ∀ j x, ∑ i, partialD (velocity y (tt i j)) i x = 0) (Y : Vector3)
    (hY : ∀ j, HasCompactSupport (Y j) ∧ ContDiff ℝ 1 (Y j)) :
    let f := fun x => ∑ j, ∑ i, partialD (Y j) i x * (baseDensityRates c y 0 x).momentum i j
    Integrable f ∧ (∫ x, f x) = 0 := by
  intro f
  let row (j : Axis) : Vector3 := fun i x => c.kappa⁻¹ * velocity y (tt i j) x
  have hd (j : Axis) : divergence (row j) = 0 := by
    funext x
    simp only [row, divergence, partialD_scale, ← Finset.mul_sum, hdiv j x, mul_zero, Pi.zero_apply]
  have hibp (j : Axis) := divergence_ibp (v := row j)
    (fun i => contDiff_const.mul (Energy.velocity_smooth hy (tt i j))) (hY j).2 (hY j).1
  have hz (j : Axis) : (∫ x, ∑ i, partialD (Y j) i x * row j i x) = 0 := by
    have h := (hibp j).2
    simp only [hd, Pi.zero_apply, mul_zero, integral_zero] at h
    exact neg_eq_zero.mp h.symm
  have hf : f = fun x => ∑ j, ∑ i, partialD (Y j) i x * row j i x := by
    funext x
    simp only [f, row, baseMomentum_zero_aux, Matrix.of_apply]
  rw [hf]
  refine ⟨integrable_finsetSum _ (fun j _ => (hibp j).1), ?_⟩
  rw [integral_finsetSum _ (fun j _ => (hibp j).1)]
  simp only [hz, Finset.sum_const_zero]

/-- With the four transverse-traceless identities, the flat mixed pairing of
smooth free data with a compact auxiliary variation vanishes. -/
theorem flatRateForm_integral_transverse (c : Constants) {y : Amp} (hy : SmoothEnergy y)
    (hqtrace : ∀ k x, ∑ i, partialD (position y (tt i i)) k x = 0)
    (hqdiv : ∀ j x, ∑ i, partialD (position y (tt i j)) i x = 0)
    (hptrace : ∀ x, ∑ i, velocity y (tt i i) x = 0)
    (hpdiv : ∀ j x, ∑ i, partialD (velocity y (tt i j)) i x = 0)
    {v : Aux} (hv : QG.ScalarModel.variation v) :
    (∫ x, flatRateForm c (baseDensityRates c y 0 x) (ratesOfJet (auxiliaryJetAt v x))) = 0 := by
  have hY (t : Bool) (j : Axis) :
      HasCompactSupport (auxiliarySlot v (t, some j)) ∧
        ContDiff ℝ 1 (auxiliarySlot v (t, some j)) :=
    let h := hv _ (auxiliarySlot_mem v (t, some j))
    ⟨h.1, h.2 1⟩
  obtain ⟨hu, hu₀⟩ := momentum_test_integral c hy hpdiv v.1.2 (hY false)
  obtain ⟨hw, hw₀⟩ := momentum_test_integral c hy hpdiv v.2.2 (hY true)
  simp_rw [flatTransverse_pointwise c hy hqtrace hqdiv hptrace v]
  rw [integral_add (hu.const_mul _) (hw.const_mul _), integral_const_mul, integral_const_mul,
    hu₀, hw₀, mul_zero, mul_zero, add_zero]

end QG.Scalar.Geometry
