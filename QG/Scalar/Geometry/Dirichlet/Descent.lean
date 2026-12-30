import QG.Scalar.Geometry.Dirichlet.Auxiliary
import QG.Canonical.RegularSlices
import QG.Boson.Labels

/-! The complete stationary equation, including the sourced test planes,
depends only on the weighted Fourier class. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry
open ScalarModel QG.Geometry Canonical

variable {c : Constants} {y z : Amp}

theorem data_congr (h : y =ᵐ[volume] z) : Energy.data y = Energy.data z := by
  obtain ⟨hq, hp⟩ := RegularSlices.fields_congr h
  simp only [Energy.data, hq, hp]

theorem spatialMetric_congr (c : Constants) (h : y =ᵐ[volume] z) :
    spatialMetric c y = spatialMetric c z := by
  funext a x
  simp only [spatialMetric, (RegularSlices.fields_congr h).1]

theorem liftMetric_congr (c : Constants) (h : y =ᵐ[volume] z) : liftMetric c y = liftMetric c z := by
  funext a x
  simp only [liftMetric, spatialMetric_congr c h]

theorem source_congr (c : Constants) (h : y =ᵐ[volume] z) : Energy.source c y = Energy.source c z := by
  obtain ⟨hq, hp⟩ := RegularSlices.fields_congr h
  funext r a x
  simp only [Energy.source, liftMetric_congr c h, scalarHamiltonian, hq, hp]

theorem action_congr (c : Constants) (h : y =ᵐ[volume] z) : Energy.action c y = Energy.action c z := by
  funext r a
  simp only [Energy.action, data_congr h, source_congr c h]

theorem finite_congr (c : Constants) (h : y =ᵐ[volume] z) : Energy.finite c y = Energy.finite c z := by
  funext r a
  simp only [Energy.finite, data_congr h, source_congr c h]

theorem stationary_congr {r : Space3 → Tensor} {a : Aux} (h : y =ᵐ[volume] z)
    (ha : Energy.Stationary c y r a) : Energy.Stationary c z r a := by
  refine ⟨ha.regular, ha.dirichlet, ?_, ?_, ?_, ?_⟩
  · simpa only [spatialMetric_congr c h, liftMetric_congr c h] using ha.margins
  · simpa only [finite_congr c h] using ha.defined
  · simpa only [action_congr c h] using ha.critical
  · simpa only [action_congr c h, finite_congr c h] using ha.planes

variable {R : ℝ} {lift : Amp → Aux}

theorem stationaryClass_descends (B : SmallBranch.StationaryClass c R lift)
    (h : ∀ u, inBall R u → SmoothEnergy u → Energy.Stationary c u 0 (lift u)) :
    RegularSlices.Descends R lift := by
  intro y z hy hz sy sz he
  exact B.unique z hz sz (lift y) (stationary_congr he (h y hy sy)) (B.chosen y hy sy)

theorem energyData_smul (c : Constants) (a : ℝ) (z : Label) :
    energyData c (a • z) = a • energyData c z := by
  funext k
  simp only [energyData, Boson.amplitude_smul_label, toEnergy, weightedAmp, Pi.smul_apply,
    smul_comm (Real.sqrt (c.hbar * ‖k‖)) a]

@[simp] theorem energyData_zero (c : Constants) : energyData c 0 = 0 := by
  simpa only [zero_smul] using energyData_smul c 0 0

theorem stationaryClass_zero (B : SmallBranch.StationaryClass c R lift)
    (hy : inBall R y) (h : y =ᵐ[volume] 0) (hs : SmoothEnergy y) : lift y = 0 := by
  obtain ⟨r, hr, _, ha⟩ := weightedLift_stationary c
  obtain ⟨s, hpos, hb⟩ := weightedLift_smallAux c B.positive
  have he : energyData c 0 =ᵐ[volume] y := by rw [energyData_zero]; exact h.symm
  have ha' := stationary_congr he (ha 0 (smallData_nhds hr).self_of_nhds)
  rw [← B.unique y hy hs _ ha' (hb 0 (smallData_nhds hpos).self_of_nhds), weightedLift_origin]

end QG.Scalar.Geometry
