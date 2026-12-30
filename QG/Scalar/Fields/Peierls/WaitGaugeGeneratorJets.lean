import QG.Scalar.Fields.Peierls.WaitGaugeMultiplierJets
import QG.Scalar.Fields.Peierls.WaitLegendreCarrier

/-! Spatial Sobolev regularity of the normal and tangential gauge generator. -/

noncomputable section

open MeasureTheory
open scoped ContDiff ENNReal

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

/-- The gauge generator has square-integrable spatial jets in all four
canonical slots. Its scalar momentum is a divergence of an (L^2)
spatial current, so it also defines a homogeneous (H^{-1}) functional. -/
theorem gaugeGenerator_spatialJets {c : Constants} {z : QG.Geometry.Fields}
    {p : Potentials} {m : Function3} {Y : Vector3}
    (H : HamiltonianRateJetBounds (z.metric c p) (z.momentum c p) m Y z.pi
      (partialD z.phi)) :
    (∀ i j, SpatialLpJets 2 3 (fun x => (generator c z p m Y x).metric i j)) ∧
    (∀ i j, SpatialLpJets 2 2 (fun x => (generator c z p m Y x).momentum i j)) ∧
    SpatialLpJets 2 2 (fun x => (generator c z p m Y x).phi) ∧
    SpatialLpJets 2 1 (fun x => (generator c z p m Y x).pi) ∧
    ∀ i, SpatialLpJets 2 2 (scalarFlow (z.metric c p) z m Y i) := by
  obtain ⟨hMetric,hMom⟩ := hamiltonianRateJets c z p m Y H
  obtain ⟨ε,hε,hdet⟩ := H.determinant
  obtain ⟨hInv,hVol,hVolInv⟩ := metricCoefficientJets
    (fun i j => (H.metric i j).lower (t := 2) (by decide)) hε hdet
  have hFlow (i : Axis) : SpatialLpJets 2 2 (scalarFlow (z.metric c p) z m Y i) := by
    change SpatialLpJets 2 2 (fun x => m x *
      (∑ j, (Real.sqrt (z.metric c p x).det * (z.metric c p x)⁻¹ i j) * partialD z.phi j x) +
      Y i x * z.pi x)
    exact ((H.lapse.lower (by decide)).mulLeft (SpatialLpJets.sum _ fun j _ =>
      (hVol.mulLeft (hInv i j)).mulLeft (H.scalarGradient j))).add
      ((H.shift i).lower (by decide) |>.mulLeft H.scalarMomentum)
  refine ⟨hMetric,hMom,?_,?_,hFlow⟩
  · simp only [generator, div_eq_mul_inv]
    exact ((H.lapse.lower (by decide)).mulLeft (H.scalarMomentum.mulRight hVolInv)).add
      (SpatialLpJets.sum _ fun j _ => ((H.shift j).lower (by decide)).mulLeft (H.scalarGradient j))
  · simp only [generator, divergence]
    exact SpatialLpJets.sum _ fun j _ => (hFlow j).diff j

/-- Replacing the lapse and shift of a stationary rate jet by any auxiliary
variation with a smooth translation orbit preserves the spatial jet
hypotheses needed for the Hamiltonian generator. -/
theorem gaugeRateJetBounds_of_translation {h P : Metric3} {N w : Function3}
    {V a : Vector3} (H : HamiltonianRateJetBounds h P N V w a) {b : Auxiliary 2}
    (hb : ContDiff ℝ ∞ (fun x : Space3 => auxShift x b)) :
    HamiltonianRateJetBounds h P (realizeAux b).2.1 (realizeAux b).2.2 w a := by
  exact { H with
    lapse := (spatialJets_realizeAux_of_translation hb (true, none)).1 3
    lapseSecond := fun i j => ((spatialJets_realizeAux_of_translation hb (true, none)).2 j 3).diff i
    shift := fun i => (spatialJets_realizeAux_of_translation hb (true, some i)).1 3
    shiftGradient := fun i j => (spatialJets_realizeAux_of_translation hb (true, some i)).2 j 3 }

end QG.Scalar.Fields
