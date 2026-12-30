import QG.Scalar.Fields.Newton.Profiles.NewtonSelectedTrial
import QG.Scalar.Integration.Calibration.RegisteredSelectedChart

/-! Restriction of the registered Einstein trial to the common chart of Theorem 7. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Canonical Scattering

set_option autoImplicit false
set_option maxRecDepth 4096

set_option maxHeartbeats 800000 in
/-- Restricting the radius changes none of the free measurements, stage
polynomials or row decisions of the registered product. -/
theorem newton_chart_trial {c : Constants} {x : Realized c} {s : ℝ}
    (hs : 0 < s) (hr : s ≤ x.Q.cutoff.chart.radius)
    {p : Packets x} {A : CollisionData} {f : Factors x} (R : RadialProduct.Data p A f)
    {b ℓ : ℕ → ℝ} {C₀ : ℝ} (h : HasEinsteinTrial b ℓ C₀ R.upper.fit) :
    HasEinsteinTrial b ℓ C₀ (QG.Scalar.Integration.ChartRestriction.radial x hs hr R).upper.fit := by
  obtain ⟨P,G,T,hT⟩ := h
  let W : EinsteinStages (QG.Scalar.Integration.ChartRestriction.radial x hs hr R).upper.fit.region b ℓ C₀ :=
    { P with words := fun j =>
        { P.words j with physical := fun r hpay => (P.words j).physical r hpay } }
  refine ⟨W,G,?_,?_⟩
  · exact ⟨T.firstCoefficient,T.secondCoefficient,T.rows,T.joint,T.rowJoint,
      T.exhausts,T.decisions,T.energySupport,T.firstChoice,T.secondBudget,T.secondEnergy,
      T.rawAtoms,T.spatial,T.reducesActive,T.outside,T.activeEvent⟩
  · exact hT

set_option maxHeartbeats 800000 in
/-- Keep the controlled stage data on the common restricted calibration chart. -/
theorem newton_controlled_chart_trial {c : Constants} {x : Realized c} {s : ℝ}
    (hs : 0 < s) (hr : s ≤ x.Q.cutoff.chart.radius)
    {p : Packets x} {A : CollisionData} {f : Factors x} (R : RadialProduct.Data p A f)
    {b ℓ : ℕ → ℝ} {C₀ : ℝ} (h : HasControlledEinsteinTrial b ℓ C₀ R.upper.fit) :
    HasControlledEinsteinTrial b ℓ C₀ (QG.Scalar.Integration.ChartRestriction.radial x hs hr R).upper.fit := by
  obtain ⟨P,G,T,hT,hP⟩ := h
  let W : EinsteinStages (QG.Scalar.Integration.ChartRestriction.radial x hs hr R).upper.fit.region b ℓ C₀ :=
    { P with words := fun j =>
        { P.words j with physical := fun r hpay => (P.words j).physical r hpay } }
  refine ⟨W,G,?_,?_,?_⟩
  · exact ⟨T.firstCoefficient,T.secondCoefficient,T.rows,T.joint,T.rowJoint,
      T.exhausts,T.decisions,T.energySupport,T.firstChoice,T.secondBudget,T.secondEnergy,
      T.rawAtoms,T.spatial,T.reducesActive,T.outside,T.activeEvent⟩
  · exact hT
  · intro j
    obtain ⟨hd,hSize,hH,C,hC,hp,hW⟩ := hP j
    exact ⟨hd,hSize,hH,C,hC,hp,hW⟩

end QG.Scalar.Fields
