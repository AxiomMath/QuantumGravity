import QG.Geometry.Constraints.SphereIdentities
import QG.Geometry.Constraints.BallDerivatives

/-! The surface formulas on the solved graph can be differentiated before passing to
infinity. This holds on analytic TT families in the completed spaces and on every test
plane. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Geometry
open ScalarModel

set_option synthInstance.maxSize 1024

variable {c : Constants} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace SolutionGerm

variable (S : SolutionGerm c 5) {Z : E → FreeData 5} (ha : AnalyticAt ℝ Z 0)
  (h0 : Z 0 = 0) (ht : ∀ᶠ y in 𝓝 0, (readData (Z y)).IsTT)

include ha h0 ht

theorem adm_derivatives :
    AnalyticFlux (fun r y =>
      surfaceFlux (admVector ((readData (Z y)).metric c (readPotential (S.solve (Z y))))) r /
        c.gamma) (S.energy ∘ Z) := by
  have hd := (Decay.const (-2 / c.gamma)).mul (S.laplace_decay.pullback ha h0)
  apply (hd.ball_derivatives (by decide)).congr
  filter_upwards [ht] with y hy
  simp only [Function.comp_apply, integral_const_mul]
  exact ⟨rfl, fun r hr => (weighted_adm_ball c hy _ hr).symm⟩

theorem momentum_derivatives (i : Axis) :
    AnalyticFlux (fun r y => -2 * surfaceFlux (momentumVector
      ((readData (Z y)).metric c (readPotential (S.solve (Z y))))
      ((readData (Z y)).momentum c (readPotential (S.solve (Z y)))) i) r)
      (fun y => (readData (Z y)).momentum3 i) := by
  have hd := (Decay.const (-1)).mul ((S.bounds.charge_decay c i).pullback ha h0)
  apply (hd.ball_derivatives (by decide)).congr
  have hZ : Tendsto Z (𝓝 0) (𝓝 0) := h0 ▸ ha.continuousAt.tendsto
  obtain ⟨_, _, hb⟩ := S.tt_branch
  filter_upwards [ht, hZ.eventually (S.charge_integral i), hZ.eventually hb] with y hy hi h
  have he := (hi hy).2
  simp only [Function.comp_apply, neg_one_mul, integral_neg, he, neg_neg]
  exact ⟨trivial, fun r hr => (weighted_momentum_ball hy (h hy).2.1 i hr).symm⟩

end SolutionGerm

variable [FiniteDimensional ℝ E] (C : Chart c) (L : E →ₗ[ℝ] Label)

theorem adm_flux_derivatives :
    AnalyticFlux (fun r y => surfaceFlux (admVector (metric c (L y) (C.solve (L y)))) r / c.gamma)
      (C.energy ∘ L) := by
  let Z := includeLabel 5 ∘L L.toContinuousLinearMap
  let S := einsteinGerm c 5
  have ht : ∀ y, (readData (Z y)).IsTT := by
    intro y
    rw [show Z y = includeLabel 5 (L y) from rfl, readData_include]
    exact fields_tt _
  apply (S.adm_derivatives (Z.analyticAt _) (map_zero Z) (.of_forall ht)).congr
  filter_upwards [S.agrees C le_rfl L] with y hy
  change adm c (S.atLabel (L y)) = C.energy (L y) ∧ ∀ r, 0 < r →
    surfaceFlux (admVector ((readData (includeLabel 5 (L y))).metric c (S.atLabel (L y)))) r /
      c.gamma = _
  rw [readData_include, hy]
  exact ⟨rfl, fun _ _ => rfl⟩

theorem momentum_flux_derivatives (i : Axis) :
    AnalyticFlux (fun r y => -2 * surfaceFlux (momentumVector (metric c (L y) (C.solve (L y)))
      (piTensor c (L y) (C.solve (L y))) i) r) (fun y => momentum3 (L y) i) := by
  let Z := includeLabel 5 ∘L L.toContinuousLinearMap
  let S := einsteinGerm c 5
  have ht : ∀ y, (readData (Z y)).IsTT := by
    intro y
    rw [show Z y = includeLabel 5 (L y) from rfl, readData_include]
    exact fields_tt _
  apply (S.momentum_derivatives (Z.analyticAt _) (map_zero Z) (.of_forall ht) i).congr
  filter_upwards [S.agrees C le_rfl L] with y hy
  change (readData (includeLabel 5 (L y))).momentum3 i = momentum3 (L y) i ∧ ∀ r, 0 < r →
    -2 * surfaceFlux (momentumVector
      ((readData (includeLabel 5 (L y))).metric c (S.atLabel (L y)))
      ((readData (includeLabel 5 (L y))).momentum c (S.atLabel (L y))) i) r = _
  rw [readData_include, hy]
  exact ⟨rfl, fun _ _ => rfl⟩

end QG.Geometry
