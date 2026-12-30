import QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentInitialCut
import QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
import QG.Scalar.Integration.Placement.RegisteredRadialGraph

/-! Graph transport through the exact spectral return to the late inverse. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Witness QG.Approximation QG.Spectral QG.Scalar.Integration
open private energyMap_wait from QG.Scalar.Fields.Returns.Closing.RareReturnWord

variable {c : Constants} {x : Realized c} {f : Factors x}

/-- The inverse spectral identification traverses the inverse radial map
and then the forward particle map. The particle inverse at the start of
the initial inverse therefore cancels on this literal field input. -/
theorem response_assigned_wait_return_particle_cancel
    (h : Assigned x f) (t : ℝ) (v : x.H.E) :
    f.particle.symm (x.energyMap.symm (x.F.free t v)) = f.radial.symm (x.F.free t v) := by
  rw [h.1, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.symm_apply_apply]

/-- The free phase and the surviving radial and regular inverses pay the
same source order on the actual column entering inverse placement. -/
theorem response_assigned_wait_return_preGraph (h : Assigned x f) {q : ℝ}
    (hRadial : PowerOrderOn x.F.energy f.radial.symm univ q q)
    (hRegular : PowerOrderOn x.F.energy f.regular.symm univ q q) :
    ∃ C ≥ (0 : ℝ), ∀ (t : ℝ) (v y : x.H.E), Graph (x.F.energy.power q) v y →
      x.F.energy.graphBound q
        (f.regular.symm (f.particle.symm (x.energyMap.symm (x.F.free t v)))) (C * ‖y‖) := by
  obtain ⟨R, hR, radial⟩ := hRadial
  obtain ⟨C, hC, regular⟩ := hRegular
  refine ⟨C * R, mul_nonneg hC hR, fun t v y hy => ?_⟩
  obtain ⟨hy', hNorm⟩ := response_free_energyGraph (x := x) q t hy
  obtain ⟨z, hz, hzn⟩ := radial _ (mem_univ _) _ hy'
  obtain ⟨w, hw, hwn⟩ := regular _ (mem_univ _) _ hz
  rw [response_assigned_wait_return_particle_cancel h, mul_assoc]
  refine ⟨w, hw, hwn.trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  rwa [hNorm] at hzn

/-- A mixed graph estimate for the literal late inverse gives the two
graphs on the exact signed spectral return, uniformly over all dates. -/
theorem response_assigned_wait_return_mixed_of_inverse
    (S : Sectors x.H) (h : Assigned x f)
    (hRadial : PowerOrderOn x.F.energy f.radial.symm univ (23/15) (23/15))
    (hRegular : PowerOrderOn x.F.energy f.regular.symm univ (23/15) (23/15))
    {K : ℝ} (hK : 0 ≤ K)
    (hInverse : ∀ (v y : x.H.E),
      let pre := f.regular.symm (f.particle.symm v)
      let u := f.binding.symm (f.placement.symm pre)
      let out := f.emission.symm (f.occupied.symm (f.clockRotation u))
      Graph (x.F.energy.power (23/15)) pre y →
      ∃ z m, Graph ((S.fock c.hbar).energy.power (1/2)) out z ∧
        ResponseMomentGraph S 2 out m ∧ ‖z‖ + ‖m‖ ≤ K * ‖y‖) :
    ∃ C ≥ (0 : ℝ), ∀ (t : ℝ) (v y : x.H.E), Graph (x.F.energy.power (23/15)) v y →
      let out := x.J.symm (x.wait t (x.energyMap.symm v))
      ∃ z m, Graph ((S.fock c.hbar).energy.power (1/2)) out z ∧
        ResponseMomentGraph S 2 out m ∧ ‖z‖ + ‖m‖ ≤ C * ‖y‖ := by
  obtain ⟨C, hC, hPrefix⟩ := response_assigned_wait_return_preGraph h hRadial hRegular
  refine ⟨K * C, mul_nonneg hK hC, fun t v y hy => ?_⟩
  let u := x.energyMap.symm (x.F.free t v)
  have he : x.wait t (x.energyMap.symm v) = u := by
    apply x.energyMap.injective
    rw [energyMap_wait, LinearIsometryEquiv.apply_symm_apply]
    exact (x.energyMap.apply_symm_apply (x.F.free t v)).symm
  dsimp only
  rw [he]
  obtain ⟨w, hw, hNorm⟩ := hPrefix t v y hy
  obtain ⟨z, m, hz, hm, hMixed⟩ := hInverse u w hw
  rw [response_assigned_initial_cut_eq h]
  refine ⟨z, m, hz, hm, hMixed.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hNorm hK

set_option maxHeartbeats 1500000 in
/-- At a registered cut the installed radial end bounds and the
inverse regular order give the exact physical signed wait estimate
from the mixed initial inverse. -/
theorem response_registered_wait_return_of_inverse
    {F : FactorFamily (elementaryBoundary c)} {axes : WeightedAxes} {a : ℕ → ℕ}
    (p : CutPlan F.finalLaws axes a) (o : OperatingData completedHilbert)
    {packets : Packets (finalCut F p o)} {collisionData : CollisionData}
    (R : QG.Canonical.RadialProduct.Data packets collisionData (registeredFactors F p o))
    {out : Bool} (hEnd : R.EndGraphBounds out)
    (hRegular : PowerOrderOn (elementaryBoundary c).boundary.fock.energy F.regular.map.symm univ
      (23/15) (23/15)) {K : ℝ} (hK : 0 ≤ K)
    (hInverse : ∀ (v y : completedHilbert.E),
      let f := registeredFactors F p o
      let pre := f.regular.symm (f.particle.symm v)
      let u := f.binding.symm (f.placement.symm pre)
      let out := f.emission.symm (f.occupied.symm (f.clockRotation u))
      Graph ((finalCut F p o).F.energy.power (23/15)) pre y →
      ∃ z m, Graph ((completedSectors.fock c.hbar).energy.power (1/2)) out z ∧
        ResponseMomentGraph completedSectors 2 out m ∧ ‖z‖ + ‖m‖ ≤ K * ‖y‖) :
    ∃ B ≥ (0 : ℝ), ∀ (t : ℝ) (v y : completedHilbert.E),
      let x := finalCut F p o
      Graph (x.F.energy.power (23/15)) v y →
      let u := x.J.symm (x.wait t (x.energyMap.symm v))
      ∃ z m, Graph ((completedSectors.fock c.hbar).energy.power (1/2)) u z ∧
        ResponseMomentGraph completedSectors 2 u m ∧ ‖z‖ + ‖m‖ ≤ B * ‖y‖ := by
  let x := finalCut F p o
  let f := registeredFactors F p o
  have hAssigned : Assigned x f := (F.finalLaws.registeredAssignment p o f rfl rfl).1.2.2
  have hRadial : PowerOrderOn x.F.energy f.radial.symm univ (23/15) (23/15) :=
    (registeredRadialProduct_power F p o R hEnd (show (0 : ℝ) ≤ 23/15 by norm_num)).2
  have hRegular' : PowerOrderOn x.F.energy f.regular.symm univ (23/15) (23/15) := hRegular
  exact response_assigned_wait_return_mixed_of_inverse (x := x) (f := f)
    completedSectors hAssigned hRadial hRegular' hK hInverse

/-- A bounded spectral column supplies the required source graph at its
actual ceiling. A larger raised ceiling is charged at that ceiling. -/
theorem response_wait_return_source_graph_of_cap {R : ℝ} (hR : 0 ≤ R)
    {v : x.H.E} (hv : boundedEnergy x R v) :
    x.F.energy.graphBound (23/15) v ((1 + R) ^ (23/15 : ℝ) * ‖v‖) := by
  let E := x.F.energy
  have hLaw : ∀ᵐ e ∂E.law v, e ∈ Iic R := by
    change E.P (Iic R) v = v at hv
    rw [← hv, projLaw E measurableSet_Iic]
    exact ae_restrict_mem measurableSet_Iic
  refine graphOfDomination (powerMeas (23/15)) bbOne.1 (graphOne E v) (by positivity) ?_
  filter_upwards [positiveAE (freeOrbit x.F c.quantum).positive v, hLaw] with e he heR
  have heR' : e ≤ R := heR
  simp only [powerSymbol, Complex.norm_real, Pi.one_apply, norm_one, mul_one,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + e) _)]
  exact Real.rpow_le_rpow (by positivity) (add_le_add_right heR' 1) (by norm_num)

end QG.Scalar.Fields
