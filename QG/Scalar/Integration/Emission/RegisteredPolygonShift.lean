import QG.Scalar.Integration.Emission.RegisteredPolygonDyad
import QG.Scalar.Integration.Emission.RegisteredEmissionGrowth

/-! Both shift corrections on the admitted levels of the raw polygon
copies have linear energy growth in the original Fock space. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap

namespace QG.Scalar.Integration.RegisteredEmission.PolygonCopies

open ScalarModel ScalarModel.BH
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs)
open QG.Scalar.Microscopic.OpeningOccupiedRestrictions (AdmittedEnclosure)
open private apply_eq_zero_of_inner from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {x : Realized c} {S : PhysicalSources x} {E : FactorInputs S}
    {Y : AdmittedEnclosure E} {C₀ : ℝ} {N : ℕ}
    (D : PolygonCopies Y C₀ N)

private theorem on_low (hN : 9 ≤ r N)
    {j d : ℕ} {v : x.H.E} {t : ℝ} (hv : v ∈ D.lowDyad d j t)
    {T : Op x.H} (hT : T = E.source.shift.toContinuousLinearMap ∨
      T = E.source.shift.toContinuousLinearMap.adjoint) :
    x.F.energy.P (Iic (t + 5 * c.mass * r j)) (T v) = T v := by
  rcases hT with rfl | rfl
  · change x.F.energy.P _ (E.source.shift v) = E.source.shift v
    apply D.low_energy hN (d := d+1)
    rw [← D.low_image]
    exact mem_image_of_mem E.source.shift hv
  · cases d with
    | zero =>
      have hz : E.source.shift.toContinuousLinearMap.adjoint v = 0 :=
        E.source.adjoint_head (j, true) ⟨v, ⟨v, D.low_fixed hv⟩⟩
      rw [hz, map_zero]
    | succ d =>
      rw [← D.low_image] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      have h : E.source.shift.toContinuousLinearMap.adjoint (E.source.shift u) = u :=
        DFunLike.congr_fun E.source.shift.adjoint_comp_self u
      rw [h]
      exact D.low_energy hN hu

include D in
private theorem shift_cut (hN : 9 ≤ r N) {K : ℝ} (depths : AllDepths C₀ K N)
    {T : Op x.H} (hT : T = E.source.shift.toContinuousLinearMap ∨
      T = E.source.shift.toContinuousLinearMap.adjoint) : CutGrowth.AdmittedCut E T := by
  intro j d b _hb v hv
  rcases le_or_gt (c.mass * r j / 10) (b - 1) with hj | hj
  · refine fixed_after_projection (x := x) (D.bounded_projection d j hv) ?_
    intro u hu
    refine CutGrowth.widen measurableSet_Iic measurableSet_Iic (Iic_subset_Iic.mpr
      (show b - 1 + 5 * c.mass * r j ≤ 51 * b - 1 by linarith only [hj])) ?_
    rw [sub_apply, one_apply_eq_self, map_sub, D.on_low hN hu hT, D.low_energy hN hu]
  · have hz : E.source.level d (j,true) v = 0 := by
      apply apply_eq_zero_of_inner (x := x) (E.source.projection d (j,true)).1
      intro u
      exact high_orthogonal (CutGrowth.widen measurableSet_Icc measurableSet_Ioi
        (fun _ he => hj.trans_le he.1) (depths Y D.tuples d j u)) hv le_rfl
    rw [hz, map_zero, map_zero]

include D in
/-- The 51 bound holds for both corrections on every admitted depth
and dyad of the very same unregistered source. -/
theorem shiftCuts (hN : 9 ≤ r N) {K : ℝ} (depths : AllDepths C₀ K N) :
    CutGrowth.AdmittedCut E E.source.shift.toContinuousLinearMap ∧
      CutGrowth.AdmittedCut E E.source.shift.toContinuousLinearMap.adjoint :=
  ⟨D.shift_cut hN depths (Or.inl rfl), D.shift_cut hN depths (Or.inr rfl)⟩

include D in
/-- The admitted tests supply both graph bounds for the complete mixed
shift, with the radial levels supplied by its actual source record. -/
theorem shiftGrowth (hN : 9 ≤ r N) {K : ℝ} (depths : AllDepths C₀ K N) :
    ShiftGrowth x.F.energy E.source.shift := by
  obtain ⟨h, ha⟩ := D.shiftCuts hN depths
  exact CutGrowth.mixed E h ha

end QG.Scalar.Integration.RegisteredEmission.PolygonCopies
