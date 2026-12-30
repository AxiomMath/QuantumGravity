import QG.Scalar.Integration.Emission.RegisteredResidualDyad
import QG.Scalar.Integration.Emission.RegisteredEmissionGrowth

/-! The true mixed shift and its adjoint have linear sublevel
growth. We project first at fixed depth. The carrier can change
within the same dyad, while the residual cutoff is preserved. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH Canonical
open Canonical.BH.IdleLaw (Live Feed)
open QG.Scalar.Microscopic.PhysicalAdmittedDepths (level level_project space level_range Apart Transport
  mixedLevels mixed_shift_on_admitted)
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs)
open private apply_eq_zero_of_inner from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {barrier : Barrier} {Y : Canonical.BH.System w f J barrier}
    (W : QG.Scalar.Microscopic.PhysicalStationaryOpening.Family Y)
    {feed : ∀ s : Live Y, Feed QG.Scalar.Binding.radiusCalibration (W.table.atKey s)}
    {IZ : Iso x.H x.H}
    (D : ∀ s : Live Y, EmissionSpace.Copies QG.Scalar.Binding.radiusCalibration (W.table.atKey s).initial
      (feed s).bodies.τ (feed s).bodies.C (W.table.atKey s).d (W.table.atKey s).polygonShapes IZ)
    (S : PhysicalSources x) (apart : Apart D) (transport : Transport D)

local notation "M" => mixedLevels D S apart transport

private theorem on_low (hr : 9 ≤ r Y.clock.s.floor)
    {j d : ℕ} {v : x.H.E} {t : ℝ} (hv : v ∈ lowDyad W D d j t)
    {T : Op x.H} (hT : T = (M).shift.toContinuousLinearMap ∨ T = (M).shift.toContinuousLinearMap.adjoint) :
    x.F.energy.P (Iic (t + 5 * c.mass * r j)) (T v) = T v := by
  rcases hT with rfl | rfl
  · change x.F.energy.P _ ((M).shift v) = (M).shift v
    rw [mixed_shift_on_admitted D S apart transport d j (low_mem W D hv)]
    exact low_energy W D (d := d+1) hr (by rw [← low_image]; exact mem_image_of_mem IZ hv)
  · cases d with
    | zero =>
      have h : v ∈ (level D 0 j).range := by
        rw [level_range]
        exact low_mem W D hv
      have hz : (M).shift.toContinuousLinearMap.adjoint v = 0 :=
        (M).adjoint_head (j, true) ⟨v, h⟩
      rw [hz, map_zero]
    | succ d =>
      rw [← low_image] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      have h : (M).shift.toContinuousLinearMap.adjoint ((M).shift u) = u :=
        DFunLike.congr_fun (M).shift.adjoint_comp_self u
      rw [mixed_shift_on_admitted D S apart transport d j (low_mem W D hu)] at h
      rw [h]
      exact low_energy W D hr hu

private theorem shift_cut (hr : 9 ≤ r Y.clock.s.floor)
    {K : ℝ} (band : ∀ d j v, x.F.energy.P
      (Icc (c.mass * r j / 10) (c.mass * (K * r j ^ (5/3:ℝ)))) (level D d j v) = level D d j v)
    {T : Op x.H} (hT : T = (M).shift.toContinuousLinearMap ∨ T = (M).shift.toContinuousLinearMap.adjoint)
    (j d : ℕ) (b : ℝ) (_hb : 1 ≤ b) (v : x.H.E) (hv : x.F.energy.P (Iic (b - 1)) v = v) :
    x.F.energy.P (Iic (51 * b - 1)) ((T - 1 : Op x.H) (level D d j v)) =
      (T - 1 : Op x.H) (level D d j v) := by
  rcases le_or_gt (c.mass * r j / 10) (b - 1) with hj | hj
  · refine fixed_after_projection (x := x) (bounded_projection W D d j hv) ?_
    intro u hu
    refine CutGrowth.widen measurableSet_Iic measurableSet_Iic (Iic_subset_Iic.mpr
      (show b - 1 + 5 * c.mass * r j ≤ 51 * b - 1 by linarith only [hj])) ?_
    rw [sub_apply, one_apply_eq_self, map_sub, on_low W D S apart transport hr hu hT, low_energy W D hr hu]
  · have hz : level D d j v = 0 := by
      apply apply_eq_zero_of_inner (x := x) (level_project D d j).1
      intro u
      exact high_orthogonal (CutGrowth.widen measurableSet_Icc measurableSet_Ioi
        (fun _ he => hj.trans_le he.1) (band d j u)) hv le_rfl
    rw [hz, map_zero, map_zero]

/-- The mixed source estimate needs just the original copy shift,
the actual floor and the already established dyadic band. -/
theorem mixed_growth (E : FactorInputs S) (source : E.source = M)
    (hr : 9 ≤ r Y.clock.s.floor) {K : ℝ}
    (band : ∀ d j v, x.F.energy.P
      (Icc (c.mass * r j / 10) (c.mass * (K * r j ^ (5/3:ℝ))))
      (E.source.level d (j,true) v) = E.source.level d (j,true) v) :
    ShiftGrowth x.F.energy E.source.shift := by
  rw [source] at band
  apply CutGrowth.mixed E
  · unfold CutGrowth.AdmittedCut
    rw [source]
    exact shift_cut W D S apart transport hr band (Or.inl rfl)
  · unfold CutGrowth.AdmittedCut
    rw [source]
    exact shift_cut W D S apart transport hr band (Or.inr rfl)

end QG.Scalar.Integration.RegisteredEmission
