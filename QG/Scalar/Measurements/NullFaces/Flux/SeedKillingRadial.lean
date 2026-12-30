import QG.Scalar.Measurements.NullFaces.Flux.SeedKillingRadialCoordinates
import QG.Scalar.Measurements.NullFaces.Charts.SeedRawRegularFields
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-! Equatorial spatial rigidity on the original signed seed diamond. -/

noncomputable section

open Bornology Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff RealInnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.BH.FractionSymbol
open PilotGrazingNewtonMargin (rimSeed_adm_dateParity)
open NativePilotAdmission (grazingUnitRadius grazingUnitRadius_norm grazingUnitRadius_scale)
open private seedRaw_regularDate from QG.Scalar.Measurements.NullFaces.Charts.SeedRawRegularFields

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {b : ℝ} {χ : Test} {θ : Param}

/-- A smooth Killing field on the exterior part of the equator of the
physical seed diamond, with spatial component tending to zero at
spatial infinity, has zero spatial component on that exterior. -/
theorem seedDiamond_spatialKilling_zero (D : QG.Canonical.Null.Diamond e b z)
    (hχ : Completion χ) (hz : Seed c χ θ z) {a : ℝ} (ha : 0 < a) {X : Four → Four}
    (hX : ContDiffOn ℝ ∞ X (Prod.fst ⁻¹' D.slab))
    (hDecay : Tendsto (fun y => (X (0,y)).2) (cobounded Space3) (𝓝 0))
    (hLie : ∀ y, a < ‖y‖ → lie D.g X (0,y) = 0) :
    ∀ y, a < ‖y‖ → (X (0,y)).2 = 0 := by
  have hReg (t : ℝ) (ht : t ∈ D.slab) : QG.Canonical.Regular e [(z,t)] :=
    D.regular.2.2.2.2.2.2.2 t ht
  have hSlab : (0 : ℝ) ∈ D.slab :=
    D.regular.2.1 ⟨D.regular.2.2.1.le,D.regular.2.2.2.1.le⟩
  let w (t : ℝ) := QG.Canonical.segment e [(z,0)] 0 t
  let u := (e.lift (w 0)).1.1
  let L (r : ℝ) := 1 + u (radialPoint r)
  have hRestart : QG.Canonical.restart e [(z,0)] 0 = energyData c z := by
    simp [QG.Canonical.restart, QG.Canonical.follow]
  have hFlow (t : ℝ) : w t = e.flow (energyData c z) t := by
    unfold w QG.Canonical.segment
    rw [hRestart]
  have hParity (t : ℝ) (ht : t ∈ D.slab) :
      spatialMetric c (w (-t)) (e.lift (w (-t))) = spatialMetric c (w t) (e.lift (w t)) ∧
        (e.lift (w (-t))).2.2 = -(e.lift (w t)).2.2 := by
    obtain ⟨d,hd,_,hSize,hTime⟩ := seedRaw_regularDate (hReg t ht)
    rw [hRestart] at hSize
    have h := rimSeed_adm_dateParity e hz hd hSize hTime
    simpa only [hFlow] using (And.intro h.1 h.2.2)
  obtain ⟨d,hd,hSmooth,hSize,hTime⟩ := seedRaw_regularDate (hReg 0 hSlab)
  obtain ⟨hBall,hSmooth₀,_⟩ := (e.evolution _ d hSmooth hSize hd).1.2 0 (abs_le.mp hTime)
  have hStationary := (e.constrained (w 0) hBall hSmooth₀).1
  have hAux := hStationary.regular u (by simp [u,auxFields])
  have hProfile : Differentiable ℝ L := by
    intro r
    have hu := (hAux.1 1).differentiable_one
    have hAxis : DifferentiableAt ℝ radialPoint r := differentiableAt_id.smul_const _
    exact ((hu (radialPoint r)).comp r hAxis).const_add 1
  let U : ZeroAtInftyContinuousMap Space3 ℝ :=
    ⟨⟨u,(hAux.1 1).continuous⟩, by simpa only [← Metric.cobounded_eq_cocompact] using hAux.2.1⟩
  obtain ⟨M,hM⟩ := U.isBounded_range.bddAbove
  have hBound (r : ℝ) : L r ≤ 1 + M := by
    change 1 + U (radialPoint r) ≤ 1 + M
    linarith [hM (mem_range_self (radialPoint r))]
  obtain ⟨hTT,hRad,_,_⟩ := (facePast_sphericalSlice_of_regular hχ hz (hReg 0 hSlab)).1
  have hBlock (y : Space3) : spatialMetric c (w 0) (e.lift (w 0)) y =
      (1 + u y) • (1 : Mat3) := by
    ext i j
    have hTT' : position (w 0) (tt i j) y = 0 := hTT i j y
    simp [spatialMetric, u, hTT', kr, Matrix.one_apply]
  have hPos (r : ℝ) : 0 < L r := by
    have h := (hStationary.margins (radialPoint r)).1
    rw [hBlock] at h
    simpa [L] using h.diag_pos (i := (0 : Axis))
  have hRadial (y : Space3) (hy : 0 < ‖y‖) : u y = u (radialPoint ‖y‖) := by
    let n := grazingUnitRadius y
    have hy₀ := norm_pos_iff.mp hy
    have hn : ‖n‖ = 1 := grazingUnitRadius_norm hy₀
    let R := (ℝ ∙ (axis 0 - n))ᗮ.reflection
    have hR : R (axis 0) = n := Submodule.reflection_sub (by simp [axis, hn])
    have hRy : R (radialPoint ‖y‖) = y := by
      rw [radialPoint, map_smul, hR]
      exact grazingUnitRadius_scale hy₀
    simpa only [hRy] using hRad R (radialPoint ‖y‖)
  have hRead (t : ℝ) (y : Space3) (i j : Axis) :
      D.g (t,y) i.succ j.succ = spatialMetric c (w t) (e.lift (w t)) y i j := rfl
  have hSpatial (y : Space3) (hy : a < ‖y‖) (i j : Axis) :
      D.g (0,y) i.succ j.succ = L ‖y‖ * kr i j := by
    rw [hRead, hBlock, hRadial y (ha.trans hy)]
    simp [L, Matrix.one_apply, kr]
  have hZeroShift (i : Axis) (y : Space3) : (e.lift (w 0)).2.2 i y = 0 := by
    have h := (hParity 0 hSlab).2
    rw [neg_zero] at h
    have h' := congrFun (congrFun h i) y
    simp only [Pi.neg_apply] at h'
    linarith
  have hShift (y : Space3) (i : Axis) :
      D.g (0,y) 0 i.succ = 0 ∧ D.g (0,y) i.succ 0 = 0 := by
    change liftMetric c (w 0) (e.lift (w 0)) y 0 i.succ = 0 ∧
      liftMetric c (w 0) (e.lift (w 0)) y i.succ 0 = 0
    simp [liftMetric, assemble, hZeroShift]
  have hOpen : IsOpen (Prod.fst ⁻¹' D.slab : Set Four) := D.regular.1.preimage continuous_fst
  have hXAt (y : Space3) : DifferentiableAt ℝ X (0,y) :=
    (hX.contDiffAt (hOpen.mem_nhds hSlab)).differentiableAt (by simp)
  have hMetric := (seedRaw_regularFields hχ hz hReg).2.2.2.2.1
  have hGAt (y : Space3) (i j : Axis) :
      DifferentiableAt ℝ (fun q => D.g q i.succ j.succ) (0,y) := by
    have hNear := (D.regular.1.prod isOpen_univ).mem_nhds
      (show (0,y) ∈ D.slab ×ˢ (univ : Set Space3) from ⟨hSlab, mem_univ _⟩)
    exact ((hMetric i.succ j.succ).contDiffAt hNear).differentiableAt (by simp)
  have hTimeRow (y : Space3) (i j : Axis) :
      d4 (fun q => D.g q i.succ j.succ) 0 (0,y) = 0 := by
    let f (t : ℝ) := D.g (t,y) i.succ j.succ
    have hEven : (fun t => f (-t)) =ᶠ[𝓝 0] f := by
      filter_upwards [D.regular.1.mem_nhds hSlab] with t ht
      simpa only [f, hRead] using congrArg (fun h : Metric3 => h y i j) (hParity t ht).1
    have hEvenD := hEven.deriv_eq
    rw [deriv_comp_neg f 0, neg_zero] at hEvenD
    have hLine : HasDerivAt (fun t : ℝ => (t,y)) (1,0) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 y)
    have hLineD := ((hGAt y i j).hasFDerivAt.comp_hasDerivAt 0 hLine).deriv
    change deriv f 0 = d4 (fun q => D.g q i.succ j.succ) 0 (0,y) at hLineD
    rw [← hLineD]
    linarith
  have hEq := seedSpatialKilling_of_lie ha (L := L)
    (fun r _ => hProfile r) (fun y _ => hXAt y) (fun y _ => hGAt y)
    hSpatial hShift (fun y _ => hTimeRow y) hLie
  have hY (y : Space3) : DifferentiableAt ℝ (fun y => (X (0,y)).2) y :=
    ((hXAt y).comp y (ContinuousLinearMap.inr ℝ ℝ Space3).differentiableAt).snd
  exact seedKillingSpatial_zero ha (fun r _ => hProfile r) (fun r _ => hPos r)
    (fun r _ => hBound r) (fun y _ => hY y) hDecay hEq

end QG.Scalar.Measurements.Stations
