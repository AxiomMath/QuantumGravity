import QG.Scalar.Geometry.MassVariation.MixedCompactGraph
import QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearGraph
import QG.Scalar.Geometry.Flow.ScaleLimit
import QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
import QG.Scalar.Geometry.MassVariation.MassRayScale

/-! A completed action germ for the selected solve and the scale-slope
identity from the exact stationary dilation. -/

noncomputable section
open Filter Metric Set ContinuousLinearMap
open scoped ContDiff Topology NNReal
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.Calibration QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 140000
set_option backward.isDefEq.respectTransparency false

open private regularEnergyLowerAuxiliary regularEnergyLowerAuxiliary_affine
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearGraph
open private coordinates_values from QG.Scalar.Geometry.MassVariation.MassRayWeakHessianPairing
open private toEnergy_real_smul from QG.Scalar.Geometry.MassVariation.MassRayScale

private def lowerSixPhase : Phase →L[ℝ] Phase :=
  scaleBase ∘L scaleBase ∘L scaleBase ∘L scaleBase

private theorem lowerSixPhase_coordinates {y : Amp} (hy : SmoothEnergy y) :
    lowerSixPhase (coordinates 6 y) = coordinates 2 y := by
  change scaleBase (scaleBase (scaleBase (scaleBase (coordinates 6 y)))) = coordinates 2 y
  rw [← coordinates_lower (hy 6), ← coordinates_lower (hy 5),
    ← coordinates_lower (hy 4), ← coordinates_lower (hy 3)]

/-- The completed action at one entrance is smooth through order three
in the order-six increment. It evaluates the literal selected action
at every sufficiently close smooth free endpoint. -/
theorem continuation_selected_action_chart_germ_C3
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (a : ℝ) :
    ∃ r > (0 : ℝ), ∃ F : Phase → ℝ, ContDiffAt ℝ 3 F 0 ∧
      ∀ Y : Amp, SmoothEnergy Y → xNorm 6 (Y - A.y a) < r →
        F (coordinates 6 Y - coordinates 6 (A.y a)) = Energy.action units Y 0 (A.solve a Y) := by
  let t : ({a} : Set ℝ) := ⟨a,by simp⟩
  have hK : IsCompact ({a} : Set ℝ) := isCompact_singleton
  obtain ⟨e,he,L,hGraph⟩ := continuation_selected_mixed_compact A hK 3
  obtain ⟨ρ,hρ,m,M,hm,hM,hDet⟩ := continuationCentre_phaseSixStrongResidual_on_compact A hK 0
  obtain ⟨_,_,hCentre⟩ := continuation_centre_auxiliary_dirichletValue_on_compact A hK
  obtain ⟨U,_,hU⟩ := hCentre a t.2
  obtain ⟨Z,_,hZ,_,_,hSelect⟩ := hGraph t
  obtain ⟨F,hF,hAction⟩ := phaseAction_smooth_on_det_range units hm hM 3
  let Q (u : Phase) : FieldInput :=
    (coordinates 2 (A.y a) + lowerSixPhase u,regularEnergyLowerAuxiliary (U+Z u))
  let r := min e (ρ/((L : ℝ)+1))
  have hL : 0 < (L : ℝ)+1 := by positivity
  have hr : 0 < r := lt_min he (div_pos hρ hL)
  have hQ : ContDiffAt ℝ 3 Q 0 := by
    refine (contDiffAt_const.add lowerSixPhase.contDiff.contDiffAt).prodMk ?_
    exact regularEnergyLowerAuxiliary.contDiff.contDiffAt.comp 0
      (contDiffAt_const.add (hZ.contDiffAt (ball_mem_nhds 0 he)))
  refine ⟨r,hr,F ∘ Q,hF.contDiffAt.comp 0 hQ,?_⟩
  intro Y hY hNear
  let u := coordinates 6 Y - coordinates 6 (A.y a)
  let z : StrongPhaseSixParameter := (u,Z u)
  let p := regularEnergyLowerAuxiliary (U+Z u)
  have hy : SmoothEnergy (A.y a) := (A.lift a).2.1
  obtain ⟨hEq,hStat,hBound⟩ := hSelect Y hY (hNear.trans_le (min_le_left _ _))
  have hu : ‖u‖ ≤ xNorm 6 (Y - A.y a) := by
    change ‖coordinates 6 Y - coordinates 6 (A.y a)‖ ≤ _
    rw [← coordinates_sub (hY 6) (hy 6)]
    exact coordinates_norm_le_xNorm (x_sub (hY 6) (hy 6))
  have hNear' : z ∈ ball (0 : StrongPhaseSixParameter) ρ := by
    rw [mem_ball,dist_zero_right,show ‖z‖ = max ‖u‖ ‖Z u‖ from rfl,max_lt_iff]
    have hBound' : ((L : ℝ)+1)*xNorm 6 (Y-A.y a) < ρ := by
      rw [mul_comm]
      exact (lt_div_iff₀ hL).mp (hNear.trans_le (min_le_right _ _))
    have hX := xNorm_nonneg 6 (Y-A.y a)
    exact ⟨hu.trans_lt ((le_mul_of_one_le_left hX (by linarith [L.coe_nonneg])).trans_lt hBound'),
      hBound.trans_lt ((mul_le_mul_of_nonneg_right (by linarith : (L : ℝ) ≤ (L : ℝ)+1) hX).trans_lt hBound')⟩
  have hCoord : coordinates 6 (A.y a)+z.1 = coordinates 6 Y := by
    change _ + (coordinates 6 Y-coordinates 6 (A.y a)) = _
    abel
  have hp : realizeAux p = phaseSixAuxiliary (A.a a) z :=
    regularEnergyLowerAuxiliary_affine U (Z u) u hU
  have hp' : realizeAux p = A.solve a Y := hp.trans hEq
  have hInput : Q u = (coordinates 2 Y,p) := by
    change (coordinates 2 (A.y a) + lowerSixPhase (coordinates 6 Y - coordinates 6 (A.y a)),p) = _
    rw [map_sub, lowerSixPhase_coordinates hY, lowerSixPhase_coordinates hy]
    congr 1
    abel
  have hBand (x : Space3) :
      m ≤ (fieldValues units (coordinates 2 Y,p) x).metric.det ∧
        (fieldValues units (coordinates 2 Y,p) x).metric.det ≤ M := by
    rw [fieldValues_eq_baseDensityValues units hY, hp]
    have h := (hDet a t.2).1 z hNear' x
    dsimp only at h
    rwa [phaseSixCompletedValue_eq hy hY (continuation_centre_value_spatialJetMemLp A a)
      hCoord x,coordinates_values] at h
  have hReg : Energy.RegularPoint units Y (realizeAux p) := by
    rw [hp']
    exact Energy.regularPoint_of_stationary hStat hY
  have hFin : Energy.finite units Y 0 (realizeAux p) := by
    rw [hp']
    exact hStat.defined
  change F (Q u) = _
  rw [hInput,hAction Y p hY hReg hFin hBand,hp']

/-- The differentiable selected-action germ used for dilation. -/
theorem continuation_selected_action_chart_germ
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (a : ℝ) :
    ∃ r > (0 : ℝ), ∃ F : Phase → ℝ, DifferentiableAt ℝ F 0 ∧
      ∀ Y : Amp, SmoothEnergy Y → xNorm 6 (Y - A.y a) < r →
        F (coordinates 6 Y - coordinates 6 (A.y a)) = Energy.action units Y 0 (A.solve a Y) := by
  obtain ⟨r, hr, F, hF, hEq⟩ := continuation_selected_action_chart_germ_C3 A a
  exact ⟨r, hr, F, hF.differentiableAt (by norm_num), hEq⟩

private theorem dilatedEnergy_one (y : Amp) : dilatedEnergy 1 y = y := by
  funext k i
  simp [dilatedEnergy]

/-- Exact dilation of the selected auxiliary and the order-six physical
orbit tangent identify the base derivative along the literal affine
packet. The signed multiplier may be arbitrary. -/
theorem continuation_selected_massSlope_of_dilationGerm
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (a : ℝ) {v : Amp}
    (M : Branch (A.y a) (A.a a)) (hLift : M.lift = A.solve a)
    (hv : SmoothEnergy (toEnergy units v))
    (hDer : HasDerivAt (fun s => coordinates 6 (dilatedEnergy (1+s) (A.y a)))
      (coordinates 6 (toEnergy units v)) 0)
    (hEq : ∀ᶠ s : ℝ in 𝓝 0,
      A.solve a (dilatedEnergy (1+s) (A.y a)) = dilatedAux (1+s) (A.a a))
    (c : ℝ) :
    HasDerivAt (M.energy ∘ packet (A.y a) (c • v)) (c*M.energy (A.y a)) 0 := by
  obtain ⟨r,hr,F,hF,hFrep⟩ := continuation_selected_action_chart_germ A a
  let y := A.y a
  let w := toEnergy units v
  let Y (s : ℝ) := dilatedEnergy (1+s) y
  let z (s : ℝ) := coordinates 6 (Y s) - coordinates 6 y
  let d := fderiv ℝ F 0 (coordinates 6 w)
  have hy : SmoothEnergy y := (A.lift a).2.1
  have hz₀ : z 0 = 0 := by simp [z,Y,dilatedEnergy_one]
  have hz : HasDerivAt z (coordinates 6 w) 0 := hDer.sub_const _
  have hFz : HasFDerivAt F (fderiv ℝ F 0) (z 0) := by
    rw [hz₀]
    exact hF.hasFDerivAt
  have hComp : HasDerivAt (F ∘ z) d 0 := hFz.comp_hasDerivAt 0 hz
  have hs : ∀ᶠ s : ℝ in 𝓝 0, 1+s ∈ Icc (1/4 : ℝ) 4 := by
    apply (continuous_const.add continuous_id).continuousAt.eventually
    exact Icc_mem_nhds (by norm_num) (by norm_num)
  have hY : ∀ᶠ s in 𝓝 (0 : ℝ), SmoothEnergy (Y s) :=
    hs.mono fun s h n => (dilatedEnergy_X_active h (hy n)).1
  have hNear : ∀ᶠ s in 𝓝 (0 : ℝ), xNorm 6 (Y s-y) < r := by
    have hCoord : Tendsto (fun s => coordinates 6 (Y s)) (𝓝 (0 : ℝ)) (𝓝 (coordinates 6 y)) := by
      have hY₀ : Y 0 = y := by simp [Y, dilatedEnergy_one]
      rw [← hY₀]
      exact hDer.continuousAt
    exact (xNorm_sub_tendsto_of_coordinates (hy 6) (hY.mono (fun s h => h 6)) hCoord).eventually
      (gt_mem_nhds hr)
  have hPhys : HasDerivAt (F ∘ z) (M.energy y) 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).const_add 1).mul_const (M.energy y)
    refine (by simpa only [one_mul] using h : HasDerivAt (fun s => (1+s)*M.energy y) (M.energy y) 0)
      |>.congr_of_eventuallyEq ?_
    filter_upwards [hY,hNear,hEq,hs] with s hYs hNs hEs hSs
    change F (z s) = (1+s)*M.energy y
    rw [hFrep (Y s) hYs hNs, hEs,
      action_dilated ((by norm_num : (0 : ℝ) < 1/4).trans_le hSs.1)]
    rw [Branch.energy, show M.lift y = A.a a from M.base]
  have hd : d = M.energy y := hComp.unique hPhys
  have hp' : HasDerivAt (fun s : ℝ => (s*c) • coordinates 6 w) (c • coordinates 6 w) 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const c).smul_const (coordinates 6 w)
  have hp₀ : (0*c) • coordinates 6 w = 0 := by simp
  have hp : HasDerivAt (F ∘ (fun s : ℝ => (s*c) • coordinates 6 w)) (c*M.energy y) 0 := by
    have hF' : HasFDerivAt F (fderiv ℝ F 0) ((0*c) • coordinates 6 w) := by
      rw [hp₀]
      exact hF.hasFDerivAt
    have H := hF'.comp_hasDerivAt 0 hp'
    simpa only [map_smul,smul_eq_mul,show fderiv ℝ F 0 (coordinates 6 w) = M.energy y from hd] using H
  refine hp.congr_of_eventuallyEq ?_
  have hNear' : ∀ᶠ s : ℝ in 𝓝 0, |s*c| * xNorm 6 w < r := by
    have hC : Continuous (fun s : ℝ => |s*c| * xNorm 6 w) :=
      (continuous_id.mul continuous_const).abs.mul continuous_const
    have hC₀ : ContinuousAt (fun s : ℝ => |s*c| * xNorm 6 w) 0 := hC.continuousAt
    exact hC₀.eventually (by simpa only [zero_mul,abs_zero] using gt_mem_nhds hr)
  filter_upwards [hNear'] with s hs
  have hP : packet y (c • v) s = y + (s*c) • w := by
    rw [packet, toEnergy_real_smul, smul_smul]
  have hPY : SmoothEnergy (y + (s*c) • w) := fun n => x_add (hy n) (x_smul _ (hv n))
  have hPN : xNorm 6 (y + (s*c) • w-y) < r := by
    rw [add_comm y,add_sub_cancel_right,xNorm_smul _ (hv 6)]
    exact hs
  have hCoord : coordinates 6 (y + (s*c) • w) - coordinates 6 y = (s*c) • coordinates 6 w := by
    rw [coordinates_add (hy 6) (x_smul _ (hv 6)),coordinates_smul _ (hv 6),add_sub_cancel_left]
  change M.energy (packet y (c • v) s) = F ((s*c) • coordinates 6 w)
  rw [hP,Branch.energy,hLift,← hFrep _ hPY hPN,hCoord]

end QG.Scalar.Geometry.Dirichlet
