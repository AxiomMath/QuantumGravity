import QG.Scalar.Geometry.MassVariation.MixedSelectedRayJets
import QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearGraph
import QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierTail

/-! Compact-date parameter derivative bounds for the exact selected action. -/

noncomputable section

open Set Metric ContinuousLinearMap
open scoped ContDiff
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 140000
set_option backward.isDefEq.respectTransparency false

open private regularEnergyLowerAuxiliary regularEnergyLowerAuxiliary_affine
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearGraph
open private coordinates_values from QG.Scalar.Geometry.MassVariation.MassRayWeakHessianPairing

private def mixedPhaseLower : Phase →L[ℝ] Phase :=
  scaleBase ∘L scaleBase ∘L scaleBase ∘L scaleBase

private theorem mixedPhaseLower_coordinates {w : Amp} (hw : SmoothEnergy w) :
    mixedPhaseLower (coordinates 6 w) = coordinates 2 w := by
  change scaleBase (scaleBase (scaleBase (scaleBase (coordinates 6 w)))) = coordinates 2 w
  rw [← coordinates_lower (hw 6), ← coordinates_lower (hw 5),
    ← coordinates_lower (hw 4), ← coordinates_lower (hw 3)]

/-- For compact entrance dates and all smooth directions of order-six
norm at most one, the original stationary ADM action has uniformly
bounded derivatives through order three on a common signed interval. -/
theorem continuation_selected_mixed_action_uniformJets
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ r > (0 : ℝ), UniformFrechetBounds 3 (ball (0 : ℝ) r)
      (fun (i : K × MixedUnitDirection) s =>
        let Y := A.y i.1 + s • i.2.val
        Energy.action units Y 0 (A.solve i.1 Y)) := by
  classical
  obtain ⟨ρ,hρ,m,M,hm,hM,hDet⟩ := continuationCentre_phaseSixStrongResidual_on_compact A hK 0
  obtain ⟨r,hr,ray,hRay,hSelect⟩ := continuation_selected_mixed_ray_uniformJets A hK hρ
  obtain ⟨F,hF,hFB,hAction⟩ := phaseAction_uniform_on_det_range units hm hM 3
  obtain ⟨C,hC,hCen⟩ := continuation_centre_auxiliary_dirichletValue_on_compact A hK
  obtain ⟨D,hD,hFree⟩ := continuation_compact_xNorm_bound A hK 2
  choose U hU hRep using fun (t : K) => hCen t t.2
  let lower : StrongPhaseSixParameter →L[ℝ] FieldInput :=
    (mixedPhaseLower ∘L ContinuousLinearMap.fst ℝ Phase (AuxiliarySlot → ScalarCompletion 6)).prod
      (regularEnergyLowerAuxiliary ∘L ContinuousLinearMap.snd ℝ Phase (AuxiliarySlot → ScalarCompletion 6))
  let base (i : K × MixedUnitDirection) : FieldInput :=
    (coordinates 2 (A.y i.1), regularEnergyLowerAuxiliary (U i.1))
  let input (i : K × MixedUnitDirection) (s : ℝ) := base i + lower (ray i s)
  let H := max D (‖regularEnergyLowerAuxiliary‖*C)
  have hH : 0 ≤ H := hD.trans (le_max_left _ _)
  have hBase (i : K × MixedUnitDirection) : ‖base i‖ ≤ H := by
    rw [show base i = (coordinates 2 (A.y i.1),regularEnergyLowerAuxiliary (U i.1)) from rfl,
      Prod.norm_def,max_le_iff]
    exact ⟨(coordinates_norm_le_xNorm ((A.lift i.1).2.1 2)).trans
      ((hFree i.1 i.1.2).trans (le_max_left _ _)),
      (regularEnergyLowerAuxiliary.le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left (hU i.1) (norm_nonneg _)).trans (le_max_right _ _))⟩
  have hConst : UniformFrechetBounds 3 (ball (0 : ℝ) r) (fun i _ => base i) := by
    simpa only [zero_apply, add_zero] using
      UniformFrechetBounds.affine (n := 3) (r := r) hH base hBase (0 : ℝ →L[ℝ] FieldInput)
  have hInput : UniformFrechetBounds 3 (ball (0 : ℝ) r) input :=
    hConst.add (hRay.clm isOpen_ball.uniqueDiffOn lower) isOpen_ball.uniqueDiffOn
  obtain ⟨B,hB,hInputB⟩ := hInput.bounds
  let V := ball (0 : FieldInput) (B+1)
  have hMap (i : K × MixedUnitDirection) : MapsTo (input i) (ball (0 : ℝ) r) V := by
    intro s hs
    have hh := hInputB i s hs 0 zero_le
    rw [norm_iteratedFDerivWithin_zero] at hh
    rw [mem_ball,dist_zero_right]
    exact hh.trans_lt (lt_add_one _)
  obtain ⟨E,hE,hEB⟩ := (hFB (B+1)).bounds
  have hComp := hInput.comp (hF.contDiffOn (s := V)) isOpen_ball.uniqueDiffOn
    isOpen_ball.uniqueDiffOn hMap hE (fun i s hs k hk => hEB () _ (hMap i hs) k hk)
  let exactAction (i : K × MixedUnitDirection) (s : ℝ) :=
    let Y := A.y i.1 + s • i.2.val
    Energy.action units Y 0 (A.solve i.1 Y)
  have hExact (i : K × MixedUnitDirection) : EqOn (F ∘ input i) (exactAction i) (ball (0 : ℝ) r) := by
    intro s hs
    obtain ⟨hNear,hFreeRay,hSelectRay,hStat⟩ := hSelect i s hs
    let Y := A.y i.1 + s • i.2.val
    let p := regularEnergyLowerAuxiliary (U i.1 + (ray i s).2)
    have hy : SmoothEnergy (A.y i.1) := (A.lift i.1).2.1
    have hw : SmoothEnergy i.2.val := i.2.prop.1
    have hY : SmoothEnergy Y := fun n => x_add (hy n) (x_smul s (hw n))
    have hCoord : coordinates 6 (A.y i.1) + (ray i s).1 = coordinates 6 Y := by
      rw [hFreeRay,coordinates_add (hy 6) (x_smul s (hw 6)),coordinates_smul s (hw 6)]
    have hInputEq : input i s = (coordinates 2 Y,p) := by
      change (coordinates 2 (A.y i.1) + mixedPhaseLower (ray i s).1,
        regularEnergyLowerAuxiliary (U i.1) + regularEnergyLowerAuxiliary (ray i s).2) = _
      rw [hFreeRay, map_smul, mixedPhaseLower_coordinates hw, ← map_add,
        coordinates_add (hy 2) (x_smul s (hw 2)),coordinates_smul s (hw 2)]
    have hp : realizeAux p = phaseSixAuxiliary (A.a i.1) (ray i s) := by
      exact regularEnergyLowerAuxiliary_affine (U i.1) (ray i s).2 (ray i s).1 (hRep i.1)
    have hp' : realizeAux p = A.solve i.1 Y := hp.trans hSelectRay
    have hBand (x : Space3) :
        m ≤ (fieldValues units (coordinates 2 Y,p) x).metric.det ∧
          (fieldValues units (coordinates 2 Y,p) x).metric.det ≤ M := by
      rw [fieldValues_eq_baseDensityValues units hY, hp]
      have h := (hDet i.1 i.1.2).1 _ hNear x
      dsimp only at h
      rwa [phaseSixCompletedValue_eq hy hY (continuation_centre_value_spatialJetMemLp A i.1)
        hCoord x, coordinates_values] at h
    rw [Function.comp_apply,hInputEq]
    have hReg : Energy.RegularPoint units Y (realizeAux p) := by
      rw [hp']
      exact Energy.regularPoint_of_stationary hStat hY
    have hFinite : Energy.finite units Y 0 (realizeAux p) := by
      rw [hp']
      exact hStat.defined
    rw [hAction Y p hY hReg hFinite hBand, hp']
  refine ⟨r,hr,⟨fun i => (hComp.smooth i).congr (fun s hs => (hExact i hs).symm),?_⟩⟩
  obtain ⟨C',hC',h'⟩ := hComp.bounds
  refine ⟨C',hC',fun i s hs k hk => ?_⟩
  rw [← iteratedFDerivWithin_congr (hExact i) hs k]
  exact h' i s hs k hk

end QG.Scalar.Geometry.Dirichlet
