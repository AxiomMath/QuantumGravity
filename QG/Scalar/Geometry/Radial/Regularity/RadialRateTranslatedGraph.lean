import QG.Scalar.Geometry.Radial.Regularity.RadialRateFrozenGraph
import QG.Scalar.Geometry.Flow.JointFields
import QG.Scalar.Geometry.MassVariation.MassRayTranslationRecovery
import QG.Scalar.Geometry.MassVariation.MassRayTranslatedEntranceResidual
import QG.Scalar.Geometry.MassVariation.MassRayEntrancePhysicalGerm

/-! Spatial covariance of the common order-six stationary chart. -/

noncomputable section

open Filter Metric Set
open scoped ContDiff NNReal Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow QG.Approximation
open private scalarOrderSixShift scalarOrderSixShift_test from QG.Scalar.Geometry.MassVariation.MassRayStrongShift
open private includeScalar_shift_continuous from QG.Scalar.Geometry.MassVariation.MassRayTranslationRecovery
open private nativeAuxiliaryIncrement_add from QG.Scalar.Geometry.MassVariation.MassRayActionVariation
open private auxiliarySlot_shiftAuxFields from QG.Scalar.Geometry.Dirichlet.VariationOrbit
open private symbolOperator decaySymbol decaySymbol_moment coordinates_joint_translate
  from QG.Scalar.Geometry.Flow.JointFields
open private translate_smul translate_add from QG.Scalar.Geometry.Dirichlet.TranslationLaw
open private translate_zero from QG.Scalar.Geometry.MassVariation.MassRayTranslatedEntranceResidual

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

local notation "StrongAux" => (AuxiliarySlot → ScalarCompletion 6)

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private def shiftL (x : Space3) : StrongAux →L[ℝ] StrongAux :=
  ContinuousLinearMap.pi fun q =>
    (scalarOrderSixShift x).toContinuousLinearMap.comp (ContinuousLinearMap.proj q)

private theorem shiftL_apply (x : Space3) (U : StrongAux) :
    shiftL x U = strongAuxiliaryShift x U := rfl

private theorem scalarOrderSixShift_continuous (U : ScalarCompletion 6) :
    Continuous (fun x : Space3 => scalarOrderSixShift x U) := by
  apply continuous_of_uniform_approx_of_continuous
  intro S hS
  obtain ⟨ε,hε,hSub⟩ := Metric.mem_uniformity_dist.mp hS
  obtain ⟨f,hf⟩ := Metric.denseRange_iff.mp (dense_scalar 6) U ε hε
  refine ⟨fun x => scalarOrderSixShift x (includeScalar 6 f), ?_, fun x => hSub ?_⟩
  · simpa only [scalarOrderSixShift_test] using includeScalar_shift_continuous 6 f
  · rw [(scalarOrderSixShift x).isometry.dist_eq]
    exact hf

private theorem strongAuxiliaryShift_joint_continuous :
    Continuous (fun p : Space3 × StrongAux => strongAuxiliaryShift p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hL (x : Space3) (U : StrongAux) : ‖shiftL x U‖ = ‖U‖ := by
    rw [shiftL_apply, norm_strongAuxiliaryShift]
  have hFixed : Continuous (fun x : Space3 => shiftL x p.2) :=
    continuous_pi fun q => scalarOrderSixShift_continuous (p.2 q)
  change Tendsto _ (𝓝 p) _
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h₁ := ((continuous_snd : Continuous (Prod.snd : Space3 × StrongAux → StrongAux)).continuousAt
    (x := p)).eventually (Metric.ball_mem_nhds p.2 (half_pos hε))
  have h₂ := (hFixed.comp continuous_fst).continuousAt.eventually
    (Metric.ball_mem_nhds (shiftL p.1 p.2) (half_pos hε))
  filter_upwards [h₁,h₂] with z hz₁ hz₂
  rw [dist_eq_norm] at hz₁ hz₂
  change ‖shiftL z.1 p.2 - shiftL p.1 p.2‖ < ε / 2 at hz₂
  change dist (shiftL z.1 z.2) (shiftL p.1 p.2) < ε
  rw [dist_eq_norm, ← sub_add_sub_cancel (shiftL z.1 z.2) (shiftL z.1 p.2)]
  calc
    _ ≤ ‖shiftL z.1 z.2 - shiftL z.1 p.2‖ + ‖shiftL z.1 p.2 - shiftL p.1 p.2‖ := norm_add_le _ _
    _ < ε := by rw [← map_sub, hL]; linarith

private theorem strongAuxiliaryShift_zero (U : StrongAux) :
    strongAuxiliaryShift 0 U = U := by
  funext q
  suffices h : ∀ u : ScalarCompletion 6, scalarOrderSixShift 0 u = u from h (U q)
  intro u
  refine (dense_scalar 6).induction_on u
    (isClosed_eq (scalarOrderSixShift 0).continuous continuous_id) ?_
  intro f
  rw [scalarOrderSixShift_test]
  congr 1
  ext x
  simp [shiftTest_apply]

private theorem nativeAuxiliaryIncrement_eq_of_slots (U : StrongAux) (a : Aux)
    (h : ∀ q x, dirichletValue 4 (U q) x = auxiliarySlot a q x) :
    nativeAuxiliaryIncrement U = a := by
  have H (q : AuxiliarySlot) : auxiliarySlot (nativeAuxiliaryIncrement U) q = auxiliarySlot a q := by
    rw [nativeAuxiliaryIncrement_slot]
    exact funext (h q)
  exact Prod.ext (Prod.ext (H (false,none)) (funext fun i => H (false,some i)))
    (Prod.ext (H (true,none)) (funext fun i => H (true,some i)))

private theorem phaseSixAuxiliary_eq_native (U V : StrongAux) (p : Phase) :
    phaseSixAuxiliary (nativeAuxiliaryIncrement U) (p,V) = nativeAuxiliaryIncrement (U+V) :=
  (nativeAuxiliaryIncrement_add U V).symm

private def translateParameter (l : ℕ) (x : Space3) (p : Phase) : Phase :=
  symbolOperator (modulateSymbol (decaySymbol l) x) p

private theorem translateParameter_contDiff (n l : ℕ) (hl : n+2 ≤ l) :
    ContDiff ℝ n (fun p : Space3 × Phase => translateParameter l p.1 p.2) := by
  have hmod : ContDiff ℝ n (modulateSymbol (decaySymbol l)) :=
    modulateSymbol_contDiff n _ (fun j hj => ⟨1, zero_le_one, decaySymbol_moment l j (hj.trans hl)⟩)
  exact (symbolOperator.contDiff.comp (hmod.comp contDiff_fst)).clm_apply contDiff_snd

private theorem translateParameter_coordinates (m l : ℕ) {y : Amp}
    (hy : X (m+l) y) (x : Space3) :
    translateParameter l x (coordinates (m+l) y) = coordinates m (DS.translate (-x) y) := by
  simpa only [translateParameter, neg_neg] using (coordinates_joint_translate m l hy (-x)).symm

/-- The common chart represents the exact spatial translates of the moving
affine stationary germs inside one joint neighborhood. -/
theorem radial_selected_affine_germs_shift_in_frozen_chart
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (hw : SmoothEnergy w) (n : ℕ) :
    ∃ ε > (0 : ℝ), ∃ Z : Phase → StrongAux, ∃ U : StrongAux,
      Z 0 = 0 ∧ ContDiffOn ℝ n Z (ball 0 ε) ∧ nativeAuxiliaryIncrement U = A.a t ∧
      (∀ᶠ s in 𝓝 t, ∀ᶠ u : ℝ in 𝓝 0,
        let p := coordinates 6 (A.y s) - coordinates 6 (A.y t) + u • coordinates 6 w
        phaseSixAuxiliary (A.a t) (p, Z p) = A.solve s (A.y s + u • w)) ∧
      ∀ᶠ z : (ℝ × Space3) × ℝ in 𝓝 ((t,0),0),
        let Y := A.y z.1.1 + z.2 • w
        let p := coordinates 6 Y - coordinates 6 (A.y t)
        let p' := coordinates 6 (DS.translate (-z.1.2) Y) - coordinates 6 (A.y t)
        U + Z p' = strongAuxiliaryShift z.1.2 (U + Z p) := by
  obtain ⟨ε,hε,ρ,hρ,Z,hZ₀,hZ,hBound,hUnique,hSelected⟩ :=
    radial_selected_affine_germs_in_unique_frozen_chart A t w hw n
  obtain ⟨U,hU⟩ := continuation_centre_auxiliary_dirichletValue A t
  have hUn := nativeAuxiliaryIncrement_eq_of_slots U _ hU
  let Y (z : (ℝ × Space3) × ℝ) := A.y z.1.1 + z.2 • w
  let o : (ℝ × Space3) × ℝ := ((t,0),0)
  let p (z : (ℝ × Space3) × ℝ) := coordinates 6 (Y z) - coordinates 6 (A.y t)
  let p' (z : (ℝ × Space3) × ℝ) :=
    coordinates 6 (DS.translate (-z.1.2) (Y z)) - coordinates 6 (A.y t)
  have hY (z : (ℝ × Space3) × ℝ) : SmoothEnergy (Y z) := fun m =>
    x_add ((A.lift z.1.1).2.1 m) (x_smul z.2 (hw m))
  have hCoord (m : ℕ) : Continuous (fun z : (ℝ × Space3) × ℝ => coordinates m (Y z)) := by
    have he (z : (ℝ × Space3) × ℝ) :
        coordinates m (Y z) = coordinates m (A.y z.1.1) + z.2 • coordinates m w := by
      dsimp only [Y]
      rw [coordinates_add ((A.lift z.1.1).2.1 m) (x_smul z.2 (hw m)), coordinates_smul _ (hw m)]
    simp_rw [he]
    exact ((radial_free_centre_coordinates_continuous A m).comp
      (continuous_fst.comp continuous_fst)).add (continuous_snd.smul continuous_const)
  have hp : Continuous p := (hCoord 6).sub continuous_const
  have hp' : Continuous p' := by
    have he (z : (ℝ × Space3) × ℝ) : p' z =
        translateParameter 2 z.1.2 (coordinates 8 (Y z)) - coordinates 6 (A.y t) := by
      rw [translateParameter_coordinates 6 2 (hY z 8) z.1.2]
    rw [show p' = _ from funext he]
    exact (((translateParameter_contDiff 0 2 le_rfl).continuous.comp
      ((continuous_snd.comp continuous_fst).prodMk (hCoord 8))).sub continuous_const)
  have hp₀ : p o = 0 := by simp [p,Y,o]
  have hp'₀ : p' o = 0 := by simp only [p',Y,o,neg_zero,zero_smul,add_zero,translate_zero,sub_self]
  have hZc : ContinuousAt Z 0 :=
    (hZ.continuousOn.continuousAt (ball_mem_nhds 0 hε))
  let candidate (z : (ℝ × Space3) × ℝ) := strongAuxiliaryShift z.1.2 (U + Z (p z)) - U
  have hCandidate : ContinuousAt candidate o := by
    have hAt : ContinuousAt Z (p o) := hp₀.symm ▸ hZc
    have hc := hAt.comp (hp.continuousAt (x := o))
    exact (strongAuxiliaryShift_joint_continuous.continuousAt.comp
      ((continuous_snd.comp continuous_fst).continuousAt.prodMk
        (continuousAt_const.add hc))).sub continuousAt_const
  have hc₀ : candidate o = 0 := by
    change strongAuxiliaryShift 0 (U + Z (p o)) - U = 0
    rw [hp₀,hZ₀,add_zero,strongAuxiliaryShift_zero,sub_self]
  refine ⟨ε,hε,Z,U,hZ₀,hZ,hUn,hSelected,?_⟩
  have hNear : ∀ᶠ z in 𝓝 o, p z ∈ ball 0 ε := hp.continuousAt.eventually (hp₀ ▸ ball_mem_nhds 0 hε)
  have hNear' : ∀ᶠ z in 𝓝 o, p' z ∈ ball 0 ε := hp'.continuousAt.eventually (hp'₀ ▸ ball_mem_nhds 0 hε)
  have hSmall : ∀ᶠ z in 𝓝 o, candidate z ∈ closedBall 0 ρ :=
    hCandidate.eventually (hc₀ ▸ closedBall_mem_nhds 0 hρ)
  filter_upwards [hNear,hNear',hSmall] with z hz hz' hc
  have hstat := (hUnique (p z) hz (Z (p z)) (hBound _ hz) (Y z) (hY z)
    (add_sub_cancel _ _)).mp rfl
  have hshift :
      phaseSixAuxiliary (A.a t) (p' z,candidate z) =
        shiftAuxFields z.1.2 (phaseSixAuxiliary (A.a t) (p z,Z (p z))) := by
    rw [← hUn, phaseSixAuxiliary_eq_native, phaseSixAuxiliary_eq_native]
    dsimp only [candidate]
    rw [add_sub_cancel, nativeAuxiliaryIncrement_shift]
  have hTrY : SmoothEnergy (DS.translate (-z.1.2) (Y z)) :=
    fun m => X_translate (hY z m) _
  have he := (hUnique (p' z) hz' (candidate z) hc _ hTrY (add_sub_cancel _ _)).mpr (by
    rw [hshift]
    exact (weakVariation_stationary_shift_iff units _ _ z.1.2).mpr hstat)
  change U + Z (p' z) = _
  rw [he]
  dsimp only [candidate]
  rw [add_sub_cancel]

end QG.Scalar.Geometry.Dirichlet
