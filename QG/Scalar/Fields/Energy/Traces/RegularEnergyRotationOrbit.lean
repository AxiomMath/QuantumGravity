import QG.Scalar.Fields.Energy.Traces.RegularEnergyStationaryOrbit

/-! On the native mesh, the scalar probe and the literal radial
preparation obey the same orthogonal covariance as the physical labels. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ComplexConjugate ENNReal InnerProductSpace Pointwise

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open ScalarModel.BH (Schedule)

open private regularEnergyStageRadialData_congr from QG.Scalar.Fields.Energy.Traces.RegularEnergyStationaryOrbit
open private regularEnergyStagePower_congr regularEnergyStageWeight_congr
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyFiniteOrbit
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private amplitude_pullScalar from QG.Scalar.Geometry.Radial.Mesh.RadialMeshStageInstallPhysical

set_option maxHeartbeats 750000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

private def regularEnergyAngleMap (U : Space3 ≃ₗᵢ[ℝ] Space3) : Angle ≃ₜ Angle :=
  let f (n : Angle) : Angle := ⟨U n, by
    simpa only [mem_sphere, dist_zero_right, U.norm_map] using n.property⟩
  let g (n : Angle) : Angle := ⟨U.symm n, by
    simpa only [mem_sphere, dist_zero_right, U.symm.norm_map] using n.property⟩
  { toEquiv := ⟨f, g, fun n => Subtype.ext (U.symm_apply_apply n),
      fun n => Subtype.ext (U.apply_symm_apply n)⟩
    continuous_toFun := (U.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (U.symm.continuous.comp continuous_subtype_val).subtype_mk _ }

private theorem regularEnergyAngleMap_measurePreserving (U : Space3 ≃ₗᵢ[ℝ] Space3) :
    MeasurePreserving (regularEnergyAngleMap U) solid solid := by
  let N := regularEnergyAngleMap U
  let μ : Measure Space3 := volume
  refine ⟨N.measurable, ?_⟩
  ext s hs
  change Measure.map N μ.toSphere s = μ.toSphere s
  rw [Measure.map_apply N.measurable hs, μ.toSphere_apply' (N.measurable hs), μ.toSphere_apply' hs]
  have hs' : Ioo (0 : ℝ) 1 • (Subtype.val '' (N ⁻¹' s)) =
      U ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext k
    simp only [mem_preimage, Set.mem_smul, mem_image]
    constructor
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨r, hr, ↑(N x), ⟨N x, hx, rfl⟩, (U.map_smul r x).symm⟩
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, he⟩
      refine ⟨r, hr, ↑(N.symm x), ⟨N.symm x, ?_, rfl⟩, ?_⟩
      · rwa [N.apply_symm_apply]
      · change r • U.symm x = k
        rw [← U.symm.map_smul, he, U.symm_apply_apply]
  rw [hs']
  exact congrArg (fun x => (↑(Module.finrank ℝ Space3) : ℝ≥0∞) * x)
    (U.measurePreserving.measure_preimage_emb U.toHomeomorph.measurableEmbedding _)

private theorem regularEnergy_translate_pullScalar (U : Space3 ≃ₗᵢ[ℝ] Space3)
    (y : Space3) (z : Amp) :
    DS.translate y (pullScalar U z) = pullScalar U (DS.translate (U y) z) := by
  funext k a
  cases a <;> simp [pullScalar, scalar, DS.translate, U.inner_map_map]

private theorem regularEnergy_spherical_pullScalar (U : Space3 ≃ₗᵢ[ℝ] Space3) (z : Amp) :
    spherical (pullScalar U z) = spherical z := by
  funext k a
  rcases a with a | ⟨⟩
  · rfl
  change (∫ n : Angle, z (U (‖k‖ • n.val)) sc ∂solid) / ↑(4 * Real.pi) =
    (∫ n : Angle, z (‖k‖ • n.val) sc ∂solid) / ↑(4 * Real.pi)
  congr 1
  have h (n : Angle) : ((regularEnergyAngleMap U) n : Space3) = U n := rfl
  simpa only [Function.comp_apply, h, U.map_smul] using
    (regularEnergyAngleMap_measurePreserving U).integral_comp
      (regularEnergyAngleMap U).measurableEmbedding (fun n : Angle => z (‖k‖ • n.val) sc)

theorem regularEnergyStageProbePower_rotation {s : Schedule} {j : ℕ} (S : Stage s j)
    (U : Space3 ≃ₗᵢ[ℝ] Space3) (z : Amp) :
    probePower S.probe (pullScalar U z) = probePower S.probe z := by
  unfold probePower
  apply Finset.sum_congr rfl
  intro i _
  have h (w : Amp) : pairAmp (S.probe i) (scalar w) = ∫ k, conj (S.probe i k sc) * w k sc := by
    apply integral_congr_ae
    exact .of_forall fun k => by
      change (∑ a, conj (S.probe i k a) * scalar w k a) = conj (S.probe i k sc) * w k sc
      rw [Fintype.sum_sum_type]
      simp [scalar, sc]
  rw [h, h, ← U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding
    (fun k => conj (S.probe i k sc) * z k sc)]
  congr 2
  apply integral_congr_ae
  exact .of_forall fun k => by
    change conj (S.probe i k sc) * z (U k) sc = conj (S.probe i (U k) sc) * z (U k) sc
    rw [S.radial i (U k) k (U.norm_map k)]

theorem regularEnergyStageWeight_rotation {s : Schedule} {j : ℕ} (S : Stage s j)
    (U : Space3 ≃ₗᵢ[ℝ] Space3) (z : Amp) (y : Space3) :
    weight S.probe S.cutoff (pullScalar U z) y = weight S.probe S.cutoff z (U y) := by
  rw [weight, weight, regularEnergy_translate_pullScalar, regularEnergyStageProbePower_rotation]

theorem regularEnergyStageRadialData_rotation {s : Schedule} {j : ℕ} (S : Stage s j)
    (U : Space3 ≃ₗᵢ[ℝ] Space3) (z : Amp) :
    S.radialData (pullScalar U z) = S.radialData z := by
  let W := weight S.probe S.cutoff z
  have hD : normalization S.probe S.cutoff (pullScalar U z) = normalization S.probe S.cutoff z := by
    simp only [normalization, regularEnergyStageWeight_rotation]
    exact U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding W
  have hM : (∫ y : Space3, weight S.probe S.cutoff (pullScalar U z) y • y) =
      U.symm (∫ y : Space3, W y • y) := by
    simp only [regularEnergyStageWeight_rotation]
    change (∫ y : Space3, W (U y) • y) =
      U.symm.toContinuousLinearEquiv (∫ y : Space3, W y • y)
    rw [← U.symm.toContinuousLinearEquiv.integral_comp_comm (fun y => W y • y),
      ← U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding
        (fun y => U.symm.toContinuousLinearEquiv (W y • y))]
    simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv, map_smul, U.symm_apply_apply]
  have hc : centre S.probe S.cutoff (pullScalar U z) = U.symm (centre S.probe S.cutoff z) := by
    unfold centre
    rw [hD, hM, map_smul]
  have hT (w : Amp) : weightedAmp (pullScalar U w) (fun k => S.taper ‖k‖) =
      pullScalar U (weightedAmp w (fun k => S.taper ‖k‖)) := by
    funext k a
    cases a <;> simp [weightedAmp, pullScalar, scalar, U.norm_map]
  have hCenter : U (-U.symm (centre S.probe S.cutoff z)) = -centre S.probe S.cutoff z :=
    (U.toLinearEquiv.map_neg _).trans (congrArg Neg.neg (U.apply_symm_apply _))
  rw [Stage.radialData, Stage.radialData, hc, regularEnergy_translate_pullScalar,
    hCenter, hT, regularEnergy_spherical_pullScalar]

private theorem regularEnergyStageProject_scalar_congr {s : Schedule} {j : ℕ} (S : Stage s j)
    {z w : Amp} (h : scalar z =ᵐ[volume] scalar w) :
    scalar (S.project z) = scalar (S.project w) := by
  change scalar (meshProject S.modes S.mesh z) = scalar (meshProject S.modes S.mesh w)
  rw [S.projectScalar z, S.projectScalar w]
  simp only [meshProject, realFrame_pair_congr EventuallyEq.rfl h]

private theorem regularEnergy_pullScalar_scalar (U : Space3 ≃ₗᵢ[ℝ] Space3) (z : Amp) :
    scalar (pullScalar U z) = pullScalar U z := by
  funext k a
  cases a <;> rfl

/-- If a physical rotation has the prescribed scalar pullback in Fourier
Lebesgue measure, the native projected scalar is its pointwise pullback at
the jointly rotated displacement. No tensor polarization is replaced. -/
theorem regularEnergyNativeProjectedScalar_rotation {s : Schedule} {j : ℕ} (S : Stage s j)
    (hNative : ∀ w, Amplitude w → S.project w = nativeRadialPhysicalProject s j w)
    (U : Space3 ≃ₗᵢ[ℝ] Space3) {z w : Amp} (hz : Amplitude z)
    (h : scalar w =ᵐ[volume] pullScalar U z) (y : Space3) :
    scalar (S.project (DS.translate y w)) =
      pullScalar U (S.project (DS.translate (U y) z)) := by
  have h₁ : scalar (DS.translate y w) =ᵐ[volume]
      scalar (pullScalar U (DS.translate (U y) z)) := by
    rw [regularEnergy_pullScalar_scalar, ← regularEnergy_translate_pullScalar, scalar_translate]
    filter_upwards [h] with k hk
    funext a
    simp only [DS.translate, Pi.smul_apply, hk]
  rw [regularEnergyStageProject_scalar_congr S h₁]
  have ht := amplitude_translated hz (U y)
  rw [hNative _ (amplitude_pullScalar U ht), hNative _ ht, nativeRadialPhysicalProject_pullScalar s j U ht]

/-- The exact radially prepared canonical datum is unchanged by rotating
both the physical input and its displacement on the native stage. -/
theorem regularEnergyNativeProjectedRadialData_rotation {s : Schedule} {j : ℕ} (S : Stage s j)
    (hNative : ∀ w, Amplitude w → S.project w = nativeRadialPhysicalProject s j w)
    (U : Space3 ≃ₗᵢ[ℝ] Space3) {z w : Amp} (hz : Amplitude z)
    (h : scalar w =ᵐ[volume] pullScalar U z) (y : Space3) :
    S.radialData (S.project (DS.translate y w)) =
      S.radialData (S.project (DS.translate (U y) z)) := by
  have he := regularEnergyNativeProjectedScalar_rotation S hNative U hz h y
  rw [← regularEnergy_pullScalar_scalar U (S.project (DS.translate (U y) z))] at he
  rw [regularEnergyStageRadialData_congr S he, regularEnergyStageRadialData_rotation]

theorem regularEnergyNativeProjectedPower_rotation {s : Schedule} {j : ℕ} (S : Stage s j)
    (hNative : ∀ w, Amplitude w → S.project w = nativeRadialPhysicalProject s j w)
    (U : Space3 ≃ₗᵢ[ℝ] Space3) {z w : Amp} (hz : Amplitude z)
    (h : scalar w =ᵐ[volume] pullScalar U z) (y : Space3) :
    probePower S.probe (S.project (DS.translate y w)) =
      probePower S.probe (S.project (DS.translate (U y) z)) := by
  have he := regularEnergyNativeProjectedScalar_rotation S hNative U hz h y
  rw [← regularEnergy_pullScalar_scalar U (S.project (DS.translate (U y) z))] at he
  rw [regularEnergyStagePower_congr S (EventuallyEq.of_eq he), regularEnergyStageProbePower_rotation]

theorem regularEnergyNativeProjectedNormalization_rotation {s : Schedule} {j : ℕ} (S : Stage s j)
    (hNative : ∀ w, Amplitude w → S.project w = nativeRadialPhysicalProject s j w)
    (U : Space3 ≃ₗᵢ[ℝ] Space3) {z w : Amp} (hz : Amplitude z)
    (h : scalar w =ᵐ[volume] pullScalar U z) (y : Space3) :
    normalization S.probe S.cutoff (S.project (DS.translate y w)) =
      normalization S.probe S.cutoff (S.project (DS.translate (U y) z)) := by
  have he := regularEnergyNativeProjectedScalar_rotation S hNative U hz h y
  rw [← regularEnergy_pullScalar_scalar U (S.project (DS.translate (U y) z))] at he
  unfold normalization
  rw [regularEnergyStageWeight_congr S (EventuallyEq.of_eq he)]
  simp only [regularEnergyStageWeight_rotation]
  exact U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding _

end QG.Scalar.Fields
