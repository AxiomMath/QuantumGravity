import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralSpectral
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSign
import QG.Witness.Flags

/-! The physical rotation and signed-prompt actions on the occupied axis carrier. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open scoped Classical ENNReal InnerProductSpace Topology

namespace QG.Scalar.Binding.OccupiedAxisAction

open private restLorentz spatial_toLin lorentz_ext from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralSpectral

variable {c : Constants} (x : Realized c) (μ : Measure Front.Fine)

local notation "ν" => (μ.prod (volume : Measure ℝ))
local notation "V" => Lp x.H.E 2 ν
local notation "physicalSign" => x.θ.boundary.symmetry.sign

private def values (U : Unitary x.H x.H) : V →ₗᵢ[ℂ] V where
  toLinearMap := ((unitaryOp U).compLpL 2 ν).toLinearMap
  norm_map' v := by
    let w := (unitaryOp U).compLpL 2 ν v
    change ‖w‖ = ‖v‖
    rw [Lp.norm_def, Lp.norm_def]
    refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable w)
      (Lp.aestronglyMeasurable v) ?_)
    filter_upwards [(unitaryOp U).coeFn_compLpL v] with e he
    change w e = U (v e) at he
    rw [he, U.norm_map]

private theorem values_ae (U : Unitary x.H x.H) (v : V) :
    ∀ᵐ e ∂ν, values x μ U v e = U (v e) :=
  (unitaryOp U).coeFn_compLpL v

private def valueEquiv (U : Unitary x.H x.H) : V ≃ₗᵢ[ℂ] V :=
  LinearIsometryEquiv.ofSurjective (values x μ U) fun v => by
    refine ⟨values x μ U.symm v, ?_⟩
    apply Lp.ext
    filter_upwards [values_ae x μ U (values x μ U.symm v), values_ae x μ U.symm v] with e he h'e
    rw [he, h'e, U.apply_symm_apply]

private theorem valueEquiv_ae (U : Unitary x.H x.H) (v : V) :
    ∀ᵐ e ∂ν, valueEquiv x μ U v e = U (v e) :=
  values_ae x μ U v

/-- The original Fock rotations act on the values of a fibre without moving its labels. -/
def rotation : VacancySO3 →* (V ≃ₗᵢ[ℂ] V) where
  toFun g := valueEquiv x μ (PressureFillingNeutralSpectral.rotation x g)
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro v
    apply Lp.ext
    filter_upwards [valueEquiv_ae x μ (PressureFillingNeutralSpectral.rotation x 1) v] with e he
    exact he.trans (PressureFillingNeutralSpectral.rotation_one x (v e))
  map_mul' g k := by
    let G := PressureFillingNeutralSpectral.rotation x g
    let K := PressureFillingNeutralSpectral.rotation x k
    apply LinearIsometryEquiv.ext
    intro v
    apply Lp.ext
    filter_upwards [valueEquiv_ae x μ (PressureFillingNeutralSpectral.rotation x (g * k)) v,
      valueEquiv_ae x μ G (valueEquiv x μ K v), valueEquiv_ae x μ K v] with e hmul hg hk
    change valueEquiv x μ (PressureFillingNeutralSpectral.rotation x (g * k)) v e =
      valueEquiv x μ G (valueEquiv x μ K v) e
    rw [hmul, hg, hk, PressureFillingNeutralSpectral.rotation_mul]

theorem rotation_ae (g : VacancySO3) (v : V) :
    ∀ᵐ e ∂ν, rotation x μ g v e = PressureFillingNeutralSpectral.rotation x g (v e) :=
  valueEquiv_ae x μ _ v

private def reverseAxis (e : Front.Fine × ℝ) : Front.Fine × ℝ := (Front.reverse e.1, e.2)

private theorem reverseAxis_preserving (hrev : MeasurePreserving Front.reverse μ μ) :
    MeasurePreserving reverseAxis ν ν := by
  have hm : Measurable reverseAxis := hrev.measurable.prodMap measurable_id
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), Measure.prod_apply hs]
  exact hrev.lintegral_comp (measurable_measure_prodMk_left hs)

private def signMap (hrev : MeasurePreserving Front.reverse μ μ) : V →ₗᵢ[ℂ] V :=
  (values x μ physicalSign).comp (Lp.compMeasurePreservingₗᵢ ℂ reverseAxis (reverseAxis_preserving μ hrev))

private theorem signMap_ae (hrev : MeasurePreserving Front.reverse μ μ) (v : V) :
    ∀ᵐ e ∂ν, signMap x μ hrev v e = physicalSign (v (reverseAxis e)) := by
  let h := reverseAxis_preserving μ hrev
  let w := Lp.compMeasurePreservingₗᵢ ℂ reverseAxis h v
  filter_upwards [values_ae x μ physicalSign w, Lp.coeFn_compMeasurePreserving v h] with e he hw
  exact he.trans (congrArg physicalSign hw)

private theorem signMap_involutive (hrev : MeasurePreserving Front.reverse μ μ) :
    Function.Involutive (signMap x μ hrev) := by
  intro v
  apply Lp.ext
  filter_upwards [signMap_ae x μ hrev (signMap x μ hrev v),
    (reverseAxis_preserving μ hrev).quasiMeasurePreserving.ae (signMap_ae x μ hrev v)] with e he h'e
  change signMap x μ hrev v (reverseAxis e) = physicalSign (v (reverseAxis (reverseAxis e))) at h'e
  have haxis : reverseAxis (reverseAxis e) = e := Prod.ext (Front.reversal e.1) rfl
  rw [he, h'e, haxis, RowSign.involutive x.θ.boundary.symmetry]

/-- The scalar sign on the values pulls the label back by the signed-prompt reversal. -/
def sign (hrev : MeasurePreserving Front.reverse μ μ) : V ≃ₗᵢ[ℂ] V :=
  LinearIsometryEquiv.ofSurjective (signMap x μ hrev) (signMap_involutive x μ hrev).surjective

theorem sign_ae (hrev : MeasurePreserving Front.reverse μ μ) (v : V) :
    ∀ᵐ e ∂ν, sign x μ hrev v e = physicalSign (v (Front.reverse e.1, e.2)) :=
  signMap_ae x μ hrev v

theorem sign_involutive (hrev : MeasurePreserving Front.reverse μ μ) :
    Function.Involutive (sign x μ hrev) :=
  signMap_involutive x μ hrev

theorem sign_rotation (hrev : MeasurePreserving Front.reverse μ μ) (g : VacancySO3) :
    Commute (sign x μ hrev) (rotation x μ g) := by
  let G := PressureFillingNeutralSpectral.rotation x g
  let A := restLorentz g
  have hA : A.L (1, 0) = (1, 0) := by
    change (1, PressureFillingNeutralSpectral.spatial g 0) = _
    rw [map_zero]
  apply LinearIsometryEquiv.ext
  intro v
  apply Lp.ext
  filter_upwards [sign_ae x μ hrev (rotation x μ g v), rotation_ae x μ g (sign x μ hrev v),
    sign_ae x μ hrev v,
    (reverseAxis_preserving μ hrev).quasiMeasurePreserving.ae (rotation_ae x μ g v)]
    with e h₁ h₂ h₃ h₄
  change sign x μ hrev (rotation x μ g v) e = rotation x μ g (sign x μ hrev v) e
  change rotation x μ g v (Front.reverse e.1, e.2) = G (v (Front.reverse e.1, e.2)) at h₄
  rw [h₁, h₂, h₃, h₄]
  exact (DFunLike.congr_fun (RowSign.rotation_sign x A hA).eq (v (Front.reverse e.1, e.2))).symm

/-- The rotation representation is strongly continuous at each fixed fibre vector. -/
theorem rotation_continuous (v : V) : Continuous (fun g => rotation x μ g v) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  let δ (k : VacancySO3) (e : Front.Fine × ℝ) :=
    PressureFillingNeutralSpectral.rotation x k (v e) - PressureFillingNeutralSpectral.rotation x g (v e)
  have hmeas (k : VacancySO3) : AEStronglyMeasurable (fun e => ‖δ k e‖ ^ 2) ν := by
    have h (l : VacancySO3) :=
      (PressureFillingNeutralSpectral.rotation x l).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable v)
    exact ((h k).sub (h g)).norm.pow 2
  have hbound (k : VacancySO3) (e : Front.Fine × ℝ) : ‖δ k e‖ ≤ 2 * ‖v e‖ := by
    exact (norm_sub_le _ _).trans_eq (by simp [two_mul])
  have hpoint (e : Front.Fine × ℝ) : Tendsto (fun k => δ k e) (𝓝 g) (𝓝 0) := by
    simpa [δ] using ((PressureFillingNeutralSpectral.rotation_continuous x (v e)).tendsto g).sub_const
      (PressureFillingNeutralSpectral.rotation x g (v e))
  have hlim := QG.Witness.flagIntegral (Lp.memLp v) (Eventually.of_forall hmeas)
    (Eventually.of_forall fun k => ae_of_all _ (hbound k)) (ae_of_all _ hpoint)
  have hdist (k : VacancySO3) : dist (rotation x μ k v) (rotation x μ g v) =
      Real.sqrt (∫ e, ‖δ k e‖ ^ 2 ∂ν) := by
    let w := rotation x μ k v - rotation x μ g v
    have hw : ‖w‖ ^ 2 = ∫ e, ‖δ k e‖ ^ 2 ∂ν := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
        ← integral_re (L2.integrable_inner (𝕜 := ℂ) w w)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (rotation x μ k v) (rotation x μ g v),
        rotation_ae x μ k v, rotation_ae x μ g v] with e he hk hg
      change w e = rotation x μ k v e - rotation x μ g v e at he
      change RCLike.re ⟪w e, w e⟫_ℂ = ‖δ k e‖ ^ 2
      rw [he, hk, hg, inner_self_eq_norm_sq_to_K]
      change (((‖δ k e‖ : ℝ) : ℂ) ^ 2).re = ‖δ k e‖ ^ 2
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [dist_eq_norm, ← hw, Real.sqrt_sq (norm_nonneg _)]
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  simpa only [hdist, Real.sqrt_zero] using hlim.sqrt

private theorem physical_rotation_boost (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) :
    PressureFillingNeutralSpectral.rotation x (vacancySpatialRotationMatrix (vacancyLorentzRotation A hA)) =
      x.F.boost A := by
  let R := vacancyLorentzRotation A hA
  let g := vacancySpatialRotationMatrix R
  have hsp : (PressureFillingNeutralSpectral.spatial g).toLinearEquiv.toLinearMap =
      R.val.toLinearEquiv.toLinearMap := by
    rw [spatial_toLin, Matrix.toEuclideanLin_eq_toLin_orthonormal]
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    have hm : g.val = LinearMap.toMatrix b b R.val.toLinearEquiv.toLinearMap := by
      change b.toMatrix (R.val ∘ EuclideanSpace.basisFun (Fin 3) ℝ) = _
      ext i j
      simp only [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply, Function.comp_apply, b,
        OrthonormalBasis.coe_toBasis, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
    rw [hm, Matrix.toLin_toMatrix]
  have hL : restLorentz g = A := by
    apply lorentz_ext
    apply LinearEquiv.ext
    intro z
    rw [vacancyLorentzRotation_apply A hA]
    exact Prod.ext rfl (DFunLike.congr_fun hsp z.2)
  change x.F.boost (restLorentz g) = x.F.boost A
  rw [hL]

theorem rotation_boost_ae (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (v : V) :
    ∀ᵐ e ∂ν, rotation x μ (vacancySpatialRotationMatrix (vacancyLorentzRotation A hA)) v e =
      x.F.boost A (v e) := by
  simpa only [physical_rotation_boost x A hA] using
    rotation_ae x μ (vacancySpatialRotationMatrix (vacancyLorentzRotation A hA)) v

end QG.Scalar.Binding.OccupiedAxisAction
