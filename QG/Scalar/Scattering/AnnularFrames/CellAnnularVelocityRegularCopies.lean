import QG.Scalar.Scattering.AnnularFrames.CellAnnularRestRadialTensor
import QG.Scalar.Scattering.AnnularFrames.CellAnnularBodyParity
import QG.Scalar.Scattering.AnnularFrames.CellAnnularBodyBoseEquiv
import QG.Scalar.Scattering.AnnularFrames.CellAnnularRegularAbsorption

/-! The regular multiplicities of the velocity-extended rest sectors. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson Canonical.CellFrame QG.Scalar.Binding

open private normalized_smooth from QG.Scalar.Scattering.AnnularFrames.CellAnnularProfile
open private restRadialBounds from QG.Scalar.Scattering.AnnularFrames.CellAnnularRestRadialWindows
open private eLpNorm_radialWindow from QG.Scalar.Scattering.AnnularFrames.CellAnnularRestRadialTensor
open private velocityMeasure_isometry velocityMeasure_neg
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularInjectionSymmetry

private abbrev restVelocityRegion (b : Bool) : Set Space3 :=
  {u | ‖u‖ < 2 ↔ b = true}

private theorem measurableSet_restVelocityRegion (b : Bool) :
    MeasurableSet (restVelocityRegion b) := by
  have hn : Measurable (norm : Space3 → ℝ) := continuous_norm.measurable
  cases b
  · simpa [restVelocityRegion] using measurableSet_le (measurable_const (a := (2 : ℝ))) hn
  · simpa [restVelocityRegion] using measurableSet_lt hn (measurable_const (a := (2 : ℝ)))

/-- The physical hyperboloid measure on a side of the radius-two cut. -/
def restVelocityCutMeasure (b : Bool) : Measure Space3 :=
  velocityMeasure.restrict (restVelocityRegion b)

/-- An arbitrary rest Hilbert space tensored with the velocity measure on a cut. -/
abbrev RestVelocityCut (b : Bool) (H : Type*) [NormedAddCommGroup H] :=
  Lp H 2 (restVelocityCutMeasure b)

private theorem velocityCut_rotation (b : Bool) (R : Space3 ≃ₗᵢ[ℝ] Space3) :
    MeasurePreserving R (restVelocityCutMeasure b) (restVelocityCutMeasure b) := by
  have h := (velocityMeasure_isometry R).restrict_preimage (measurableSet_restVelocityRegion b)
  have he : R ⁻¹' restVelocityRegion b = restVelocityRegion b := Set.ext fun u => by
    change (‖R u‖ < 2 ↔ b = true) ↔ (‖u‖ < 2 ↔ b = true)
    rw [R.norm_map]
  rw [he] at h
  exact h

private theorem velocityCut_neg (b : Bool) :
    MeasurePreserving (Neg.neg : Space3 → Space3) (restVelocityCutMeasure b) (restVelocityCutMeasure b) :=
  velocityCut_rotation b (LinearIsometryEquiv.neg ℝ (E := Space3))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private abbrev radialVector (b : Bool) (x : H) (u : Space3) : H :=
  (restRadialWindow b u : ℂ) • x

private theorem radialProfile_continuous (b : Bool) : Continuous (restRadialWindow b) :=
  (normalized_smooth (restRadialBounds b).1 (restRadialBounds b).2 0).continuous

private theorem radialVector_eLpNorm (b : Bool) (x : H) :
    eLpNorm (radialVector b x) 2 (restVelocityCutMeasure b) = ‖x‖ₑ := by
  have h : eLpNorm (restRadialWindow b) 2 (restVelocityCutMeasure b) = 1 :=
    (eLpNorm_restrict_eq_of_support_subset ((radialProfile_continuous b).aestronglyMeasurable)
      (fun _ hu => restRadialWindow_support b hu)).trans (eLpNorm_radialWindow b)
  have hc : Continuous (radialVector b x) :=
    (Complex.continuous_ofReal.comp (radialProfile_continuous b)).smul continuous_const
  have hp : 0 ≤ (2 : ℝ≥0∞).toReal := ENNReal.toReal_nonneg
  have he (r : ℝ) : ‖(r : ℂ)‖ₑ = ‖r‖ₑ := by rw [← ofReal_norm, Complex.norm_real, ofReal_norm]
  calc
    _ = eLpNorm (restRadialWindow b) 2 (restVelocityCutMeasure b) * ‖x‖ₑ := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hc.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) (radialProfile_continuous b).aestronglyMeasurable]
      simp only [radialVector, enorm_smul, he, ENNReal.mul_rpow_of_nonneg _ _ hp]
      rw [lintegral_mul_const _ ((radialProfile_continuous b).measurable.enorm.pow_const _),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        show (2 : ℝ≥0∞).toReal * (1 / (2 : ℝ≥0∞).toReal) = 1 by norm_num, ENNReal.rpow_one]
    _ = _ := by rw [h, one_mul]

private theorem radialVector_memLp (b : Bool) (x : H) :
    MemLp (radialVector b x) 2 (restVelocityCutMeasure b) := by
  rw [memLp_iff, radialVector_eLpNorm]
  exact enorm_lt_top

private def radialVectorLp (b : Bool) (x : H) : RestVelocityCut b H :=
  (radialVector_memLp b x).toLp _

private theorem ae_radialVectorLp (b : Bool) (x : H) :
    ⇑(radialVectorLp b x) =ᵐ[restVelocityCutMeasure b] radialVector b x :=
  MemLp.coeFn_toLp (radialVector_memLp b x)

/-- Put a unit radial vector in the selected rest-velocity range while
preserving the norm of the rotation and parity coefficient. -/
def restVelocityRadialEmbedding (b : Bool) : H →ₗᵢ[ℂ] RestVelocityCut b H where
  toFun := radialVectorLp b
  map_add' x y := by
    apply Lp.ext
    filter_upwards [ae_radialVectorLp b (x+y), ae_radialVectorLp b x, ae_radialVectorLp b y,
      Lp.coeFn_add (radialVectorLp b x) (radialVectorLp b y)] with u h₁ h₂ h₃ h₄
    rw [h₁, h₄, Pi.add_apply, h₂, h₃]
    exact smul_add (restRadialWindow b u : ℂ) x y
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [ae_radialVectorLp b (c • x), ae_radialVectorLp b x,
      Lp.coeFn_smul c (radialVectorLp b x)] with u h₁ h₂ h₃
    rw [h₁, RingHom.id_apply, h₃, Pi.smul_apply, h₂]
    exact smul_comm (restRadialWindow b u : ℂ) c x
  norm_map' x := by
    change ‖radialVectorLp b x‖ = ‖x‖
    rw [radialVectorLp, Lp.norm_toLp, radialVector_eLpNorm, toReal_enorm]

theorem ae_restVelocityRadialEmbedding (b : Bool) (x : H) :
    ⇑(restVelocityRadialEmbedding b x) =ᵐ[restVelocityCutMeasure b]
      fun u => (restRadialWindow b u : ℂ) • x :=
  ae_radialVectorLp b x

theorem restVelocityRadialEmbedding_rotation (b : Bool) (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (U : H ≃ₗᵢ[ℂ] H) (x : H) :
    restVelocityRadialEmbedding b (U x) = U.toContinuousLinearEquiv.toContinuousLinearMap.compLp
      (Lp.compMeasurePreserving R (velocityCut_rotation b R) (restVelocityRadialEmbedding b x)) := by
  let L := U.toContinuousLinearEquiv.toContinuousLinearMap
  let P := Lp.compMeasurePreserving R (velocityCut_rotation b R) (restVelocityRadialEmbedding b x)
  apply Lp.ext
  filter_upwards [ae_restVelocityRadialEmbedding b (U x), L.coeFn_compLp' P,
    Lp.coeFn_compMeasurePreserving (restVelocityRadialEmbedding b x) (velocityCut_rotation b R),
    (velocityCut_rotation b R).quasiMeasurePreserving.ae (ae_restVelocityRadialEmbedding b x)]
    with u h₁ h₂ h₃ h₄
  rw [h₁, h₂, show P u = restVelocityRadialEmbedding b x (R u) from h₃, h₄,
    restRadialWindow_rotation, map_smul]
  rfl

theorem restVelocityRadialEmbedding_mate (b : Bool) (C : H ≃ₗᵢ⋆[ℂ] H) (x : H) :
    restVelocityRadialEmbedding b (C x) = C.toContinuousLinearEquiv.toContinuousLinearMap.compLp
      (Lp.compMeasurePreserving Neg.neg (velocityCut_neg b) (restVelocityRadialEmbedding b x)) := by
  let L := C.toContinuousLinearEquiv.toContinuousLinearMap
  let P := Lp.compMeasurePreserving Neg.neg (velocityCut_neg b) (restVelocityRadialEmbedding b x)
  apply Lp.ext
  filter_upwards [ae_restVelocityRadialEmbedding b (C x), L.coeFn_compLp' P,
    Lp.coeFn_compMeasurePreserving (restVelocityRadialEmbedding b x) (velocityCut_neg b),
    (velocityCut_neg b).quasiMeasurePreserving.ae (ae_restVelocityRadialEmbedding b x)]
    with u h₁ h₂ h₃ h₄
  rw [h₁, h₂, show P u = restVelocityRadialEmbedding b x (-u) from h₃, h₄,
    restRadialWindow_reversal, map_smulₛₗ, Complex.conj_ofReal]
  rfl

/-- An equivariant copy of the physical triple parity sector in the internal
rest space gives regular copies on the full velocity cut. -/
theorem exists_restVelocityRegularCopies (b odd : Bool)
    (U : VacancySO3 → H ≃ₗᵢ[ℂ] H) (C : H ≃ₗᵢ⋆[ℂ] H)
    (J : tripleBodyParity b odd →ₗᵢ[ℂ] H)
    (hU : ∀ h x, J (tripleParityRotation b odd h x) = U h (J x))
    (hC : ∀ x, J (tripleParityMate b odd x) = C (J x)) :
    ∃ F : ℕ → RotationWaves ℂ →ₗᵢ[ℂ] RestVelocityCut b H,
      OrthogonalFamily ℂ (E := RestVelocityCut b H) (fun _ : ℕ => RotationWaves ℂ) F ∧
      (∀ n h f, F n (regularComplexRotation h f) =
        (U h).toContinuousLinearEquiv.toContinuousLinearMap.compLp
          (Lp.compMeasurePreserving (tripleMatrixRotation h⁻¹).val
            (velocityCut_rotation b (tripleMatrixRotation h⁻¹).val) (F n f))) ∧
      (∀ n f, F n (regularConjugation f) =
        C.toContinuousLinearEquiv.toContinuousLinearMap.compLp
          (Lp.compMeasurePreserving Neg.neg (velocityCut_neg b) (F n f))) := by
  obtain ⟨G, hG, hrot, hmate⟩ := exists_tripleParityRegularCopies b odd
  let F (n : ℕ) := (restVelocityRadialEmbedding b).comp (J.comp (G n))
  refine ⟨F, ?_, ?_, ?_⟩
  · intro i j hij x y
    change ⟪restVelocityRadialEmbedding b (J (G i x)),
      restVelocityRadialEmbedding b (J (G j y))⟫_ℂ = 0
    exact (LinearIsometry.inner_map_map (𝕜 := ℂ) (E := H) (E' := RestVelocityCut b H)
      (restVelocityRadialEmbedding b) _ _).trans ((J.inner_map_map _ _).trans (hG hij x y))
  · intro n h f
    change restVelocityRadialEmbedding b (J (G n (regularComplexRotation h f))) = _
    rw [hrot, hU, restVelocityRadialEmbedding_rotation]
    rfl
  · intro n f
    change restVelocityRadialEmbedding b (J (G n (regularConjugation f))) = _
    rw [hmate, hC, restVelocityRadialEmbedding_mate]
    rfl

end QG.Scalar.Scattering.AnnularFrame
