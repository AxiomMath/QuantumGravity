import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingMomentumTrace
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameHaar
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation
import QG.Boson.Motion.Continuity
import Mathlib.MeasureTheory.Group.Integral

/-! Volume V, Neutrality at polynomial cost. Rotation and translation are the original
operators on the realized Fock space. Haar direction averaging allows the singlet
projection to occur on both sides of the translation. -/

noncomputable section

open QG.ScalarModel QG.Recognition QG.Boson MeasureTheory Set
open scoped Classical InnerProductSpace Topology Matrix ENNReal ComplexConjugate FourierTransform

namespace QG.Scalar.Binding.PressureFillingNeutralSpectral

private def properRotation (g : VacancySO3) : VacancyRotation :=
  (vacancySpatialRotationMatrix_surjective g).choose

/-- Spatial action of a proper rotation matrix on the Euclidean coordinate. -/
def spatial (g : VacancySO3) : Space3 ≃ₗᵢ[ℝ] Space3 := (properRotation g).val

private theorem spatial_toLin (g : VacancySO3) :
    (spatial g).toLinearEquiv.toLinearMap = Matrix.toEuclideanLin g.val := by
  have h := congrArg Subtype.val (vacancySpatialRotationMatrix_surjective g).choose_spec
  change (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix
    (spatial g ∘ EuclideanSpace.basisFun (Fin 3) ℝ) = g.val at h
  rw [← h, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have he : b.toMatrix (spatial g ∘ EuclideanSpace.basisFun (Fin 3) ℝ) =
      LinearMap.toMatrix b b (spatial g).toLinearEquiv.toLinearMap := by
    ext i j
    simp only [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply, Function.comp_apply, b,
      OrthonormalBasis.coe_toBasis, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
  rw [show (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis = b from rfl, he, Matrix.toLin_toMatrix]

private theorem spatial_mul (a b : VacancySO3) (x : Space3) :
    spatial (a*b) x = spatial a (spatial b x) := by
  change (spatial (a*b)).toLinearEquiv.toLinearMap x =
    (spatial a).toLinearEquiv.toLinearMap ((spatial b).toLinearEquiv.toLinearMap x)
  simp only [spatial_toLin, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_mul_apply _ _ _ _ _ x

private theorem spatial_one (x : Space3) : spatial 1 x = x := by
  change (spatial 1).toLinearEquiv.toLinearMap x = x
  simp [spatial_toLin, Matrix.toEuclideanLin_eq_toLin_orthonormal]

private theorem spatial_continuous : Continuous (fun z : VacancySO3 × Space3 => spatial z.1 z.2) := by
  change Continuous (fun z : VacancySO3 × Space3 =>
    (spatial z.1).toLinearEquiv.toLinearMap z.2)
  simp only [spatial_toLin, Matrix.toLpLin_apply]
  apply (PiLp.continuous_toLp 2 _).comp
  refine continuous_pi fun i => ?_
  have hval : Continuous (fun z : VacancySO3 × Space3 => z.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hi := (continuous_apply i : Continuous fun m : Matrix (Fin 3) (Fin 3) ℝ => m i).comp hval
  change Continuous (fun z : VacancySO3 × Space3 => ∑ j : Fin 3, z.1.val i j * z.2 j)
  exact continuous_finsetSum Finset.univ fun j _ =>
    ((continuous_apply j : Continuous fun v : Fin 3 → ℝ => v j).comp hi).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp continuous_snd)

private def restLorentz (g : VacancySO3) : Lorentz where
  L := (LinearEquiv.refl ℝ ℝ).prodCongr (spatial g).toLinearEquiv
  metric := by
    intro a b
    change -a.1 * b.1 + ⟪spatial g a.2, spatial g b.2⟫_ℝ = _
    rw [(spatial g).inner_map_map]
    rfl
  proper := by
    change LinearMap.det ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap
      (spatial g).toLinearEquiv.toLinearMap) = _
    rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul]
    exact (properRotation g).property
  future := zero_lt_one

private theorem lorentz_ext {A B : Lorentz} (h : A.L = B.L) : A = B := by
  cases A
  cases B
  cases h
  rfl

private theorem restLorentz_mul (a b : VacancySO3) :
    restLorentz (a*b) = composeBoost (restLorentz a) (restLorentz b) := by
  apply lorentz_ext
  apply LinearEquiv.ext
  intro z
  exact Prod.ext rfl (spatial_mul a b z.2)

private theorem restLorentz_one : restLorentz 1 = identityBoost := by
  apply lorentz_ext
  apply LinearEquiv.ext
  intro z
  exact Prod.ext rfl (spatial_one z.2)

private theorem restLorentz_continuous : Continuous (boostMatrix ∘ restLorentz) := by
  apply continuous_clm_apply.mpr
  intro z
  change Continuous (fun g => (z.1, spatial g z.2))
  exact continuous_const.prodMk (spatial_continuous.comp (continuous_id.prodMk continuous_const))

section Physical

variable {c : Constants} (X : Realized c)

private def actualSectors : Sectors X.H := ⟨X.F.wave, X.F.valid, X.F.inner, X.F.full⟩

private theorem expVec_eq {f : Amp} (hf : Amplitude f) :
    X.F.expVec f = (actualSectors X).expVec f := by
  apply (actualSectors X).ext
  intro n
  exact (X.F.exponential f hf n).trans (((actualSectors X).exponential hf n).symm)

private theorem boost_eq (A : Lorentz) :
    X.F.boost A = (actualSectors X).boost A := by
  apply unitaryOnTotal (actualSectors X).total
  rintro ⟨f, hf⟩
  change X.F.boost A ((actualSectors X).expVec f) =
    (actualSectors X).boost A ((actualSectors X).expVec f)
  rw [← expVec_eq X hf, X.F.helicity A f hf,
    expVec_eq X (transform_valid A hf), expVec_eq X hf, (actualSectors X).helicity A f hf]

private theorem charges_bounded_eq {f : Four → ℂ} (hf : IsBoundedBorel f) :
    X.F.charge.bounded f = ((actualSectors X).fock c.hbar).charge.bounded f := by
  let Y := (actualSectors X).fock c.hbar
  have hevent (D : Set Four) (hD : MeasurableSet D) : X.F.charge.P D = Y.charge.P D := by
    ext z
    apply (actualSectors X).ext
    intro n
    exact Filter.EventuallyEq.trans (X.F.particles D hD n z)
      (Filter.EventuallyEq.symm (Y.particles D hD n z))
  apply operatorDiag
  intro v
  rw [boundedDiag _ hf, boundedDiag _ hf]
  have hlaw : X.F.charge.law v = Y.charge.law v := by
    let := X.F.charge.finite v
    let := Y.charge.finite v
    apply finiteMeasureExt
    intro D hD
    rw [X.F.charge.mass v D hD, Y.charge.mass v D hD, hevent D hD]
  rw [hlaw]

/-- The actual Fock rotation, parametrized by the existing proper-rotation group. -/
def rotation (g : VacancySO3) : Unitary X.H X.H := X.F.boost (restLorentz g)

theorem rotation_mul (a b : VacancySO3) (v : X.H.E) :
    rotation X (a*b) v = rotation X a (rotation X b v) := by
  simp only [rotation, boost_eq X, restLorentz_mul, (actualSectors X).boost_compose]

theorem rotation_one (v : X.H.E) : rotation X 1 v = v := by
  simp only [rotation, restLorentz_one, boost_eq X, (actualSectors X).boost_identity]

theorem rotation_continuous (v : X.H.E) : Continuous (fun g => rotation X g v) := by
  simpa only [rotation, boost_eq X] using (actualSectors X).boost_continuous restLorentz_continuous v

/-- The spatial translation in comoving distance, with angular momentum
`(length/hbar) • q.2` for the original four-charge label `q`. -/
def translation (z : Space3) : Unitary X.H X.H :=
  (freeOrbit X.F c.quantum).V (0, (-c.length) • z)

private theorem translation_apply (z : Space3) (v : X.H.E) :
    translation X z v = X.F.charge.bounded (character c.hbar (0, (-c.length) • z)) v :=
  (freeOrbit X.F c.quantum).spectral _ _

private theorem translation_continuous (v : X.H.E) : Continuous fun z => translation X z v := by
  apply (freeOrbit X.F c.quantum).strong v |>.comp
  exact continuous_const.prodMk (continuous_id.const_smul (-c.length))

theorem rotation_translation (g : VacancySO3) (z : Space3) (v : X.H.E) :
    rotation X g (translation X z v) =
      translation X (spatial g z) (rotation X g v) := by
  have ht (z : Space3) (v : X.H.E) :
      translation X z v =
        (freeOrbit ((actualSectors X).fock c.hbar) c.quantum).V (0, (-c.length) • z) v := by
    rw [translation_apply, (freeOrbit _ c.quantum).spectral, charges_bounded_eq X (charBB _ _)]
  simp only [rotation, boost_eq X, ht, (actualSectors X).boost_translates c.quantum]
  change _ = _
  congr 2
  change (0, spatial g ((-c.length) • z)) = (0, (-c.length) • spatial g z)
  simp

private theorem rotation_integrable (v : X.H.E) :
    Integrable (fun g => rotation X g v) vacancySO3Haar :=
  (rotation_continuous X v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Haar projection of each original input column to the rotation-fixed space. -/
def singlet (v : X.H.E) : X.H.E := ∫ g, rotation X g v ∂vacancySO3Haar

theorem rotation_singlet (g : VacancySO3) (v : X.H.E) :
    rotation X g (singlet X v) = singlet X v := by
  change (unitaryOp (rotation X g)) (∫ k, rotation X k v ∂vacancySO3Haar) = _
  rw [← (unitaryOp (rotation X g)).integral_comp_comm (rotation_integrable X v)]
  simp only [unitaryOp, LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  simp_rw [← rotation_mul X]
  exact integral_mul_left_eq_self (fun k => rotation X k v) g

/-- Every time-axis-fixing proper Lorentz action fixes the projected column. -/
theorem boost_singlet (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (v : X.H.E) :
    X.F.boost A (singlet X v) = singlet X v := by
  let R := vacancyLorentzRotation A hA
  let g := vacancySpatialRotationMatrix R
  have he : (spatial g).toLinearEquiv.toLinearMap = R.val.toLinearEquiv.toLinearMap := by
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
    exact Prod.ext rfl (DFunLike.congr_fun he z.2)
  simpa only [rotation, hL] using rotation_singlet X g v

private theorem inner_singlet_fixed (v w : X.H.E) (hv : ∀ g, rotation X g v = v) :
    ⟪v, singlet X w⟫_ℂ = ⟪v, w⟫_ℂ := by
  rw [singlet, ← integral_inner (rotation_integrable X w)]
  have h (g : VacancySO3) : ⟪v, rotation X g w⟫_ℂ = ⟪v, w⟫_ℂ := by
    conv_lhs => rw [← hv g]
    exact (rotation X g).inner_map_map _ _
  simp [h]

theorem singlet_symmetric (v w : X.H.E) : ⟪v, singlet X w⟫_ℂ = ⟪singlet X v, w⟫_ℂ := by
  have h := congrArg conj (inner_singlet_fixed X (singlet X w) v (fun g => rotation_singlet X g w))
  rw [inner_conj_symm, inner_conj_symm] at h
  exact h.symm.trans (inner_singlet_fixed X (singlet X v) w (fun g => rotation_singlet X g v))

theorem singlet_idempotent (v : X.H.E) : singlet X (singlet X v) = singlet X v := by
  change (∫ g, rotation X g (singlet X v) ∂vacancySO3Haar) = singlet X v
  simp only [rotation_singlet, integral_const, measureReal_def,
    vacancySO3Haar_univ, ENNReal.toReal_one, one_smul]

private theorem movingRotation {T : Type*} [TopologicalSpace T]
    {g : T → VacancySO3} {v : T → X.H.E} (hg : Continuous g) (hv : Continuous v) :
    Continuous (fun t => rotation X (g t) (v t)) :=
  continuousAction _ (fun w => (rotation_continuous X w).comp hg) hv

private theorem movingTranslation {T : Type*} [TopologicalSpace T]
    {z : T → Space3} {v : T → X.H.E} (hz : Continuous z) (hv : Continuous v) :
    Continuous (fun t => translation X (z t) (v t)) :=
  continuousAction _ (fun w => (translation_continuous X w).comp hz) hv

private theorem spatial_inv_continuous :
    Continuous (fun q : VacancySO3 × Space3 => spatial q.1⁻¹ q.2) :=
  spatial_continuous.comp (continuous_fst.inv.prodMk continuous_snd)

private theorem averageDiagonal (v : X.H.E) (z : Space3) :
    (∫ g, ∫ k, ⟪v, rotation X g (translation X (spatial k⁻¹ z) v)⟫_ℂ
      ∂vacancySO3Haar ∂vacancySO3Haar) =
      ⟪singlet X v, translation X z (singlet X v)⟫_ℂ := by
  let f := fun q : VacancySO3 × VacancySO3 =>
    ⟪v, rotation X q.1 (translation X (spatial q.2⁻¹ z) v)⟫_ℂ
  have hf : Continuous f := continuous_const.inner
    (movingRotation X continuous_fst (movingTranslation X
      (spatial_inv_continuous.comp (continuous_snd.prodMk continuous_const)) continuous_const))
  have hI : Integrable f (vacancySO3Haar.prod vacancySO3Haar) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ g, ∫ k, f (g,k) ∂vacancySO3Haar ∂vacancySO3Haar) = _
  rw [integral_integral_swap hI]
  have hdiag (k : VacancySO3) :
      (∫ g, f (g,k) ∂vacancySO3Haar) =
        ⟪singlet X v, translation X z (rotation X k v)⟫_ℂ := by
    dsimp only [f]
    rw [integral_inner (rotation_integrable X _), ← singlet, singlet_symmetric]
    rw [← (rotation X k).inner_map_map, rotation_singlet, rotation_translation]
    rw [← spatial_mul, mul_inv_cancel, spatial_one]
  simp only [hdiag]
  have hc : Integrable (fun k => translation X z (rotation X k v)) vacancySO3Haar :=
    (unitaryOp (translation X z)).integrable_comp (rotation_integrable X v)
  rw [integral_inner hc]
  change ⟪singlet X v, ∫ k, (unitaryOp (translation X z)) (rotation X k v)
    ∂vacancySO3Haar⟫_ℂ = _
  rw [(unitaryOp (translation X z)).integral_comp_comm (rotation_integrable X v)]
  rfl

/-- The Fourier frequency is the dimensionless angular momentum divided by
`2π`. The PVM is a marginal of the original joint four-charge PVM. -/
def momentumFrequency (q : Four) : Space3 :=
  ((c.length / c.hbar) / (2 * Real.pi)) • q.2

private theorem frequency_measurable : Measurable (momentumFrequency (c := c)) := by
  unfold momentumFrequency
  fun_prop

def momentumPVM : PVM X.H Space3 :=
  marginal X.F.charge (frequency_measurable (c := c))

private def angle (z k : Space3) : ℝ := 2 * Real.pi * ⟪z, k⟫_ℝ

private def momentumCharacter (z k : Space3) : ℂ :=
  Complex.exp (Complex.ofReal (angle z k) * Complex.I)

private theorem momentumCharacter_bb (z : Space3) : IsBoundedBorel (momentumCharacter z) := by
  refine ⟨by unfold momentumCharacter angle; fun_prop, 1, ?_⟩
  exact fun k => (Complex.norm_exp_ofReal_mul_I _).le

theorem translation_cosine (v : X.H.E) (z : Space3) :
    (⟪v, translation X z v⟫_ℂ).re =
      ∫ k, Real.cos (2 * Real.pi * ⟪z, k⟫_ℝ) ∂(momentumPVM X).law v := by
  have he : momentumCharacter z ∘ momentumFrequency (c := c) =
      character c.hbar (0, (-c.length) • z) := by
    funext q
    simp only [Function.comp_apply, momentumCharacter, angle, momentumFrequency, character,
      zero_mul, zero_sub, real_inner_smul_left, real_inner_smul_right, neg_mul, neg_neg]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    rw [mul_comm Complex.I]
    congr 2
    field_simp [hpi, c.quantum.ne']
  rw [translation_apply, ← he, ← marginalBounded _ frequency_measurable (momentumCharacter_bb z),
    boundedDiag _ (momentumCharacter_bb z)]
  let μ := (momentumPVM X).law v
  let _ : IsFiniteMeasure μ := (momentumPVM X).finite v
  have hI : Integrable (momentumCharacter z) μ :=
    Integrable.of_bound (momentumCharacter_bb z).1.aestronglyMeasurable 1
      (ae_of_all _ fun k => (Complex.norm_exp_ofReal_mul_I (angle z k)).le)
  change (∫ k, momentumCharacter z k ∂μ).re = _
  have hR : (∫ k, (momentumCharacter z k).re ∂μ) =
      (∫ k, momentumCharacter z k ∂μ).re := integral_re hI
  rw [← hR]
  exact integral_congr_ae (ae_of_all _ fun k => by simp [momentumCharacter, angle, Complex.exp_re])

variable {ι : Type*} [Fintype ι]

/-- Real normalized trace of the original translation followed by a proper
rotation on the finite family. For an orthonormal family this is the normalized
trace of the compressed motion operator. -/
def rotationTrace (v : ι → X.H.E) (q : VacancySO3 × Space3) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ *
    ∑ i, (⟪v i, rotation X q.1 (translation X q.2 (v i))⟫_ℂ).re

theorem rotationTrace_continuous (v : ι → X.H.E) : Continuous (rotationTrace X v) := by
  unfold rotationTrace
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
  exact Complex.continuous_re.comp (continuous_const.inner
    (movingRotation X continuous_fst (movingTranslation X continuous_snd continuous_const)))

theorem rotationTrace_norm (v : ι → X.H.E) (hv : ∀ i, ‖v i‖ = 1)
    (q : VacancySO3 × Space3) : ‖rotationTrace X v q‖ ≤ 1 := by
  have h (i : ι) : ‖(⟪v i, rotation X q.1 (translation X q.2 (v i))⟫_ℂ).re‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    apply (Complex.abs_re_le_norm _).trans
    simpa only [(rotation X q.1).norm_map, (translation X q.2).norm_map, hv, one_mul]
      using (norm_inner_le_norm (𝕜 := ℂ) (v i) (rotation X q.1 (translation X q.2 (v i))))
  rw [rotationTrace, norm_mul, norm_inv, Real.norm_natCast]
  calc
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, (1 : ℝ) := by
      gcongr
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h i)
    _ ≤ 1 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      by_cases hi : (Fintype.card ι : ℝ) = 0
      · simp [hi]
      · rw [inv_mul_cancel₀ hi]

/-- Additional Haar average of the translation direction at fixed input
rotation and translation coordinate. -/
def directionTrace (v : ι → X.H.E) (q : VacancySO3 × Space3) : ℝ :=
  ∫ k, rotationTrace X v (q.1, spatial k⁻¹ q.2) ∂vacancySO3Haar

private theorem direction_integrand_continuous (v : ι → X.H.E) :
    Continuous (fun z : (VacancySO3 × Space3) × VacancySO3 =>
      rotationTrace X v (z.1.1, spatial z.2⁻¹ z.1.2)) :=
  (rotationTrace_continuous X v).comp
    (continuous_fst.fst.prodMk
      (spatial_inv_continuous.comp (continuous_snd.prodMk continuous_fst.snd)))

theorem directionTrace_measurable (v : ι → X.H.E) : Measurable (directionTrace X v) :=
  (direction_integrand_continuous X v).stronglyMeasurable.integral_prod_right'.measurable

theorem directionTrace_norm (v : ι → X.H.E) (hv : ∀ i, ‖v i‖ = 1)
    (q : VacancySO3 × Space3) : ‖directionTrace X v q‖ ≤ 1 := by
  apply (norm_integral_le_integral_norm (μ := vacancySO3Haar)
    (f := fun k => rotationTrace X v (q.1, spatial k⁻¹ q.2))).trans
  have hI : Integrable (fun k => rotationTrace X v (q.1, spatial k⁻¹ q.2)) vacancySO3Haar :=
    ((direction_integrand_continuous X v).comp
      (continuous_const (y := q) |>.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  simpa using integral_mono hI.norm (integrable_const (1 : ℝ))
    (fun k => rotationTrace_norm X v hv (q.1, spatial k⁻¹ q.2))

/-- The finite positive spectral law is the normalized sum of the spectral
measures of the Haar-projected columns. -/
def singletMomentumLaw (v : ι → X.H.E) : Measure Space3 :=
  ENNReal.ofReal (Fintype.card ι : ℝ)⁻¹ • ∑ i, (momentumPVM X).law (singlet X (v i))

instance singletMomentumLaw_finite (v : ι → X.H.E) : IsFiniteMeasure (singletMomentumLaw X v) := by
  constructor
  rw [singletMomentumLaw, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.mpr fun i _ => ?_)
  let := (momentumPVM X).finite (singlet X (v i))
  exact measure_lt_top _ _

theorem directionTrace_cosine (v : ι → X.H.E) (z : Space3) :
    (∫ g, directionTrace X v (g,z) ∂vacancySO3Haar) =
      ∫ k, Real.cos (2 * Real.pi * ⟪z, k⟫_ℝ) ∂singletMomentumLaw X v := by
  let f (i : ι) (q : VacancySO3 × VacancySO3) :=
    ⟪v i, rotation X q.1 (translation X (spatial q.2⁻¹ z) (v i))⟫_ℂ
  have hf (i : ι) : Continuous (f i) := continuous_const.inner
    (movingRotation X continuous_fst (movingTranslation X
      (spatial_inv_continuous.comp (continuous_snd.prodMk continuous_const)) continuous_const))
  have hI (i : ι) : Integrable (f i) (vacancySO3Haar.prod vacancySO3Haar) :=
    (hf i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIn (g : VacancySO3) (i : ι) : Integrable (fun k => f i (g,k)) vacancySO3Haar :=
    ((hf i).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hOut (i : ι) : Integrable (fun g => ∫ k, (f i (g,k)).re ∂vacancySO3Haar)
      vacancySO3Haar := (Complex.reCLM.integrable_comp (hI i)).integral_prod_left
  have hdiag (i : ι) : (∫ g, ∫ k, (f i (g,k)).re ∂vacancySO3Haar ∂vacancySO3Haar) =
      (⟪singlet X (v i), translation X z (singlet X (v i))⟫_ℂ).re := by
    simp_rw [fun g => show (∫ k, (f i (g,k)).re ∂vacancySO3Haar) =
        (∫ k, f i (g,k) ∂vacancySO3Haar).re from integral_re (hIn g i)]
    exact (integral_re (hI i).integral_prod_left).trans
      (congrArg Complex.re (averageDiagonal X (v i) z))
  change (∫ g, ∫ k, (Fintype.card ι : ℝ)⁻¹ * ∑ i, (f i (g,k)).re
    ∂vacancySO3Haar ∂vacancySO3Haar) = _
  have hsum (g : VacancySO3) :
      (∫ k, ∑ i, (f i (g,k)).re ∂vacancySO3Haar) =
        ∑ i, ∫ k, (f i (g,k)).re ∂vacancySO3Haar :=
    integral_finsetSum Finset.univ (fun i _ => Complex.reCLM.integrable_comp (hIn g i))
  simp_rw [integral_const_mul, hsum, integral_finsetSum Finset.univ (fun i _ => hOut i),
    hdiag, translation_cosine]
  rw [singletMomentumLaw, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    integral_finsetSum_measure]
  · rfl
  intro i _
  let := (momentumPVM X).finite (singlet X (v i))
  exact Integrable.of_bound (show Measurable
    (fun k : Space3 => Real.cos (2 * Real.pi * ⟪z, k⟫_ℝ)) by
      fun_prop).aestronglyMeasurable 1 (ae_of_all _ fun k => by
      simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (2 * Real.pi * ⟪z, k⟫_ℝ))

/-- Inserting the direction average preserves integration against any
Lebesgue-integrable rotation-invariant translation kernel. -/
theorem directionTrace_integral (v : ι → X.H.E) (hv : ∀ i, ‖v i‖ = 1)
    {a : Space3 → ℝ} (ha : Integrable a volume)
    (hrot : ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) z, a (R z) = a z) :
    (∫ q, directionTrace X v q * a q.2 ∂(vacancySO3Haar.prod volume)) =
      ∫ q, rotationTrace X v q * a q.2 ∂(vacancySO3Haar.prod volume) := by
  let μ := vacancySO3Haar
  let ν := μ.prod (volume : Measure Space3)
  let f := fun q : (VacancySO3 × Space3) × VacancySO3 =>
    rotationTrace X v (q.1.1, spatial q.2⁻¹ q.1.2) * a q.1.2
  have haν : Integrable (fun q : VacancySO3 × Space3 => a q.2) ν := ha.comp_snd μ
  have hf : Integrable f (ν.prod μ) :=
    (haν.comp_fst μ).bdd_mul (direction_integrand_continuous X v).aestronglyMeasurable
      (ae_of_all _ fun q => rotationTrace_norm X v hv _)
  have hRaw : Integrable (fun q => rotationTrace X v q * a q.2) ν :=
    haν.bdd_mul (rotationTrace_continuous X v).aestronglyMeasurable
      (ae_of_all _ (rotationTrace_norm X v hv))
  have hInv (k : VacancySO3) :
      (∫ q, f (q,k) ∂ν) = ∫ q, rotationTrace X v q * a q.2 ∂ν := by
    have hJ : Integrable (fun q => f (q,k)) ν :=
      haν.bdd_mul ((direction_integrand_continuous X v).comp
        (continuous_id.prodMk continuous_const)).aestronglyMeasurable
          (ae_of_all _ fun q => rotationTrace_norm X v hv _)
    rw [integral_prod _ hJ, integral_prod _ hRaw]
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    simp only [f]
    let R := spatial k⁻¹
    calc
      _ = ∫ z : Space3, rotationTrace X v (g, R z) * a (R z) := by
        simp only [hrot, R]
      _ = _ := R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
        (fun z => rotationTrace X v (g,z) * a z)
  change (∫ q, (∫ k, rotationTrace X v (q.1, spatial k⁻¹ q.2) ∂μ) * a q.2 ∂ν) = _
  simp_rw [← integral_mul_const]
  change (∫ q, ∫ k, f (q,k) ∂μ ∂ν) = _
  rw [integral_integral_swap hf]
  simp only [hInv, integral_const, measureReal_def, μ, vacancySO3Haar_univ,
    ENNReal.toReal_one, one_smul]
  rfl

/-- The two original rotation-inserted momentum-filter integrals use the same
positive spectral law of the projected columns. The second inserts the
squared dimensionless angular momentum `(2π)² ‖k‖²`. -/
theorem rotationTrace_spectral (v : ι → X.H.E) (hv : ∀ i, ‖v i‖ = 1)
    {r : ℝ} (hr : 0 < r) :
    let w := fun k => ‖𝓕 (fun x => (PressureFillingMomentumBump.momentumBump r x : ℂ)) k‖ ^ 2
    let ρ := singletMomentumLaw X v
    let ν := vacancySO3Haar.prod (volume : Measure Space3)
    (∫ q, rotationTrace X v q * PressureFillingMomentumTrace.momentumWeight r q.2 ∂ν) =
      (∫ k, w k ∂ρ) ∧
    (∫ q, rotationTrace X v q * PressureFillingMomentumTrace.momentumMomentWeight r q.2 ∂ν) =
      ∫ k, (2 * Real.pi) ^ 2 * ‖k‖ ^ 2 * w k ∂ρ := by
  obtain ⟨hD, hN⟩ := PressureFillingMomentumTrace.momentumTrace_spectral vacancySO3Haar
    (directionTrace_measurable X v) (directionTrace_norm X v hv) (singletMomentumLaw X v)
    (directionTrace_cosine X v) hr
  rw [directionTrace_integral X v hv (PressureFillingMomentumTrace.momentumWeight_integrable hr)
    (PressureFillingMomentumTrace.momentumWeight_isometry r)] at hD
  rw [directionTrace_integral X v hv
    (PressureFillingMomentumTrace.momentumMomentWeight_integrable hr)
    (PressureFillingMomentumTrace.momentumMomentWeight_isometry r)] at hN
  exact ⟨hD, hN⟩

/-- The lower bound on the original rotation-inserted trace gives a positive
spectral weight and a normalized spectral moment bound. Both use the same
singlet-projected law. -/
theorem rotationTrace_spectral_normalized (v : ι → X.H.E) (hv : ∀ i, ‖v i‖ = 1)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 ≤ ε)
    (hneg : ∀ q, ‖q.2‖ < 2 * r → -ε ≤ rotationTrace X v q)
    {U : Set (VacancySO3 × Space3)} (hU : MeasurableSet U)
    (hlarge : ∀ q ∈ U, 1 / 2 ≤ rotationTrace X v q) {L : ℝ} (hL : 0 < L)
    (hsmall : L ≤ (1 / 2) *
      (∫ q in U, PressureFillingMomentumTrace.momentumWeight r q.2
        ∂(vacancySO3Haar.prod volume)) -
      ε * (∫ z, PressureFillingMomentumTrace.momentumWeight r z)) :
    let w := fun k => ‖𝓕 (fun x => (PressureFillingMomentumBump.momentumBump r x : ℂ)) k‖ ^ 2
    let ρ := singletMomentumLaw X v
    let D := ∫ k, w k ∂ρ
    let N := ∫ k, (2 * Real.pi) ^ 2 * ‖k‖ ^ 2 * w k ∂ρ
    let C := 324 * r⁻¹ ^ 2
    L ≤ D ∧ N / D ≤ C + ε * C * (∫ z, PressureFillingMomentumTrace.momentumWeight r z) / D := by
  obtain ⟨hD, hN⟩ := rotationTrace_spectral X v hv hr
  have h := PressureFillingMomentumTrace.momentumTrace_normalized vacancySO3Haar hr hε
    (rotationTrace_continuous X v).measurable (rotationTrace_norm X v hv) hneg hU hlarge hL hsmall
  dsimp only at h
  rw [hD, hN] at h
  exact ⟨h.1, h.2.2.1⟩

end Physical

end QG.Scalar.Binding.PressureFillingNeutralSpectral
