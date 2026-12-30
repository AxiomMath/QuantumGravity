import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylConjugateMotion
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylHilbert

/-! Exact covariance of the scalar plus transverse-traceless filling gate. -/

noncomputable section

open Filter FourierTransform Function Set
open MeasureTheory hiding average
open QG.ScalarModel (Axis Space3 Component Fibre Screen sc tt)
open QG.Boson.TensorTests
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace Matrix SchwartzMap Topology

namespace QG.Scalar.Binding.PressureFillingGateCovariance

open PressureFillingSemiclassical (Spatial radialGate)
open PressureFillingWeylConjugateMotion (positionMotion positionConjugation)
open PressureFillingWeylHilbert (ComponentSpace componentOperator componentOperator_apply)
open PressureFillingWeylPhaseVolume
open PressureFillingWeylTraceRemainder (HasMomentumMultiplier fillingTT_gate)
open private average from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylProduct
open private plane momentumSquare tensorCoeff from QG.Boson.TensorTests.Screen
open private positionMotion_ae positionConjugation_ae motion_measurePreserving
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylConjugateMotion
open private boundedMultiplier boundedMultiplier_read from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylHilbert

private abbrev μ : Measure Space3 := volume
private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private def axisVector (i : Axis) : Space3 := PiLp.single 2 i 1

private def rotationEntry (R : Space3 ≃ₗᵢ[ℝ] Space3) (i j : Axis) : ℝ := R (axisVector j) i

private theorem inner_axisVector (i : Axis) (x : Space3) :
    ⟪axisVector i,x⟫_ℝ = x i := by
  simp [PiLp.inner_apply, axisVector, PiLp.single_apply]

private theorem rotationEntry_symm (R : Space3 ≃ₗᵢ[ℝ] Space3) (i j : Axis) :
    rotationEntry R i j = rotationEntry R.symm j i := by
  rw [rotationEntry, rotationEntry, ← inner_axisVector i, ← inner_axisVector j,
    ← R.inner_map_map (axisVector j) (R.symm (axisVector i)), R.apply_symm_apply,
    real_inner_comm]

private theorem rotationEntry_columns (R : Space3 ≃ₗᵢ[ℝ] Space3) (r s : Axis) :
    (∑ i, (rotationEntry R i r : ℂ) * (rotationEntry R i s : ℂ)) = if r = s then 1 else 0 := by
  have h : (∑ i, rotationEntry R i r * rotationEntry R i s) = if r = s then 1 else 0 := by
    have he : axisVector s r = if r = s then 1 else 0 := by
      simp [axisVector, PiLp.single_apply]
    rw [← he, ← inner_axisVector r (axisVector s), ← R.inner_map_map, PiLp.inner_apply]
    simp only [rotationEntry, Real.inner_apply]
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal,
    Complex.ofReal_zero, Complex.ofReal_one] using congrArg Complex.ofReal h

private theorem rotationEntry_contract (R : Space3 ≃ₗᵢ[ℝ] Space3) (k : Space3) (r : Axis) :
    (∑ i, ((R k) i : ℂ) * (rotationEntry R i r : ℂ)) = (k r : ℂ) := by
  have h : (∑ i, (R k) i * rotationEntry R i r) = k r := by
    rw [← inner_axisVector r, ← R.inner_map_map, PiLp.inner_apply]
    simp only [rotationEntry, Real.inner_apply, mul_comm]
  exact_mod_cast h

/-- The spatial orthogonal map acts on both Cartesian tensor indices and
fixes the scalar component. -/
def componentRotation (R : Space3 ≃ₗᵢ[ℝ] Space3) : Matrix Component Component ℂ
  | .inl (i,j), .inl (r,s) => (rotationEntry R i r * rotationEntry R j s : ℝ)
  | .inr _, .inr _ => 1
  | _, _ => 0

private theorem componentRotation_adjoint (R : Space3 ≃ₗᵢ[ℝ] Space3) :
    (componentRotation R).conjTranspose = componentRotation R.symm := by
  ext a b
  rcases a with ⟨i,j⟩ | a <;> rcases b with ⟨r,s⟩ | b
  · change conj ((rotationEntry R r i * rotationEntry R s j : ℝ) : ℂ) =
      (rotationEntry R.symm i r * rotationEntry R.symm j s : ℝ)
    rw [Complex.conj_ofReal, rotationEntry_symm R r i, rotationEntry_symm R s j]
  all_goals simp [Matrix.conjTranspose, componentRotation]

private theorem componentRotation_tt (R : Space3 ≃ₗᵢ[ℝ] Space3) (v : Fibre) (i j : Axis) :
    (componentRotation R).mulVec v (tt i j) =
      ∑ r, ∑ s, (rotationEntry R i r : ℂ) * (rotationEntry R j s : ℂ) * v (tt r s) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, componentRotation, tt]

private theorem componentRotation_sc (R : Space3 ≃ₗᵢ[ℝ] Space3) (v : Fibre) :
    (componentRotation R).mulVec v sc = v sc := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, componentRotation, sc]

theorem componentRotation_screen (R : Space3 ≃ₗᵢ[ℝ] Space3) {k : Space3} {v : Fibre}
    (hv : Screen k v) : Screen (R k) ((componentRotation R).mulVec v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp only [componentRotation_tt]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    rw [hv.1 s r, mul_comm (rotationEntry R j s : ℂ) (rotationEntry R i r : ℂ)]
  · simp only [componentRotation_tt]
    calc
      _ = ∑ r, ∑ s, (∑ i, (rotationEntry R i r : ℂ) * (rotationEntry R i s : ℂ)) *
          v (tt r s) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
      _ = ∑ r, v (tt r r) := by simp [rotationEntry_columns, ite_mul]
      _ = 0 := hv.2.1
  · intro j
    simp only [componentRotation_tt, Finset.mul_sum]
    calc
      _ = ∑ s, ∑ r, (rotationEntry R j s : ℂ) *
          (∑ i, ((R k) i : ℂ) * (rotationEntry R i r : ℂ)) * v (tt r s) := by
        rw [Finset.sum_comm]
        conv_lhs =>
          enter [2, r]
          rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by
        simp_rw [rotationEntry_contract, mul_assoc, ← Finset.mul_sum, hv.2.2, mul_zero,
          Finset.sum_const_zero]

private def fibrePair (v w : Fibre) : ℂ := ∑ a, conj (v a) * w a

private theorem fibrePair_mulVec (A : Matrix Component Component ℂ) (v w : Fibre) :
    fibrePair (A.mulVec v) w = fibrePair v (A.conjTranspose.mulVec w) := by
  unfold fibrePair
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Complex.star_def,
    map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem screen_ext {k : Space3} (hk : k ≠ 0) {v w : Fibre}
    (hv : Screen k v) (hw : Screen k w)
    (h : ∀ z, Screen k z → fibrePair v z = fibrePair w z) : v = w := by
  funext i
  have he (f : Fibre) (hf : Screen k f) : conj (fibrePair f (screenCoordinate i k)) = f i := by
    rw [← screenCoordinate_pair hk hf i]
    simp [fibrePair, map_mul, mul_comm]
  rw [← he v hv, ← he w hw, h _ (screenCoordinate_screen i k)]

/-- The orthogonal tensor rotation intertwines the literal screen projection. -/
theorem scalarTTProjection_rotation (R : Space3 ≃ₗᵢ[ℝ] Space3) (k : Space3) :
    scalarTTProjection (R k) * componentRotation R = componentRotation R * scalarTTProjection k := by
  apply Matrix.mulVec_injective
  funext v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  by_cases hk : k = 0
  · subst k
    rw [map_zero]
    have hs (u : Fibre) : (scalarTTProjection 0).mulVec u sc = u sc := by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, scalarTTProjection, screenCoordinate, sc]
    have ht (u : Fibre) (i j : Axis) : (scalarTTProjection 0).mulVec u (tt i j) = 0 := by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, scalarTTProjection, screenCoordinate, tt]
    funext a
    rcases a with ⟨i,j⟩ | ⟨⟩
    · change (scalarTTProjection 0).mulVec ((componentRotation R).mulVec v) (tt i j) =
        (componentRotation R).mulVec ((scalarTTProjection 0).mulVec v) (tt i j)
      simp only [ht, componentRotation_tt, mul_zero, Finset.sum_const_zero]
    · change (scalarTTProjection 0).mulVec ((componentRotation R).mulVec v) sc =
        (componentRotation R).mulVec ((scalarTTProjection 0).mulVec v) sc
      simp only [hs, componentRotation_sc]
  · have hR : R k ≠ 0 := fun h => hk (R.injective (h.trans (map_zero R).symm))
    apply screen_ext hR (scalarTTProjection_screen _ _)
      (componentRotation_screen R (scalarTTProjection_screen _ _))
    intro z hz
    have hback : Screen k ((componentRotation R.symm).mulVec z) := by
      simpa only [R.symm_apply_apply] using componentRotation_screen R.symm hz
    have hfix₁ : (scalarTTProjection (R k)).mulVec z = z :=
      scalarTTProjection_fixes_screen hR hz
    have hfix₂ : (scalarTTProjection k).mulVec ((componentRotation R.symm).mulVec z) =
        (componentRotation R.symm).mulVec z := scalarTTProjection_fixes_screen hk hback
    change fibrePair ((scalarTTProjection (R k)).mulVec ((componentRotation R).mulVec v)) z =
      fibrePair ((componentRotation R).mulVec ((scalarTTProjection k).mulVec v)) z
    calc
      _ = fibrePair ((componentRotation R).mulVec v) z := by
        rw [fibrePair_mulVec (scalarTTProjection (R k)), (scalarTTProjection_hermitian (R k)).eq, hfix₁]
      _ = fibrePair v ((componentRotation R.symm).mulVec z) := by
        rw [fibrePair_mulVec (componentRotation R), componentRotation_adjoint]
      _ = _ := by
        rw [fibrePair_mulVec (componentRotation R), componentRotation_adjoint,
          fibrePair_mulVec (scalarTTProjection k), (scalarTTProjection_hermitian k).eq, hfix₂]

theorem fillingTT_gate_rotation (R : Space3 ≃ₗᵢ[ℝ] Space3) (α β d : ℝ) (k : Space3) :
    fillingTT_gate α β d (R k) * componentRotation R =
      componentRotation R * fillingTT_gate α β d k := by
  rw [fillingTT_gate, fillingTT_gate, R.norm_map, smul_mul_assoc, mul_smul_comm,
    scalarTTProjection_rotation]

theorem fillingTT_gate_reflection (α β d : ℝ) (k : Space3) (i j : Component) :
    conj (fillingTT_gate α β d (-k) i j) = fillingTT_gate α β d k i j := by
  have hn : momentumSquare (-k) = momentumSquare k := by simp [momentumSquare]
  have hp (i j : Axis) : plane (-k) i j = plane k i j := by simp [plane, hn, neg_div, sub_eq_add_neg]
  have hT (x y i j : Axis) : tensorCoeff (-k) x y i j = tensorCoeff k x y i j := by
    simp only [tensorCoeff, hp]
  rcases i with ⟨x,y⟩ | a <;> rcases j with ⟨i,j⟩ | b
  all_goals
    by_cases hk : k = 0 <;>
      simp [fillingTT_gate, scalarTTProjection, screenCoordinate, hT, hk, Matrix.smul_apply, smul_eq_mul]

def translationPhase (y p : Space3) : ℂ :=
  Complex.exp (↑(-2 * Real.pi * ⟪y,p⟫_ℝ) * Complex.I)

private theorem translationPhase_continuous (y : Space3) : Continuous (translationPhase y) := by
  unfold translationPhase
  fun_prop

private theorem translationPhase_norm (y p : Space3) : ‖translationPhase y p‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem fourier_motion_fun (f : Space3 → ℂ) (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (y p : Space3) :
    𝓕 (fun x => f (R.symm (x-y))) p = translationPhase y p * 𝓕 f (R.symm p) := by
  let D (x : Space3) := translationPhase x (R.symm p) * f x
  have hme : MeasurableEmbedding (fun x : Space3 => R.symm (x-y)) :=
    ((Homeomorph.subRight y).trans R.symm.toHomeomorph).measurableEmbedding
  calc
    _ = translationPhase y p * ∫ x, D (R.symm (x-y)) := by
      rw [Real.fourier_eq', ← integral_const_mul]
      apply integral_congr_ae
      apply ae_of_all
      intro x
      change translationPhase x p * f (R.symm (x-y)) =
        translationPhase y p * (translationPhase (R.symm (x-y)) (R.symm p) * f (R.symm (x-y)))
      rw [← mul_assoc]
      congr 1
      have hi : ⟪x,p⟫_ℝ = ⟪y,p⟫_ℝ + ⟪R.symm (x-y),R.symm p⟫_ℝ := by
        rw [R.symm.inner_map_map, inner_sub_left]
        ring
      unfold translationPhase
      rw [hi, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    _ = _ := by rw [(motion_measurePreserving R y).integral_comp hme D, Real.fourier_eq']; rfl

private theorem fourier_conjugate_fun (f : Space3 → ℂ) (p : Space3) :
    𝓕 (fun x => conj (f x)) p = conj (𝓕 f (-p)) := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp [smul_eq_mul, ← Complex.exp_conj, map_ofNat]

private def spectralMotion (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3) : Spatial →L[ℂ] Spatial :=
  (boundedMultiplier (translationPhase_continuous y).measurable zero_le_one
    (fun p => (translationPhase_norm y p).le)).comp (positionMotion R 0).toContinuousLinearMap

private theorem spectralMotion_ae (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3) (u : Spatial) :
    (spectralMotion R y u : Space3 → ℂ) =ᵐ[μ] fun p => translationPhase y p * u (R.symm p) := by
  have h := boundedMultiplier_read (translationPhase_continuous y).measurable zero_le_one
    (fun p => (translationPhase_norm y p).le) (positionMotion R 0 u)
  filter_upwards [h, positionMotion_ae R 0 u] with p h₁ h₂
  change _ = u (R.symm (p-0)) at h₂
  change spectralMotion R y u p = _ at h₁
  rw [h₁, h₂, sub_zero]

private def moveTest (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3) (f : 𝓢(Space3, ℂ)) : 𝓢(Space3, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (g := fun x => x-y)
    (Function.HasTemperateGrowth.id.sub (Function.HasTemperateGrowth.const y))
    (by simpa only [sub_eq_add_neg] using (isometry_add_right (-y)).antilipschitzWith)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ R.symm.toContinuousLinearEquiv f)

private theorem motion_toLp (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3) (f : 𝓢(Space3, ℂ)) :
    positionMotion R y (f.toLp 2 μ) = (moveTest R y f).toLp 2 μ := by
  apply Lp.ext
  filter_upwards [positionMotion_ae R y (f.toLp 2 μ),
    (motion_measurePreserving R y).quasiMeasurePreserving.ae (f.coeFn_toLp 2 μ),
    (moveTest R y f).coeFn_toLp 2 μ] with p h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  rfl

private theorem fourier_positionMotion_eq (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3) (u : Spatial) :
    (𝓕 (positionMotion R y u) : Spatial) = spectralMotion R y (𝓕 u) := by
  let F := Lp.fourierTransformₗᵢ Space3 ℂ
  change F (positionMotion R y u) = spectralMotion R y (F u)
  apply (SchwartzMap.denseRange_toLpCLM (E := Space3) (F := ℂ) (μ := μ)
    (p := 2) ENNReal.ofNat_ne_top).induction_on (p := fun v =>
      F (positionMotion R y v) = spectralMotion R y (F v)) u
  · exact isClosed_eq (F.continuous.comp (positionMotion R y).continuous)
      ((spectralMotion R y).continuous.comp F.continuous)
  intro f
  change (𝓕 (positionMotion R y (f.toLp 2 μ)) : Spatial) = spectralMotion R y (𝓕 (f.toLp 2 μ))
  rw [motion_toLp, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [(𝓕 (moveTest R y f)).coeFn_toLp 2 μ,
    spectralMotion_ae R y ((𝓕 f).toLp 2 μ),
    R.symm.measurePreserving.quasiMeasurePreserving.ae ((𝓕 f).coeFn_toLp 2 μ)] with p h₁ h₂ h₃
  rw [h₁, h₂, h₃, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  exact fourier_motion_fun f R y p

/-- A rotation pulls back the momentum by its inverse, and translation
contributes precisely the Fourier phase. -/
theorem fourier_positionMotion_ae (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3) (u : Spatial) :
    (𝓕 (positionMotion R y u) : Spatial) =ᵐ[μ] fun p =>
      translationPhase y p * (𝓕 u : Spatial) (R.symm p) := by
  rw [fourier_positionMotion_eq]
  exact spectralMotion_ae R y (𝓕 u)

private def positionMate : Spatial →L[ℝ] Spatial :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 μ

private theorem positionMate_ae (u : Spatial) :
    (positionMate u : Space3 → ℂ) =ᵐ[μ] fun x => conj (u x) :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLpL u

private theorem positionMate_eq (u : Spatial) : positionMate u = positionConjugation u :=
  Lp.ext ((positionMate_ae u).trans (positionConjugation_ae u).symm)

private def reflectPosition : Spatial →ₗᵢ[ℂ] Spatial :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : Space3 => -x) (Measure.measurePreserving_neg μ)

private theorem spectralMate_ae (u : Spatial) :
    (positionMate (reflectPosition u) : Space3 → ℂ) =ᵐ[μ] fun p => conj (u (-p)) := by
  filter_upwards [positionMate_ae (reflectPosition u),
    Lp.coeFn_compMeasurePreserving u (Measure.measurePreserving_neg μ)] with x h₁ h₂
  change reflectPosition u x = u (-x) at h₂
  rw [h₁, h₂]

private def conjugateTest (f : 𝓢(Space3, ℂ)) : 𝓢(Space3, ℂ) :=
  SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap f

private theorem conjugation_toLp (f : 𝓢(Space3, ℂ)) :
    positionMate (f.toLp 2 μ) = (conjugateTest f).toLp 2 μ := by
  apply Lp.ext
  filter_upwards [positionMate_ae (f.toLp 2 μ), f.coeFn_toLp 2 μ, (conjugateTest f).coeFn_toLp 2 μ]
    with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  rfl

private theorem fourier_positionMate_eq (u : Spatial) :
    (𝓕 (positionMate u) : Spatial) = positionMate (reflectPosition (𝓕 u)) := by
  let F := Lp.fourierTransformₗᵢ Space3 ℂ
  change F (positionMate u) = positionMate (reflectPosition (F u))
  apply (SchwartzMap.denseRange_toLpCLM (E := Space3) (F := ℂ) (μ := μ)
    (p := 2) ENNReal.ofNat_ne_top).induction_on (p := fun v =>
      F (positionMate v) = positionMate (reflectPosition (F v))) u
  · exact isClosed_eq (F.continuous.comp positionMate.continuous)
      (positionMate.continuous.comp (reflectPosition.continuous.comp F.continuous))
  intro f
  change (𝓕 (positionMate (f.toLp 2 μ)) : Spatial) = positionMate (reflectPosition (𝓕 (f.toLp 2 μ)))
  rw [conjugation_toLp, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [(𝓕 (conjugateTest f)).coeFn_toLp 2 μ, spectralMate_ae ((𝓕 f).toLp 2 μ),
    (Measure.measurePreserving_neg μ).quasiMeasurePreserving.ae ((𝓕 f).coeFn_toLp 2 μ)] with p h₁ h₂ h₃
  rw [h₁, h₂, h₃, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  exact fourier_conjugate_fun f p

/-- Complex conjugation in position is the reflected Fourier conjugation. -/
theorem fourier_positionConjugation_ae (u : Spatial) :
    (𝓕 (positionConjugation u) : Spatial) =ᵐ[μ] fun p => conj ((𝓕 u : Spatial) (-p)) := by
  rw [← positionMate_eq, fourier_positionMate_eq]
  exact spectralMate_ae (𝓕 u)

/-- The rotating tensor indices and the spatial pullback act together on the
ten-component position Hilbert space. -/
def componentMotion (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3) :
    ComponentSpace Component →L[ℂ] ComponentSpace Component :=
  componentOperator (fun i j => componentRotation R i j • (positionMotion R y).toContinuousLinearMap)

/-- The real mate conjugates every Cartesian position component. -/
def componentRealMate : ComponentSpace Component →L[ℝ] ComponentSpace Component :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => positionMate.comp (PiLp.proj 2 _ i))

theorem componentRealMate_apply (v : ComponentSpace Component) (i : Component) :
    componentRealMate v i = positionConjugation (v i) := positionMate_eq _

theorem componentRealMate_norm (v : ComponentSpace Component) : ‖componentRealMate v‖ = ‖v‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [componentRealMate_apply, Lp.norm_def, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [positionConjugation_ae (v i)] with x hx
  rw [hx, Complex.norm_conj]

theorem componentRealMate_involutive : Function.Involutive componentRealMate := by
  intro v
  apply PiLp.ext
  intro i
  rw [componentRealMate_apply, componentRealMate_apply]
  apply Lp.ext
  filter_upwards [positionConjugation_ae (positionConjugation (v i)), positionConjugation_ae (v i)]
    with x h₁ h₂
  rw [h₁, h₂, starRingEnd_self_apply]

theorem fourier_componentMotion_ae (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3)
    (v : ComponentSpace Component) (i : Component) :
    (𝓕 (componentMotion R y v i) : Spatial) =ᵐ[μ] fun p =>
      translationPhase y p * (componentRotation R).mulVec
        (fun j => (𝓕 (v j) : Spatial) (R.symm p)) i := by
  let F := Lp.fourierTransformₗᵢ Space3 ℂ
  change F (componentMotion R y v i) =ᵐ[μ] _
  rw [componentMotion, componentOperator_apply, map_sum]
  simp only [smul_apply, LinearIsometry.coe_toContinuousLinearMap, map_smul]
  have h (j : Component) :
      ((componentRotation R i j • F (positionMotion R y (v j)) : Spatial) : Space3 → ℂ) =ᵐ[μ]
        fun p => componentRotation R i j * (translationPhase y p * F (v j) (R.symm p)) := by
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [fourier_positionMotion_ae R y (v j)] with p hp
    exact congrArg (fun z : ℂ => componentRotation R i j * z) hp
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun j => componentRotation R i j • F (positionMotion R y (v j))), ae_all_iff.mpr h]
    with p hs hp
  rw [hs]
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (hp j).trans (mul_left_comm _ _ _)

private theorem fourier_componentGate_ae {α β d K : ℝ}
    {G : Component → Component → Spatial →L[ℂ] Spatial}
    (hG : ∀ i j, HasMomentumMultiplier (fun k => fillingTT_gate α β d k i j) K (G i j))
    (v : ComponentSpace Component) (i : Component) :
    (𝓕 (componentOperator G v i) : Spatial) =ᵐ[μ] fun p =>
      (fillingTT_gate α β d (average K p 0)).mulVec (fun j => (𝓕 (v j) : Spatial) p) i := by
  let F := Lp.fourierTransformₗᵢ Space3 ℂ
  change F (componentOperator G v i) =ᵐ[μ] _
  rw [componentOperator_apply, map_sum]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => F (G i j (v j))),
    ae_all_iff.mpr (fun j => hG i j (v j))] with p hs hp
  rw [hs]
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ => hp j

/-- The exact scalar plus TT gate commutes with the rigid motion acting on
position waves and on their two tensor indices. -/
theorem componentGate_commutes_motion {α β d K : ℝ}
    {G : Component → Component → Spatial →L[ℂ] Spatial}
    (hG : ∀ i j, HasMomentumMultiplier (fun k => fillingTT_gate α β d k i j) K (G i j))
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3) :
    (componentOperator G).comp (componentMotion R y) = (componentMotion R y).comp (componentOperator G) := by
  ext v i : 2
  change componentOperator G (componentMotion R y v) i =
    componentMotion R y (componentOperator G v) i
  apply (Lp.fourierTransformₗᵢ Space3 ℂ).injective
  apply Lp.ext
  have hG' := R.symm.measurePreserving.quasiMeasurePreserving.ae
    (ae_all_iff.mpr (fourier_componentGate_ae hG v))
  filter_upwards [fourier_componentGate_ae hG (componentMotion R y v) i,
    fourier_componentMotion_ae R y (componentOperator G v) i, hG',
    ae_all_iff.mpr (fourier_componentMotion_ae R y v)] with p hg ho hg' hv
  change (𝓕 (componentOperator G (componentMotion R y v) i) : Spatial) p =
    (𝓕 (componentMotion R y (componentOperator G v) i) : Spatial) p
  rw [hg, ho]
  simp_rw [hg', hv]
  let V : Fibre := fun j => (𝓕 (v j) : Spatial) (R.symm p)
  let g := fillingTT_gate α β d (average K p 0)
  let g' := fillingTT_gate α β d (average K (R.symm p) 0)
  have hscale : R (average K (R.symm p) 0) = average K p 0 := by
    unfold average
    simp only [smul_zero, add_zero, map_smul, R.apply_symm_apply]
  have hrot : g * componentRotation R = componentRotation R * g' := by
    dsimp only [g, g']
    rw [← hscale]
    exact fillingTT_gate_rotation R α β d (average K (R.symm p) 0)
  change (g.mulVec (translationPhase y p • (componentRotation R).mulVec V)) i =
    (translationPhase y p • (componentRotation R).mulVec (g'.mulVec V)) i
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hrot]

/-- The gate commutes with Cartesian complex conjugation in position space,
equivalently reflected complex conjugation in Fourier space. -/
theorem componentGate_commutes_realMate {α β d K : ℝ}
    {G : Component → Component → Spatial →L[ℂ] Spatial}
    (hG : ∀ i j, HasMomentumMultiplier (fun k => fillingTT_gate α β d k i j) K (G i j)) :
    Function.Commute (componentOperator G) componentRealMate := by
  intro v
  ext i : 1
  apply (Lp.fourierTransformₗᵢ Space3 ℂ).injective
  apply Lp.ext
  have hG' := (Measure.measurePreserving_neg μ).quasiMeasurePreserving.ae
    (fourier_componentGate_ae hG v i)
  have hmate (w : ComponentSpace Component) (j : Component) :
      (𝓕 (componentRealMate w j) : Spatial) =ᵐ[μ] fun p => conj ((𝓕 (w j) : Spatial) (-p)) := by
    rw [componentRealMate_apply]
    exact fourier_positionConjugation_ae (w j)
  filter_upwards [fourier_componentGate_ae hG (componentRealMate v) i,
    hmate (componentOperator G v) i, hG', ae_all_iff.mpr (hmate v)] with p hg ho hg' hv
  change (𝓕 (componentOperator G (componentRealMate v) i) : Spatial) p =
    (𝓕 (componentRealMate (componentOperator G v) i) : Spatial) p
  rw [hg, ho, hg']
  simp_rw [hv, Matrix.mulVec, dotProduct, map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro j _
  have hs : average K (-p) 0 = -(average K p 0) := by
    unfold average
    simp only [smul_zero, add_zero, smul_neg]
  rw [hs, fillingTT_gate_reflection]


private theorem componentRotation_columns (R : Space3 ≃ₗᵢ[ℝ] Space3) (r s : Component) :
    (∑ i, conj (componentRotation R i r) * componentRotation R i s) = if r = s then 1 else 0 := by
  rcases r with ⟨r₁,r₂⟩ | ⟨⟩ <;> rcases s with ⟨s₁,s₂⟩ | ⟨⟩
  · simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, componentRotation, Complex.ofReal_mul,
      map_mul, Complex.conj_ofReal, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
    calc
      _ = (∑ i, (rotationEntry R i r₁ : ℂ) * (rotationEntry R i s₁ : ℂ)) *
          (∑ j, (rotationEntry R j r₂ : ℂ) * (rotationEntry R j s₂ : ℂ)) := by
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by
        rw [rotationEntry_columns, rotationEntry_columns]
        by_cases h₁ : r₁ = s₁ <;> by_cases h₂ : r₂ = s₂ <;> simp [h₁, h₂]
  all_goals simp [Fintype.sum_sum_type, componentRotation]

/-- Rotate the Cartesian tensor indices at every position. -/
def componentSpin (R : Space3 ≃ₗᵢ[ℝ] Space3) : ComponentSpace Component →L[ℂ] ComponentSpace Component :=
  componentOperator (fun i j => componentRotation R i j • ContinuousLinearMap.id ℂ Spatial)

theorem componentSpin_apply (R : Space3 ≃ₗᵢ[ℝ] Space3) (v : ComponentSpace Component) (i : Component) :
    componentSpin R v i = ∑ j, componentRotation R i j • v j := by
  rw [componentSpin, componentOperator_apply]
  simp only [smul_apply, ContinuousLinearMap.id_apply]

theorem componentMotion_apply (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3)
    (v : ComponentSpace Component) (i : Component) :
    componentMotion R y v i = ∑ j, componentRotation R i j • positionMotion R y (v j) := by
  rw [componentMotion, componentOperator_apply]
  simp only [smul_apply, LinearIsometry.coe_toContinuousLinearMap]

theorem componentMotion_apply_spinFirst (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3)
    (v : ComponentSpace Component) (i : Component) :
    componentMotion R y v i = positionMotion R y (componentSpin R v i) := by
  rw [componentMotion_apply, componentSpin_apply, map_sum]
  simp only [map_smul]

theorem componentSpin_inner (R : Space3 ≃ₗᵢ[ℝ] Space3) (v w : ComponentSpace Component) :
    ⟪componentSpin R v, componentSpin R w⟫_ℂ = ⟪v,w⟫_ℂ := by
  simp only [PiLp.inner_apply, componentSpin_apply]
  simp only [sum_inner]
  simp only [inner_sum]
  set A := componentRotation R
  have ht (i r s : Component) :
      ⟪A i r • v r, A i s • w s⟫_ℂ =
        (conj (A i r) * A i s) * ⟪v r,w s⟫_ℂ := by
    rw [inner_smul_left, inner_smul_right, mul_assoc, starRingEnd_apply, Complex.star_def]
  simp only [ht]
  calc
    _ = ∑ r, ∑ s, (∑ i, conj (A i r) * A i s) * ⟪v r,w s⟫_ℂ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by
      have hcols (r s : Component) :
          (∑ i, conj (A i r) * A i s) = if r = s then 1 else 0 :=
        componentRotation_columns R r s
      simp only [hcols, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem componentMotion_inner (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3)
    (v w : ComponentSpace Component) :
    ⟪componentMotion R y v, componentMotion R y w⟫_ℂ = ⟪v,w⟫_ℂ := by
  calc
    _ = ⟪componentSpin R v, componentSpin R w⟫_ℂ := by
      simp only [PiLp.inner_apply, componentMotion_apply_spinFirst, (positionMotion R y).inner_map_map]
    _ = _ := componentSpin_inner R v w

theorem componentSpin_norm (R : Space3 ≃ₗᵢ[ℝ] Space3) (v : ComponentSpace Component) :
    ‖componentSpin R v‖ = ‖v‖ := by
  have h := congrArg (RCLike.re : ℂ → ℝ) (componentSpin_inner R v v)
  simp only [inner_self_eq_norm_sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp h

theorem componentMotion_norm (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3) (v : ComponentSpace Component) :
    ‖componentMotion R y v‖ = ‖v‖ := by
  have h := congrArg (RCLike.re : ℂ → ℝ) (componentMotion_inner R y v v)
  simp only [inner_self_eq_norm_sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp h

/-- Rigid motion with tensor rotation is a linear isometry. -/
def componentMotionIsometry (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3) :
    ComponentSpace Component →ₗᵢ[ℂ] ComponentSpace Component where
  __ := (componentMotion R y).toLinearMap
  norm_map' := componentMotion_norm R y

end QG.Scalar.Binding.PressureFillingGateCovariance
