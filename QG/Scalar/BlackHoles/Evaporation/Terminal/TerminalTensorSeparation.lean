import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalTensorHarmonics
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalPhysicalReflection

/-! Polynomial separation on the canonical solid-angle tensor screen. -/

noncomputable section

open Filter MeasureTheory MvPolynomial Set
open scoped Classical InnerProductSpace Matrix
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Scalar.Barriers QG.Scalar.Laboratory
open QG.Scalar.Evaporation.TerminalAngularTranslation QG.Scalar.Evaporation.TerminalTensorHarmonics

namespace QG.Scalar.Evaporation.TerminalTensorSeparation

open private polynomial_pderiv_comm from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalTensorHarmonics
open private pderiv_degree_zero pderiv_radiusSquared radius_Laplacian_mul polynomialLaplacian_homogeneous
  laplacian_eq_zero_of_degree_lt_two from QG.Scalar.Measurements.Area.Focusing.FischerDecomposition
open private restrictSpherePolynomial_radius from QG.Scalar.Measurements.Area.Multipoles.SolidHarmonicBasis

set_option autoImplicit false

private abbrev PolynomialVector := Axis → CartesianPolynomial

private def normalContract (v : PolynomialVector) : CartesianPolynomial :=
  ∑ i : Axis, MvPolynomial.X i * v i

private def vectorDivergence (v : PolynomialVector) : CartesianPolynomial :=
  ∑ i : Axis, pderiv i (v i)

private def vectorCurl (v : PolynomialVector) : PolynomialVector :=
  ![pderiv 1 (v 2) - pderiv 2 (v 1), pderiv 2 (v 0) - pderiv 0 (v 2),
    pderiv 0 (v 1) - pderiv 1 (v 0)]

private def normalCross (v : PolynomialVector) : PolynomialVector :=
  ![MvPolynomial.X 1 * v 2 - MvPolynomial.X 2 * v 1, MvPolynomial.X 2 * v 0 - MvPolynomial.X 0 * v 2, MvPolynomial.X 0 * v 1 - MvPolynomial.X 1 * v 0]

private theorem normalCross_normalCross (v : PolynomialVector) (i : Axis) :
    normalCross (normalCross v) i = MvPolynomial.X i * normalContract v - radiusSquared * v i := by
  fin_cases i <;> simp [normalCross, normalContract, radiusSquared, Fin.sum_univ_three] <;> ring

private theorem normalCross_vectorCurl (v : PolynomialVector) (i : Axis) :
    normalCross (vectorCurl v) i =
      pderiv i (normalContract v) - normalContract (fun j => pderiv j (v i)) - v i := by
  fin_cases i <;> simp [normalCross, normalContract, vectorCurl, Fin.sum_univ_three, pderiv_X] <;> ring

private theorem vectorCurl_normalCross (v : PolynomialVector) (i : Axis) :
    vectorCurl (normalCross v) i =
      MvPolynomial.X i * vectorDivergence v - 2 * v i - normalContract (fun j => pderiv j (v i)) := by
  fin_cases i <;> simp [normalCross, normalContract, vectorCurl, vectorDivergence,
    Fin.sum_univ_three, pderiv_X] <;> ring

private theorem vectorCurl_radius_mul (v : PolynomialVector) (i : Axis) :
    vectorCurl (fun j => radiusSquared * v j) i =
      radiusSquared * vectorCurl v i + 2 * normalCross v i := by
  fin_cases i <;> simp [normalCross, vectorCurl, pderiv_radiusSquared, map_ofNat] <;> ring

private theorem vectorDivergence_normalCross (v : PolynomialVector) :
    vectorDivergence (normalCross v) = -normalContract (vectorCurl v) := by
  simp [normalCross, normalContract, vectorCurl, vectorDivergence, Fin.sum_univ_three, pderiv_X]
  ring

private theorem vectorCurl_vectorCurl (v : PolynomialVector) (i : Axis) :
    vectorCurl (vectorCurl v) i =
      pderiv i (vectorDivergence v) - polynomialLaplacian (v i) := by
  have hc (P : CartesianPolynomial) (i j : Axis) (hij : j < i) :
      pderiv i (pderiv j P) = pderiv j (pderiv i P) := polynomial_pderiv_comm P i j
  have h10 (P : CartesianPolynomial) := hc P 1 0 (by decide)
  have h20 (P : CartesianPolynomial) := hc P 2 0 (by decide)
  have h21 (P : CartesianPolynomial) := hc P 2 1 (by decide)
  fin_cases i <;> simp [vectorCurl, vectorDivergence, polynomialLaplacian_apply, Fin.sum_univ_three,
    h10, h20, h21] <;> ring

private theorem radiusSquared_ne_zero : radiusSquared ≠ 0 := by
  intro hz
  have h := congrArg restrictSpherePolynomial hz
  rw [restrictSpherePolynomial_radius, map_zero] at h
  have hn : ‖axis (0 : Axis)‖ = 1 := by simp [axis, PiLp.norm_single]
  let n : Angle := ⟨axis 0, mem_sphere_zero_iff_norm.mpr hn⟩
  have he := congrArg (fun f : C(Angle, ℝ) => f n) h
  norm_num at he

private theorem normalContract_radius_mul (v : PolynomialVector) :
    normalContract (fun i => radiusSquared * v i) = radiusSquared * normalContract v := by
  simp [normalContract, Fin.sum_univ_three]
  ring

private theorem normalCross_mul (P : CartesianPolynomial) (v : PolynomialVector) (i : Axis) :
    normalCross (fun j => P * v j) i = P * normalCross v i := by
  fin_cases i <;> simp [normalCross] <;> ring

private theorem polynomialVector_zero_of_laplacian (d : ℕ) (v : PolynomialVector)
    (hv : ∀ i, (v i).IsHomogeneous d) (ht : normalContract v = 0)
    (hΔ : ∀ i, radiusSquared * polynomialLaplacian (v i) =
      (d : CartesianPolynomial) * (d + 1 : ℕ) * v i) : v = 0 := by
  induction d using Nat.strong_induction_on generalizing v with
  | h d ih =>
    by_cases hd₀ : d = 0
    · subst d
      let z (i : Axis) := (v i).constantCoeff
      have hv' : v = fun i => C (z i) := funext fun i =>
        totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (hv i).totalDegree_le)
      rw [hv'] at ht ⊢
      funext i
      have he := congrArg (pderiv i) ht
      simpa [normalContract, pderiv_X, Pi.single_apply] using he
    · have hc : (d : ℝ) * ((d : ℝ) + 1) ≠ 0 := by positivity
      have hCoeff : C ((d : ℝ) * ((d : ℝ) + 1)) =
          (d : CartesianPolynomial) * (↑(d + 1 : ℕ) : CartesianPolynomial) := by simp
      by_cases hd : d < 2
      · funext i
        have he := hΔ i
        rw [laplacian_eq_zero_of_degree_lt_two (hv i) hd, mul_zero, ← hCoeff] at he
        refine (mul_eq_zero.mp he.symm).resolve_left ?_
        intro hzero
        exact hc ((C_injective Axis ℝ) (hzero.trans (map_zero C).symm))
      · let a : ℝ := ((d : ℝ) * ((d : ℝ) + 1))⁻¹
        let w : PolynomialVector := fun i => C a * polynomialLaplacian (v i)
        have hw (i : Axis) : (w i).IsHomogeneous (d - 2) := by
          simpa only [zero_add] using
            (isHomogeneous_C (σ := Axis) a).mul (polynomialLaplacian_homogeneous (hv i))
        have hvw (i : Axis) : v i = radiusSquared * w i := by
          dsimp [w]
          rw [mul_left_comm, hΔ i, ← hCoeff, ← mul_assoc, ← map_mul]
          rw [show a * ((d : ℝ) * ((d : ℝ) + 1)) = 1 from inv_mul_cancel₀ hc, map_one, one_mul]
        have hve : v = fun i => radiusSquared * w i := funext hvw
        have ht' : normalContract w = 0 := by
          rw [hve, normalContract_radius_mul] at ht
          exact (mul_eq_zero.mp ht).resolve_left radiusSquared_ne_zero
        have hΔ' (i : Axis) : radiusSquared * polynomialLaplacian (w i) =
            (↑(d - 2 : ℕ) : CartesianPolynomial) * (↑(d - 2 + 1 : ℕ) : CartesianPolynomial) * w i := by
          have he := hΔ i
          rw [hvw i, radius_Laplacian_mul (hw i)] at he
          apply mul_left_cancel₀ radiusSquared_ne_zero
          have hcast : d = (d - 2) + 2 := by omega
          have hp : (d : CartesianPolynomial) = ↑(d - 2 : ℕ) + 2 := by
            simpa only [Nat.cast_add, Nat.cast_ofNat] using
              congrArg (Nat.cast : ℕ → CartesianPolynomial) hcast
          have hder : C (4 * (↑(d - 2 : ℕ) : ℝ) + 6) =
              4 * (↑(d - 2 : ℕ) : CartesianPolynomial) + 6 := by
            rw [map_add, map_mul, map_natCast, map_ofNat C 4, map_ofNat C 6]
          simp only [Nat.cast_add, Nat.cast_one]
          rw [Nat.cast_add, Nat.cast_one, hp, hder] at he
          linear_combination he
        rw [hve, ih (d - 2) (by omega) w hw ht' hΔ']
        funext i
        simp

private theorem polynomialVector_zero_of_divergences (d : ℕ) (v : PolynomialVector)
    (hv : ∀ i, (v i).IsHomogeneous d) (ht : normalContract v = 0)
    (hvDiv : vectorDivergence v = 0) (hrotDiv : vectorDivergence (normalCross v) = 0) :
    v = 0 := by
  have hrad : normalContract (vectorCurl v) = 0 := by
    simpa [vectorDivergence_normalCross] using hrotDiv
  have hEuler (i : Axis) : normalContract (fun j => pderiv j (v i)) = (d : CartesianPolynomial) * v i :=
    by simpa only [normalContract, nsmul_eq_mul] using (hv i).sum_X_mul_pderiv
  have hcross (i : Axis) : normalCross (vectorCurl v) i = -((d : CartesianPolynomial) + 1) * v i := by
    rw [normalCross_vectorCurl, ht, map_zero, hEuler]
    ring
  have hcurl (i : Axis) : radiusSquared * vectorCurl v i =
      ((d : CartesianPolynomial) + 1) * normalCross v i := by
    have he := normalCross_normalCross (vectorCurl v) i
    rw [hrad, mul_zero, zero_sub, show normalCross (vectorCurl v) =
      fun j => -((d : CartesianPolynomial) + 1) * v j from funext hcross, normalCross_mul] at he
    linear_combination he
  apply polynomialVector_zero_of_laplacian d v hv ht
  intro i
  have he := congrArg (fun z => vectorCurl z i) (funext hcurl)
  change vectorCurl (fun j => radiusSquared * vectorCurl v j) i =
    vectorCurl (fun j => ((d : CartesianPolynomial) + 1) * normalCross v j) i at he
  have hC : ((d : CartesianPolynomial) + 1) = C ((d : ℝ) + 1) := by simp
  rw [vectorCurl_radius_mul, vectorCurl_vectorCurl, hvDiv, map_zero, zero_sub,
    hcross, hC] at he
  have hcm : vectorCurl (fun j => C ((d : ℝ) + 1) * normalCross v j) i =
      C ((d : ℝ) + 1) * vectorCurl (normalCross v) i := by
    fin_cases i <;> simp [vectorCurl, mul_sub]
  rw [hcm, ← hC, vectorCurl_normalCross, hvDiv, hEuler i] at he
  push_cast
  linear_combination -he

private abbrev PolynomialTensor := Axis → Axis → CartesianPolynomial

private def tensorDivergence (M : PolynomialTensor) : PolynomialVector :=
  fun i => vectorDivergence (M i)

private def rotatedTensor (M : PolynomialTensor) : PolynomialTensor :=
  fun i j => normalCross (fun k => M k j) i

private theorem rotatedTensor_symm (M : PolynomialTensor)
    (hs : ∀ i j, M i j = M j i) (htrace : (∑ i : Axis, M i i) = 0)
    (ht : ∀ j, normalContract (fun i => M i j) = 0) (i j : Axis) :
    rotatedTensor M i j = rotatedTensor M j i := by
  have hs10 := hs 1 0
  have hs20 := hs 2 0
  have hs21 := hs 2 1
  have ht0 := ht 0
  have ht1 := ht 1
  have ht2 := ht 2
  simp only [Fin.sum_univ_three, normalContract] at htrace ht0 ht1 ht2
  simp only [hs10, hs20, hs21] at ht0 ht1 ht2
  fin_cases i <;> fin_cases j <;> simp [rotatedTensor, normalCross, hs10, hs20, hs21]
  · linear_combination ht2 - MvPolynomial.X 2 * htrace
  · linear_combination -ht1 + MvPolynomial.X 1 * htrace
  · linear_combination -ht2 + MvPolynomial.X 2 * htrace
  · linear_combination ht0 - MvPolynomial.X 0 * htrace
  · linear_combination ht1 - MvPolynomial.X 1 * htrace
  · linear_combination -ht0 + MvPolynomial.X 0 * htrace

private theorem tensorDivergence_rotatedTensor (M : PolynomialTensor)
    (hs : ∀ i j, M i j = M j i) :
    tensorDivergence (rotatedTensor M) = normalCross (tensorDivergence M) := by
  have hs10 := hs 1 0
  have hs20 := hs 2 0
  have hs21 := hs 2 1
  funext i
  fin_cases i <;>
    simp [tensorDivergence, rotatedTensor, normalCross, vectorDivergence,
      Fin.sum_univ_three, pderiv_X, hs10, hs20, hs21] <;> ring

private theorem normalContract_tensorDivergence (M : PolynomialTensor)
    (htrace : (∑ i : Axis, M i i) = 0)
    (ht : ∀ j, normalContract (fun i => M i j) = 0) :
    normalContract (tensorDivergence M) = 0 := by
  have hcalc : normalContract (tensorDivergence M) =
      (∑ j : Axis, pderiv j (normalContract (fun i => M i j))) - ∑ i : Axis, M i i := by
    simp [normalContract, tensorDivergence, vectorDivergence, Fin.sum_univ_three, pderiv_X]
    ring
  simp [hcalc, ht, htrace]

/-- A homogeneous Cartesian screen polynomial with zero double divergence in
both polarizations vanishes. The divergence is tangent. Applying vector
rigidity first to that divergence, then to each column, proves the claim. -/
private theorem polynomialTensor_zero_of_doubleDivergences (d : ℕ) (M : PolynomialTensor)
    (hM : ∀ i j, (M i j).IsHomogeneous d) (hs : ∀ i j, M i j = M j i)
    (htrace : (∑ i : Axis, M i i) = 0)
    (ht : ∀ j, normalContract (fun i => M i j) = 0)
    (hp : vectorDivergence (tensorDivergence M) = 0)
    (ho : vectorDivergence (tensorDivergence (rotatedTensor M)) = 0) : M = 0 := by
  have hD (i : Axis) : (tensorDivergence M i).IsHomogeneous (d - 1) := by
    unfold tensorDivergence vectorDivergence
    apply IsHomogeneous.sum
    intro j _
    exact (hM i j).pderiv
  rw [tensorDivergence_rotatedTensor M hs] at ho
  have hz := polynomialVector_zero_of_divergences (d - 1) (tensorDivergence M) hD
    (normalContract_tensorDivergence M htrace ht) hp ho
  have hzRot : tensorDivergence (rotatedTensor M) = 0 := by
    rw [tensorDivergence_rotatedTensor M hs, hz]
    funext i
    fin_cases i <;> simp [normalCross]
  funext i j
  have hcol (k : Axis) : (fun a => M a j) k = M j k := hs k j
  have hdiv : vectorDivergence (fun a => M a j) = 0 := by
    rw [funext hcol]
    exact congrFun hz j
  have hrot : vectorDivergence (normalCross (fun a => M a j)) = 0 := by
    have he : normalCross (fun a => M a j) = rotatedTensor M j :=
      funext fun k => rotatedTensor_symm M hs htrace ht k j
    rw [he]
    exact congrFun hzRot j
  exact congrFun (polynomialVector_zero_of_divergences d _ (fun k => hM k j)
    (ht j) hdiv hrot) i

open QG.Geometry Metric
open scoped ContDiff

open private solid_to_ball_homogeneous from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorDerivatives
open private solidHarmonicSpan restrict_polynomial_mem_span from QG.Scalar.Measurements.Area.Multipoles.SolidHarmonicBasis

local instance : IsFiniteMeasure solid := by unfold solid; infer_instance

local instance : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

local instance : Measure.IsOpenPosMeasure solid := by unfold solid; infer_instance

private theorem homogeneous_eq_zero_of_sphere {P : CartesianPolynomial} {d : ℕ}
    (hP : P.IsHomogeneous d) (hzero : ∀ n : Angle, restrictSpherePolynomial P n = 0) : P = 0 := by
  apply polynomialFunction_injective
  apply Continuous.ext_on (dense_compl_singleton (0 : Space3))
    (polynomialFunction_contDiff P 0).continuous (polynomialFunction_contDiff 0 0).continuous
  intro x hx
  have hx₀ : x ≠ 0 := hx
  have hn₀ : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx₀
  let y : Space3 := ‖x‖⁻¹ • x
  have hy : ‖y‖ = 1 := by simp [y, norm_smul, hn₀]
  let n : Angle := ⟨y, mem_sphere_zero_iff_norm.mpr hy⟩
  have he : ‖x‖ • y = x := by simp [y, smul_smul, hn₀]
  have hz : polynomialFunction P y = 0 := hzero n
  rw [← he, polynomialFunction_homogeneous hP, hz, mul_zero]
  rfl

private theorem scalarPolynomial_eq_zero_of_pairings {P : CartesianPolynomial} {d : ℕ}
    (hP : P.IsHomogeneous d)
    (h : ∀ j : SolidHarmonicIndex,
      (∫ n : Angle, restrictSpherePolynomial P n * solidHarmonic j n ∂solid) = 0) : P = 0 := by
  let F := restrictSpherePolynomial P
  have hI (g : C(Angle, ℝ)) : Integrable (fun n => F n * g n) solid :=
    (F.continuous.mul g.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hspan (g : C(Angle, ℝ)) (hg : g ∈ solidHarmonicSpan) :
      (∫ n : Angle, F n * g n ∂solid) = 0 := by
    unfold solidHarmonicSpan at hg
    induction hg using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨j, rfl⟩ := hu
      exact h j
    | zero => simp
    | add u v hu hv ihu ihv =>
      simp only [ContinuousMap.add_apply, mul_add, integral_add (hI u) (hI v), ihu, ihv, add_zero]
    | smul a u hu ihu =>
      simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm (F _),
        integral_const_mul, ihu, mul_zero]
  have hsq : (∫ n : Angle, (F n) ^ 2 ∂solid) = 0 := by
    simpa only [pow_two] using hspan F (restrict_polynomial_mem_span P)
  have ha := (integral_eq_zero_iff_of_nonneg (fun n : Angle => sq_nonneg (F n))
    (by simpa only [pow_two] using hI F)).mp hsq
  have hf : (F : Angle → ℝ) = fun _ => 0 := Measure.eq_of_ae_eq
    (by filter_upwards [ha] with n hn; simpa using hn) F.continuous continuous_const
  exact homogeneous_eq_zero_of_sphere hP (congrFun hf)

private theorem vectorDivergence_homogeneous {d : ℕ} {v : PolynomialVector}
    (hv : ∀ i, (v i).IsHomogeneous d) : (vectorDivergence v).IsHomogeneous (d - 1) := by
  unfold vectorDivergence
  apply IsHomogeneous.sum
  intro i _
  exact (hv i).pderiv

private theorem eval_vectorDivergence (v : PolynomialVector) (x : Space3) :
    polynomialFunction (vectorDivergence v) x =
      QG.Geometry.divergence (fun i => polynomialFunction (v i)) x := by
  simp only [vectorDivergence, QG.Geometry.divergence, polynomialFunction,
    map_sum]
  exact Finset.sum_congr rfl fun i _ => (congrFun (partialD_polynomialFunction (v i) i) x).symm

private theorem solid_integral_divergence_zero {d : ℕ} {v : PolynomialVector}
    (hv : ∀ i, (v i).IsHomogeneous d) (ht : normalContract v = 0) :
    (∫ n : Angle, restrictSpherePolynomial (vectorDivergence v) n ∂solid) = 0 := by
  let F : Vector3 := fun i => polynomialFunction (v i)
  have hF : Current F := fun i => polynomialFunction_contDiff (v i) 1
  have he : polynomialFunction (vectorDivergence v) = QG.Geometry.divergence F :=
    funext (eval_vectorDivergence v)
  have hnormal (n : Angle) : normalComponent F 1 n = 0 := by
    have hh := congrArg (fun P : CartesianPolynomial => MvPolynomial.eval (fun i => n.val i) P) ht
    simpa [normalContract, normalComponent, F, polynomialFunction] using hh
  change (∫ n : Angle, polynomialFunction (vectorDivergence v) n.val ∂solid) = 0
  rw [solid_to_ball_homogeneous (polynomialFunction_contDiff _ 1)
      (polynomialFunction_homogeneous (vectorDivergence_homogeneous hv)),
    he, divergence_ball_local hF zero_lt_one]
  simp [surfaceFlux, hnormal]

private def hessianFlux (M : PolynomialTensor) (P : CartesianPolynomial) : PolynomialVector :=
  fun j => (∑ i : Axis, pderiv i P * M i j) - P * tensorDivergence M j

private def hessianPair (M : PolynomialTensor) (P : CartesianPolynomial) : CartesianPolynomial :=
  ∑ i : Axis, ∑ j : Axis, M i j * pderiv j (pderiv i P)

private theorem hessianFlux_tangent (M : PolynomialTensor) (P : CartesianPolynomial)
    (hs : ∀ i j, M i j = M j i) (htrace : (∑ i : Axis, M i i) = 0)
    (ht : ∀ j, normalContract (fun i => M i j) = 0) :
    normalContract (hessianFlux M P) = 0 := by
  have he : normalContract (hessianFlux M P) =
      (∑ i : Axis, pderiv i P * normalContract (fun j => M j i)) -
        P * normalContract (tensorDivergence M) := by
    simp [normalContract, hessianFlux, Fin.sum_univ_three, hs 0 1, hs 0 2, hs 1 2]
    ring
  rw [he, normalContract_tensorDivergence M htrace ht]
  simp [ht]

private theorem hessianFlux_divergence (M : PolynomialTensor) (P : CartesianPolynomial)
    (hs : ∀ i j, M i j = M j i) :
    vectorDivergence (hessianFlux M P) =
      hessianPair M P - P * vectorDivergence (tensorDivergence M) := by
  simp [vectorDivergence, hessianFlux, hessianPair, tensorDivergence, Fin.sum_univ_three,
    hs 0 1, hs 0 2, hs 1 2]
  ring

private theorem solid_hessian_adjoint {M : PolynomialTensor} {P : CartesianPolynomial} {d l : ℕ}
    (hd : 1 ≤ d) (hM : ∀ i j, (M i j).IsHomogeneous d) (hP : P.IsHomogeneous l)
    (hs : ∀ i j, M i j = M j i) (htrace : (∑ i : Axis, M i i) = 0)
    (ht : ∀ j, normalContract (fun i => M i j) = 0) :
    (∫ n : Angle, restrictSpherePolynomial (hessianPair M P) n ∂solid) =
      ∫ n : Angle, restrictSpherePolynomial (vectorDivergence (tensorDivergence M)) n *
        restrictSpherePolynomial P n ∂solid := by
  have hF (j : Axis) : (hessianFlux M P j).IsHomogeneous (l + (d - 1)) := by
    unfold hessianFlux
    apply IsHomogeneous.sub
    · apply IsHomogeneous.sum
      intro i _
      by_cases hl : l = 0
      · subst l
        rw [pderiv_degree_zero hP, zero_mul]
        exact isHomogeneous_zero Axis ℝ _
      · have hdeg : (l - 1) + d = l + (d - 1) := by omega
        rw [← hdeg]
        exact (hP.pderiv (i := i)).mul (hM i j)
    · exact hP.mul (vectorDivergence_homogeneous (fun i => hM j i))
  have he := solid_integral_divergence_zero hF (hessianFlux_tangent M P hs htrace ht)
  rw [hessianFlux_divergence M P hs] at he
  let A := restrictSpherePolynomial (hessianPair M P)
  let B := restrictSpherePolynomial (P * vectorDivergence (tensorDivergence M))
  have hI (g : C(Angle, ℝ)) : Integrable g solid := g.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hz : (∫ n : Angle, A n ∂solid) - (∫ n : Angle, B n ∂solid) = 0 := by
    rw [← integral_sub (hI A) (hI B)]
    simpa only [A, B, map_sub, ContinuousMap.sub_apply] using he
  simpa only [A, B, map_mul, ContinuousMap.mul_apply, mul_comm] using sub_eq_zero.mp hz

private theorem rotatedTensor_homogeneous {M : PolynomialTensor} {d : ℕ}
    (hM : ∀ i j, (M i j).IsHomogeneous d) (i j : Axis) :
    (rotatedTensor M i j).IsHomogeneous (1 + d) := by
  have h (a b : Axis) : (MvPolynomial.X a * M b j).IsHomogeneous (1 + d) :=
    (isHomogeneous_X (R := ℝ) a).mul (hM b j)
  fin_cases i
  · exact (h 1 2).sub (h 2 1)
  · exact (h 2 0).sub (h 0 2)
  · exact (h 0 1).sub (h 1 0)

private theorem rotatedTensor_trace {M : PolynomialTensor} (hs : ∀ i j, M i j = M j i) :
    (∑ i : Axis, rotatedTensor M i i) = 0 := by
  simp [rotatedTensor, normalCross, Fin.sum_univ_three, hs 0 1, hs 0 2, hs 1 2]

private theorem normalCross_tangent (v : PolynomialVector) :
    normalContract (normalCross v) = 0 := by
  simp [normalContract, normalCross, Fin.sum_univ_three]
  ring

private theorem polynomialTensor_doubleDivergence_eq_zero_of_modes (d : ℕ) (M : PolynomialTensor)
    (hd : 1 ≤ d) (hM : ∀ i j, (M i j).IsHomogeneous d)
    (hs : ∀ i j, M i j = M j i) (htr : (∑ i : Axis, M i i) = 0)
    (ht : ∀ j, normalContract (fun i => M i j) = 0)
    (hmodes : ∀ j : SolidHarmonicIndex, 2 ≤ j.1 →
      (∫ n : Angle,
        restrictSpherePolynomial (hessianPair M (normalizedHarmonicPolynomial j.1 j.2).val.val) n
        ∂solid) = 0) :
    vectorDivergence (tensorDivergence M) = 0 := by
  apply scalarPolynomial_eq_zero_of_pairings
    (vectorDivergence_homogeneous (fun i => vectorDivergence_homogeneous (fun j => hM i j)))
  intro j
  let P := (normalizedHarmonicPolynomial j.1 j.2).val.val
  have hP : P.IsHomogeneous j.1 := (normalizedHarmonicPolynomial j.1 j.2).val.property
  change (∫ n : Angle, restrictSpherePolynomial (vectorDivergence (tensorDivergence M)) n *
    restrictSpherePolynomial P n ∂solid) = 0
  rw [← solid_hessian_adjoint hd hM hP hs htr ht]
  by_cases hl : 2 ≤ j.1
  · exact hmodes j hl
  · have hP' (i : Axis) : (pderiv i P).IsHomogeneous 0 := by
      have : j.1 - 1 = 0 := by omega
      simpa only [this] using hP.pderiv (i := i)
    simp [hessianPair, fun i j => pderiv_degree_zero (hP' i) j]

open private tensorScale tensorScale_factor from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorNormalization
open private tensorCoefficient_polar_integrand tensorCoefficient_odd_integrand
  eval_hessianPolynomial hessianPolynomial polynomialMode from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalTensorHarmonics

private def tensorAngularRestriction (M : PolynomialTensor) : Angle → Fibre :=
  fun n => Sum.elim (fun ab => (restrictSpherePolynomial (M ab.1 ab.2) n : ℂ)) (fun _ => 0)

private theorem tensorAngularRestriction_screen {M : PolynomialTensor}
    (hs : ∀ i j, M i j = M j i) (htr : (∑ i : Axis, M i i) = 0)
    (ht : ∀ j, normalContract (fun i => M i j) = 0) (n : Angle) :
    Screen n.val (tensorAngularRestriction M n) := by
  refine ⟨fun i j => by simp [tensorAngularRestriction, tt, hs i j], ?_, fun j => ?_⟩
  · have hzero := congrArg (fun P : CartesianPolynomial => MvPolynomial.eval (fun i => n.val i) P) htr
    simpa [tensorAngularRestriction, tt, ← Complex.ofReal_sum, restrictSpherePolynomial,
      polynomialFunction] using congrArg Complex.ofReal hzero
  · have hzero := congrArg (fun P : CartesianPolynomial => MvPolynomial.eval (fun i => n.val i) P) (ht j)
    simp only [normalContract, map_sum, map_mul, eval_X, map_zero] at hzero
    simpa [tensorAngularRestriction, tt, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
      restrictSpherePolynomial, polynomialFunction] using congrArg Complex.ofReal hzero

private theorem eval_hessianPair_mode (M : PolynomialTensor) (i : ModeIndex) (n : Angle) :
    restrictSpherePolynomial (hessianPair M (polynomialMode i)) n =
      ∑ a : Axis, ∑ b : Axis, restrictSpherePolynomial (M a b) n *
        cartesianHessian (modes.atMode i) n.val a b := by
  have he (a b : Axis) :
      restrictSpherePolynomial (pderiv b (pderiv a (polynomialMode i))) n =
        cartesianHessian (modes.atMode i) n.val a b :=
    congrArg (fun A : Mat3 => A a b) (eval_hessianPolynomial i n)
  simp [hessianPair, he]

private theorem eval_rotatedTensor (M : PolynomialTensor) (n : Angle) (a b : Axis) :
    restrictSpherePolynomial (rotatedTensor M a b) n =
      (crossMatrix n.val * Matrix.of (fun i j => restrictSpherePolynomial (M i j) n)) a b := by
  have he (i : Axis) : restrictSpherePolynomial (MvPolynomial.X i) n = n.val i := by
    simp [restrictSpherePolynomial, polynomialFunction]
  fin_cases a <;>
    simp [rotatedTensor, normalCross, Matrix.mul_apply, crossMatrix, Fin.sum_univ_three, he] <;> ring

private theorem eval_rotated_hessianPair_mode (M : PolynomialTensor) (i : ModeIndex) (n : Angle) :
    restrictSpherePolynomial (hessianPair (rotatedTensor M) (polynomialMode i)) n =
      -(∑ a : Axis, ∑ b : Axis, restrictSpherePolynomial (M a b) n *
        (crossMatrix n.val * cartesianHessian (modes.atMode i) n.val) a b) := by
  rw [eval_hessianPair_mode]
  simp [eval_rotatedTensor, Matrix.mul_apply, crossMatrix, Fin.sum_univ_three]
  ring

private theorem tensorScale_mode_ne_zero (i : ModeIndex) (hi : i.type ≠ .scalar) :
    (tensorScale i : ℂ) ≠ 0 := by
  have hl : i.degree = i.degree - 2 + 2 := by have := i.high hi; omega
  have h := tensorScale_factor i i hl hl
  intro hz
  have hz' : tensorScale i = 0 := Complex.ofReal_eq_zero.mp hz
  simp [hz'] at h

/-- The canonical rows separate a real homogeneous polynomial tensor whose
Cartesian entries are symmetric, trace free, and exactly tangent. -/
theorem homogeneousTensor_separation (d : ℕ) (M : PolynomialTensor)
    (hM : ∀ i j, (M i j).IsHomogeneous d) (hs : ∀ i j, M i j = M j i)
    (htr : (∑ i : Axis, M i i) = 0) (ht : ∀ j, normalContract (fun i => M i j) = 0)
    (hcoeff : ∀ i : ModeIndex, i.type ≠ .scalar →
      tensorCoefficient (tensorAngularRestriction M) i = 0) : M = 0 := by
  by_cases hd : d = 0
  · subst d
    funext i j
    have h := polynomialVector_zero_of_laplacian 0 (fun k => M k j) (fun k => hM k j)
      (ht j) (fun k => by simp [laplacian_eq_zero_of_degree_lt_two (hM k j) (by decide)])
    exact congrFun h i
  · have hd' : 1 ≤ d := by omega
    apply polynomialTensor_zero_of_doubleDivergences d M hM hs htr ht
    · apply polynomialTensor_doubleDivergence_eq_zero_of_modes d M hd' hM hs htr ht
      intro j hj
      let i : ModeIndex := ⟨.polar, j.1, j.2, fun _ => hj⟩
      have he := hcoeff i (by simp [i])
      unfold tensorCoefficient at he
      simp_rw [fun n : Angle => tensorCoefficient_polar_integrand (show i.type = .polar from rfl)
        n (tensorAngularRestriction_screen hs htr ht n)] at he
      have hpair (n : Angle) :
          (∑ a : Axis, ∑ b : Axis, tensorAngularRestriction M n (tt a b) *
            (cartesianHessian (modes.atMode i) n.val a b : ℂ)) =
          (restrictSpherePolynomial (hessianPair M (polynomialMode i)) n : ℂ) := by
        rw [eval_hessianPair_mode]
        simp [tensorAngularRestriction, tt, Complex.ofReal_sum, Complex.ofReal_mul]
      simp_rw [hpair, integral_const_mul, integral_complex_ofReal] at he
      exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
        (tensorScale_mode_ne_zero i (by simp [i])))
    · apply polynomialTensor_doubleDivergence_eq_zero_of_modes (1 + d) (rotatedTensor M)
        (by omega) (rotatedTensor_homogeneous hM) (rotatedTensor_symm M hs htr ht)
        (rotatedTensor_trace hs) (fun j => normalCross_tangent (fun k => M k j))
      intro j hj
      let i : ModeIndex := ⟨.odd, j.1, j.2, fun _ => hj⟩
      have he := hcoeff i (by simp [i])
      unfold tensorCoefficient at he
      simp_rw [fun n : Angle => tensorCoefficient_odd_integrand (show i.type ≠ .scalar by simp [i])
        (show i.type ≠ .polar by simp [i]) n (tensorAngularRestriction_screen hs htr ht n)] at he
      have hpair (n : Angle) :
          (∑ a : Axis, ∑ b : Axis, tensorAngularRestriction M n (tt a b) *
            ((crossMatrix n.val * cartesianHessian (modes.atMode i) n.val) a b : ℂ)) =
          -(restrictSpherePolynomial (hessianPair (rotatedTensor M) (polynomialMode i)) n : ℂ) := by
        rw [eval_rotated_hessianPair_mode]
        simp [tensorAngularRestriction, tt, Complex.ofReal_sum, Complex.ofReal_mul]
      simp_rw [hpair, integral_const_mul, integral_neg, integral_complex_ofReal] at he
      exact Complex.ofReal_eq_zero.mp (neg_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
        (tensorScale_mode_ne_zero i (by simp [i]))))

-- Same antipodal change of variables as in QG.Scalar.Measurements.Area.Modular.AreaFlux.
open scoped Pointwise

private def antipode (n : Angle) : Angle :=
  ⟨-n.val, by simpa only [mem_sphere_iff_norm, sub_zero, norm_neg] using n.property⟩

private def antipodeEquiv : Angle ≃ᵐ Angle where
  toFun := antipode
  invFun := antipode
  left_inv n := Subtype.ext (neg_neg n.val)
  right_inv n := Subtype.ext (neg_neg n.val)
  measurable_toFun := measurable_subtype_coe.neg.subtype_mk
  measurable_invFun := measurable_subtype_coe.neg.subtype_mk

private theorem antipode_preserving : MeasurePreserving antipodeEquiv solid solid := by
  refine ⟨antipodeEquiv.measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply antipodeEquiv.measurable hs, solid,
    Measure.toSphere_apply' _ (antipodeEquiv.measurable hs), Measure.toSphere_apply' _ hs]
  let S : Set Space3 := Ioo (0 : ℝ) 1 • (Subtype.val '' s)
  have he : Ioo (0 : ℝ) 1 • (Subtype.val '' (antipodeEquiv ⁻¹' s)) =
      (fun x : Space3 => -x) ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨r, hr, _, ⟨n, hn, rfl⟩, rfl⟩
      exact Set.mem_smul.mpr ⟨r, hr, -n.val, ⟨antipode n, hn, rfl⟩, smul_neg r n.val⟩
    · intro hx
      change -x ∈ S at hx
      obtain ⟨r, hr, _, ⟨n, hn, rfl⟩, h⟩ := Set.mem_smul.mp hx
      have he := congrArg Neg.neg h
      rw [neg_neg, ← smul_neg] at he
      refine Set.mem_smul.mpr ⟨r, hr, -n.val, ⟨antipode n, ?_, rfl⟩, he⟩
      change antipode (antipode n) ∈ s
      have hN : antipode (antipode n) = n := Subtype.ext (neg_neg n.val)
      simpa only [hN] using hn
  rw [he]
  exact congrArg (_ * ·) (MeasurePreserving.measure_preimage_equiv
    (f := MeasurableEquiv.neg Space3) (Measure.measurePreserving_neg (volume : Measure Space3)) S)

private theorem continuous_antipode : Continuous antipode :=
  continuous_subtype_val.neg.subtype_mk _

private theorem screen_antipode {u : Angle → Fibre} (hs : ∀ n, Screen n.val (u n)) (n : Angle) :
    Screen n.val (u (antipode n)) := by
  have h := hs (antipode n)
  refine ⟨h.1, h.2.1, fun j => ?_⟩
  simpa [antipode, PiLp.neg_apply, neg_mul, Finset.sum_neg_distrib] using h.2.2 j

open TerminalPhysicalReflection (angularParity angularFiber_neg)

private theorem tensorCoefficient_antipode_zero {u : Angle → Fibre} (i : ModeIndex)
    (hc : tensorCoefficient u i = 0) : tensorCoefficient (u ∘ antipode) i = 0 := by
  have hh := antipode_preserving.integral_comp' (fun n =>
    ∑ a : Component, u n a * (angularFiber modes i n.val a : ℂ))
  change (∫ n : Angle, ∑ a : Component, u (antipode n) a *
    (angularFiber modes i (-n.val) a : ℂ) ∂solid) = tensorCoefficient u i at hh
  have ha : (angularParity i : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    unfold angularParity
    split <;> simp
  rw [hc] at hh
  simp_rw [angularFiber_neg, Complex.ofReal_mul,
    mul_left_comm (u (antipode _) _) (angularParity i : ℂ), ← Finset.mul_sum, integral_const_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left ha

open private tensorCoefficient_integrable tensorCoefficient_add tensorCoefficient_smul
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalTensorHarmonics

private theorem tensorCoefficient_realLinear {u : Angle → Fibre}
    (hu : ∀ a : Component, Continuous (fun n => u n a)) (q : ℂ →L[ℝ] ℝ) (i : ModeIndex) :
    tensorCoefficient (fun n a => (q (u n a) : ℂ)) i = (q (tensorCoefficient u i) : ℂ) := by
  have hI : Integrable (fun n : Angle => ∑ a : Component,
      u n a * (angularFiber modes i n.val a : ℂ)) solid := tensorCoefficient_integrable hu i
  have he (n : Angle) :
      (∑ a : Component, q (u n a) * angularFiber modes i n.val a) =
        q (∑ a : Component, u n a * (angularFiber modes i n.val a : ℂ)) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [mul_comm (u n a), ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
  unfold tensorCoefficient
  simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_sum, integral_complex_ofReal, he]
  rw [q.integral_comp_comm hI]

private def parityLift (D p : ℕ) (P : CartesianPolynomial) : CartesianPolynomial :=
  ∑ i ∈ Finset.range (P.totalDegree + 1),
    if i % 2 = p then radiusSquared ^ (D - i / 2) * homogeneousComponent i P else 0

private theorem parityLift_homogeneous (D p : ℕ) (P : CartesianPolynomial) (hP : P.totalDegree ≤ D) :
    (parityLift D p P).IsHomogeneous (2 * D + p) := by
  unfold parityLift
  apply IsHomogeneous.sum
  intro i hi
  by_cases hp : i % 2 = p
  · rw [ite_eq_left hp]
    have hi' := Finset.mem_range.mp hi
    rw [show 2 * D + p = 2 * (D - i / 2) + i by omega]
    exact ((radiusSquared_homogeneous.pow (D - i / 2)).mul
      (homogeneousComponent_isHomogeneous i P))
  · rw [ite_eq_right hp]
    exact isHomogeneous_zero Axis ℝ _

private theorem eval_parityLift_add (D : ℕ) (P : CartesianPolynomial) :
    restrictSpherePolynomial (parityLift D 0 P) + restrictSpherePolynomial (parityLift D 1 P) =
      restrictSpherePolynomial P := by
  simp only [parityLift, map_sum, ← Finset.sum_add_distrib]
  have hsum := congrArg restrictSpherePolynomial (sum_homogeneousComponent P)
  rw [map_sum] at hsum
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : i % 2 = 0 ∨ i % 2 = 1 := by omega
  rcases hi with hi | hi <;> simp [hi, restrictSpherePolynomial_radius]

private theorem eval_homogeneous_antipode {P : CartesianPolynomial} {d : ℕ}
    (hP : P.IsHomogeneous d) (n : Angle) :
    restrictSpherePolynomial P (antipode n) = (-1 : ℝ) ^ d * restrictSpherePolynomial P n := by
  change polynomialFunction P (-n.val) = _
  rw [← neg_one_smul ℝ n.val, polynomialFunction_homogeneous hP]
  rfl

private theorem tensorAngularRestriction_homogeneous_zero (d : ℕ) (M : PolynomialTensor)
    (hM : ∀ i j, (M i j).IsHomogeneous d)
    (hs : ∀ n, Screen n.val (tensorAngularRestriction M n))
    (hcoeff : ∀ i : ModeIndex, i.type ≠ .scalar →
      tensorCoefficient (tensorAngularRestriction M) i = 0) :
    tensorAngularRestriction M = 0 := by
  have hsym (i j : Axis) : M i j = M j i := by
    apply sub_eq_zero.mp
    apply homogeneous_eq_zero_of_sphere ((hM i j).sub (hM j i))
    intro n
    have he := Complex.ofReal_injective ((hs n).1 i j)
    simp only [map_sub, ContinuousMap.sub_apply, sub_eq_zero]
    exact he
  have htr : (∑ i : Axis, M i i) = 0 := by
    apply homogeneous_eq_zero_of_sphere (d := d)
      (IsHomogeneous.sum _ _ _ (fun i _ => hM i i))
    intro n
    have he := (hs n).2.1
    simp only [tensorAngularRestriction, tt, Sum.elim_inl, ← Complex.ofReal_sum,
      Complex.ofReal_eq_zero] at he
    simpa [map_sum, ContinuousMap.sum_apply] using he
  have ht (j : Axis) : normalContract (fun i => M i j) = 0 := by
    apply homogeneous_eq_zero_of_sphere (d := 1 + d)
    · unfold normalContract
      apply IsHomogeneous.sum
      intro i _
      exact (isHomogeneous_X (R := ℝ) i).mul (hM i j)
    · intro n
      have he := (hs n).2.2 j
      simp only [tensorAngularRestriction, tt, Sum.elim_inl, ← Complex.ofReal_mul,
        ← Complex.ofReal_sum, Complex.ofReal_eq_zero] at he
      simpa [normalContract, restrictSpherePolynomial, polynomialFunction] using he
  rw [homogeneousTensor_separation d M hM hsym htr ht hcoeff]
  funext n a
  cases a <;> simp [tensorAngularRestriction]

/-- Separation on the sphere of any real polynomial matrix whose
restriction is screened and orthogonal to the two canonical species. -/
private theorem tensorAngularRestriction_zero (M : PolynomialTensor)
    (hs : ∀ n, Screen n.val (tensorAngularRestriction M n))
    (hcoeff : ∀ i : ModeIndex, i.type ≠ .scalar →
      tensorCoefficient (tensorAngularRestriction M) i = 0) :
    tensorAngularRestriction M = 0 := by
  let D := ∑ i : Axis, ∑ j : Axis, (M i j).totalDegree
  have hD (i j : Axis) : (M i j).totalDegree ≤ D :=
    (Finset.single_le_sum (fun k _ => Nat.zero_le (M i k).totalDegree) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _ => Nat.zero_le (∑ j : Axis, (M k j).totalDegree)) (Finset.mem_univ i))
  let E : PolynomialTensor := fun i j => parityLift D 0 (M i j)
  let O : PolynomialTensor := fun i j => parityLift D 1 (M i j)
  let U := tensorAngularRestriction M
  have hE (i j : Axis) : (E i j).IsHomogeneous (2 * D) := by
    simpa only [add_zero] using parityLift_homogeneous D 0 _ (hD i j)
  have hO (i j : Axis) : (O i j).IsHomogeneous (2 * D + 1) :=
    parityLift_homogeneous D 1 _ (hD i j)
  have hsum : tensorAngularRestriction E + tensorAngularRestriction O = U := by
    funext n a
    rcases a with ⟨i,j⟩ | a
    · have h := congrArg (fun f : C(Angle, ℝ) => f n) (eval_parityLift_add D (M i j))
      simpa [U, E, O, tensorAngularRestriction, ← Complex.ofReal_add] using congrArg Complex.ofReal h
    · simp [U, tensorAngularRestriction]
  have hdiff : tensorAngularRestriction E - tensorAngularRestriction O = U ∘ antipode := by
    have he (i j : Axis) (n : Angle) :
        restrictSpherePolynomial (E i j) (antipode n) = restrictSpherePolynomial (E i j) n := by
      rw [eval_homogeneous_antipode (hE i j), pow_mul]
      simp
    have ho (i j : Axis) (n : Angle) :
        restrictSpherePolynomial (O i j) (antipode n) = -restrictSpherePolynomial (O i j) n := by
      rw [eval_homogeneous_antipode (hO i j), pow_succ, pow_mul]
      simp
    funext n a
    have h := congrFun (congrFun hsum (antipode n)) a
    rcases a with ⟨i,j⟩ | a
    · simpa [tensorAngularRestriction, he, ho, sub_eq_add_neg] using h
    · simp [U, tensorAngularRestriction]
  have hErepr : tensorAngularRestriction E = (1 / 2 : ℂ) • (U + U ∘ antipode) := by
    rw [← hdiff, ← hsum]
    funext n a
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hOrepr : tensorAngularRestriction O = (1 / 2 : ℂ) • (U + (-1 : ℂ) • (U ∘ antipode)) := by
    rw [← hdiff, ← hsum]
    funext n a
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hUcont (a : Component) : Continuous (fun n => U n a) := by
    rcases a with ⟨i,j⟩ | a
    · exact Complex.continuous_ofReal.comp (restrictSpherePolynomial (M i j)).continuous
    · exact continuous_const
  have hAcont (a : Component) : Continuous (fun n => (U ∘ antipode) n a) :=
    (hUcont a).comp continuous_antipode
  have hEzero : tensorAngularRestriction E = 0 := by
    apply tensorAngularRestriction_homogeneous_zero _ _ hE
    · intro n
      rw [hErepr]
      exact QG.Boson.screen_smul _ (QG.Boson.screen_add (hs n) (screen_antipode hs n))
    · intro i hi
      rw [hErepr, tensorCoefficient_smul, tensorCoefficient_add hUcont hAcont,
        hcoeff i hi, tensorCoefficient_antipode_zero i (hcoeff i hi)]
      simp
  have hOzero : tensorAngularRestriction O = 0 := by
    apply tensorAngularRestriction_homogeneous_zero _ _ hO
    · intro n
      rw [hOrepr]
      exact QG.Boson.screen_smul _ (QG.Boson.screen_add (hs n)
        (QG.Boson.screen_smul _ (screen_antipode hs n)))
    · intro i hi
      have hNcont (a : Component) : Continuous (fun n => ((-1 : ℂ) • (U ∘ antipode)) n a) :=
        (hAcont a).const_mul (-1 : ℂ)
      rw [hOrepr, tensorCoefficient_smul,
        tensorCoefficient_add hUcont hNcont,
        tensorCoefficient_smul, hcoeff i hi, tensorCoefficient_antipode_zero i (hcoeff i hi)]
      simp
  change U = 0
  rw [← hsum, hEzero, hOzero, zero_add]

private def HasPolynomialComponents (f : Angle → ℂ) : Prop :=
  ∃ P Q : CartesianPolynomial, ∀ n, f n =
    (restrictSpherePolynomial P n : ℂ) + Complex.I * (restrictSpherePolynomial Q n : ℂ)

private theorem polynomialComponents_real (P : CartesianPolynomial) :
    HasPolynomialComponents (fun n => (restrictSpherePolynomial P n : ℂ)) :=
  ⟨P, 0, fun n => by simp⟩

private theorem polynomialComponents_zero : HasPolynomialComponents 0 :=
  ⟨0, 0, fun n => by simp⟩

private theorem polynomialComponents_add {f g : Angle → ℂ} (hf : HasPolynomialComponents f)
    (hg : HasPolynomialComponents g) : HasPolynomialComponents (f + g) := by
  obtain ⟨P, Q, hf⟩ := hf
  obtain ⟨U, V, hg⟩ := hg
  refine ⟨P + U, Q + V, fun n => ?_⟩
  simp [hf, hg]
  ring

private theorem polynomialComponents_smul (c : ℂ) {f : Angle → ℂ}
    (hf : HasPolynomialComponents f) : HasPolynomialComponents (c • f) := by
  obtain ⟨P, Q, hf⟩ := hf
  refine ⟨C c.re * P - C c.im * Q, C c.re * Q + C c.im * P, fun n => ?_⟩
  apply Complex.ext <;> simp [hf, Complex.mul_re, Complex.mul_im]

private theorem polynomialComponents_sub {f g : Angle → ℂ} (hf : HasPolynomialComponents f)
    (hg : HasPolynomialComponents g) : HasPolynomialComponents (f - g) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ g]
  exact polynomialComponents_add hf (polynomialComponents_smul _ hg)

private theorem polynomialComponents_continuous {f : Angle → ℂ}
    (hf : HasPolynomialComponents f) : Continuous f := by
  obtain ⟨P, Q, hf⟩ := hf
  rw [funext hf]
  exact (Complex.continuous_ofReal.comp (restrictSpherePolynomial P).continuous).add
    ((Complex.continuous_ofReal.comp (restrictSpherePolynomial Q).continuous).const_mul _)

private theorem scalarCut_polynomialComponents {m : ℕ} {f : Angle → ℂ}
    (hf : f ∈ scalarCutSpan m) : HasPolynomialComponents f := by
  unfold scalarCutSpan at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨j, rfl⟩ := hf
    exact polynomialComponents_real _
  | zero => exact polynomialComponents_zero
  | add u v hu hv ihu ihv => exact polynomialComponents_add ihu ihv
  | smul c u hu ihu => exact polynomialComponents_smul c ihu

private theorem projected_realTensor_zero {u : Angle → Fibre}
    (hu : ∀ a : Component, Continuous (fun n => u n a))
    (hs : ∀ n, u n sc = 0 ∧ Screen n.val (u n))
    (hcoeff : ∀ i : ModeIndex, i.type ≠ .scalar → tensorCoefficient u i = 0)
    (q : ℂ →L[ℝ] ℝ)
    (hpoly : ∀ i j : Axis, ∃ P : CartesianPolynomial, ∀ n,
      q (u n (tt i j)) = restrictSpherePolynomial P n) :
    ∀ n a, q (u n a) = 0 := by
  choose M hM using hpoly
  have he : tensorAngularRestriction M = fun n a => (q (u n a) : ℂ) := by
    funext n a
    rcases a with ⟨i,j⟩ | a
    · exact congrArg Complex.ofReal (hM i j n).symm
    · cases a
      simp [tensorAngularRestriction, show u n (Sum.inr ()) = 0 from (hs n).1]
  have hz : tensorAngularRestriction M = 0 := by
    apply tensorAngularRestriction_zero M
    · intro n
      rw [he]
      have h := (hs n).2
      refine ⟨fun i j => congrArg (fun z : ℂ => (q z : ℂ)) (h.1 i j), ?_, fun j => ?_⟩
      · have htr := congrArg q h.2.1
        simpa only [map_sum, map_zero, ← Complex.ofReal_sum, Complex.ofReal_eq_zero] using htr
      · have ht := congrArg q (h.2.2 j)
        simp_rw [← Complex.real_smul, map_sum, map_smul, smul_eq_mul, map_zero] at ht
        simpa only [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_eq_zero] using ht
    · intro i hi
      rw [he, tensorCoefficient_realLinear hu q i, hcoeff i hi, map_zero, Complex.ofReal_zero]
  rw [he] at hz
  intro n a
  exact Complex.ofReal_eq_zero.mp (congrFun (congrFun hz n) a)

/-- The canonical coefficients separate all polynomial TT screen fields.
Real and imaginary parts are separated on the same solid-angle measure. -/
private theorem finiteTensor_separation (u : Angle → Fibre)
    (hpoly : ∀ a : Component, HasPolynomialComponents (fun n => u n a))
    (hs : ∀ n, u n sc = 0 ∧ Screen n.val (u n))
    (hcoeff : ∀ i : ModeIndex, i.type ≠ .scalar → tensorCoefficient u i = 0) :
    u = 0 := by
  have hu (a : Component) : Continuous (fun n => u n a) :=
    polynomialComponents_continuous (hpoly a)
  have hre := projected_realTensor_zero hu hs hcoeff Complex.reCLM (by
    intro i j
    obtain ⟨P, Q, h⟩ := hpoly (tt i j)
    exact ⟨P, fun n => by simp [h n, Complex.mul_re]⟩)
  have him := projected_realTensor_zero hu hs hcoeff Complex.imCLM (by
    intro i j
    obtain ⟨P, Q, h⟩ := hpoly (tt i j)
    exact ⟨Q, fun n => by simp [h n, Complex.mul_im]⟩)
  funext n a
  exact Complex.ext (hre n a) (him n a)

open private TensorCutIndex canonicalTensorRow continuous_canonicalTensorRow
  tensorCoefficient_finsetSum tensorCoefficient_row from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalTensorHarmonics
open private canonical_tensor_screen from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularTranslation

/-- Orthogonal subtraction on the finite canonical cut, using finite
polynomial separation for the polynomial remainder. -/
theorem ttSpanIdentification : TTSpanIdentification := by
  intro m u hs hc
  let L := m + 2
  let I := TensorCutIndex L
  let : Fintype I := Fintype.ofFinite I
  let z (j : I) : Angle → Fibre := tensorCoefficient u j.val • canonicalTensorRow j.val
  let v : Angle → Fibre := ∑ j : I, z j
  have hUP (a : Component) : HasPolynomialComponents (fun n => u n a) :=
    scalarCut_polynomialComponents (hc a)
  have hU (a : Component) : Continuous (fun n => u n a) := polynomialComponents_continuous (hUP a)
  have hZ (j : I) (a : Component) : Continuous (fun n => z j n a) :=
    continuous_const.mul (continuous_canonicalTensorRow j.val a)
  have hV (a : Component) : Continuous (fun n => v n a) := by
    simp only [v, Finset.sum_apply]
    exact continuous_finsetSum _ fun j _ => hZ j a
  have hVprop (a : Component) (s : Finset I) :
      HasPolynomialComponents (fun n => (∑ j ∈ s, z j) n a) := by
    induction s using Finset.induction_on with
    | empty => exact polynomialComponents_zero
    | @insert j s hj ih =>
      obtain ⟨P, _, hP⟩ := tensorFiber_cartesian_polynomial j.val j.property.1 a
      have he : (fun n => canonicalTensorRow j.val n a) =
          (fun n => (restrictSpherePolynomial P n : ℂ)) :=
        funext fun n => congrArg Complex.ofReal (hP n)
      have hZP : HasPolynomialComponents (fun n => z j n a) := by
        exact polynomialComponents_smul _ (he.symm ▸ polynomialComponents_real P)
      simp only [Finset.sum_insert hj, Pi.add_apply]
      exact polynomialComponents_add hZP ih
  have hVscreen (n : Angle) (s : Finset I) :
      (∑ j ∈ s, z j) n sc = 0 ∧ Screen n.val ((∑ j ∈ s, z j) n) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp, by simpa using QG.Boson.screen_zero n.val⟩
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj, Pi.add_apply]
      refine ⟨?_, QG.Boson.screen_add (QG.Boson.screen_smul _
        (canonical_tensor_screen j.val j.property.1 n)) ih.2⟩
      rw [ih.1, add_zero]
      simp [z, canonicalTensorRow, angularFiber, j.property.1, sc]
  have hv (n : Angle) : v n sc = 0 ∧ Screen n.val (v n) := hVscreen n Finset.univ
  have hC (i : ModeIndex) (hi : i.type ≠ .scalar) :
      tensorCoefficient v i = tensorCoefficient u i := by
    rw [show v = ∑ j : I, z j from rfl,
      tensorCoefficient_finsetSum _ _ (fun j _ => hZ j)]
    simp only [z, tensorCoefficient_smul, tensorCoefficient_row]
    by_cases hb : i.degree ≤ L
    · let j : I := ⟨i, hi, hb⟩
      rw [Finset.sum_eq_single (a := j)]
      · simp [j]
      · intro k _ hk
        simp [show k.val ≠ i from fun h => hk (Subtype.ext h)]
      · simp
    · have hz : tensorCoefficient u i = 0 :=
        tensorCoefficient_eq_zero_above_cutoff (fun n => (hs n).2) hc i hi (by
          dsimp [L] at hb
          split <;> omega)
      rw [hz]
      apply Finset.sum_eq_zero
      intro j _
      have hne : j.val ≠ i := fun he => hb (he ▸ j.property.2)
      simp [hne]
  have hW : u - v = 0 := by
    apply finiteTensor_separation
    · intro a
      exact polynomialComponents_sub (hUP a) (hVprop a Finset.univ)
    · intro n
      refine ⟨by simp [(hs n).1, (hv n).1], ?_⟩
      change Screen n.val (u n - v n)
      rw [sub_eq_add_neg, ← neg_one_smul ℂ (v n)]
      exact QG.Boson.screen_add (hs n).2 (QG.Boson.screen_smul _ (hv n).2)
    · intro i hi
      have hneg (a : Component) : Continuous (fun n => ((-1 : ℂ) • v) n a) :=
        continuous_const.mul (hV a)
      rw [sub_eq_add_neg, ← neg_one_smul ℂ v, tensorCoefficient_add hU hneg,
        tensorCoefficient_smul, hC i hi]
      ring
  rw [sub_eq_zero.mp hW]
  apply Submodule.sum_mem
  intro j _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem phaseTaylor_mul_retained_tensor_mem {R h : ℝ} (hR : 0 ≤ R) (X : Space3)
    (i : ModeIndex) (hi : i.type ≠ .scalar) (hb : i.degree + 2 + 2 ≤ taylorDegree R) :
    (fun n a => phaseTaylor (taylorDegree R) (translationArgument X h n) *
      (angularFiber modes i n.val a : ℂ)) ∈ tensorCutSpan (angularCut R) :=
  phaseTaylor_mul_canonical_tensor_mem ttSpanIdentification hR X i hi hb

end QG.Scalar.Evaporation.TerminalTensorSeparation
