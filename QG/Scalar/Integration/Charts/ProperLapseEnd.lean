import QG.Scalar.Integration.Charts.ProperShiftEnd
import QG.Scalar.Integration.Charts.ProperSliceRegularity

/-! The exact lapse cutoff correction in the ADM pairing. -/

noncomputable section

open Filter MeasureTheory Metric
open scoped Topology BoundedContinuousFunction

namespace QG.Scalar.Integration

open QG.Canonical.ProperChange QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian

/-- The terms in the covariant lapse Hessian with a derivative on the cutoff. -/
def lapseCutoffHessian (h : Metric3) (χ N : Function3) (r : Space3) : Mat3 :=
  Matrix.of fun i j => N r * covHess h χ i j r +
    partialD χ i r * partialD N j r + partialD N i r * partialD χ j r

private theorem lapse_hessian_mul (h : Metric3) {χ N : Function3}
    (hχ : ContDiff ℝ 2 χ) (hN : ContDiff ℝ 2 N) (r : Space3) :
    CurvatureChange.hessian h (fun x => χ x * N x) r =
      χ r • CurvatureChange.hessian h N r + lapseCutoffHessian h χ N r := by
  have hdχ := hχ.differentiable (by decide)
  have hdN := hN.differentiable (by decide)
  have h1 (j : Axis) : partialD (fun x => χ x * N x) j =
      fun x => χ x * partialD N j x + N x * partialD χ j x :=
    funext fun x => partialD_mul (hdχ x) (hdN x) j
  ext i j
  simp only [CurvatureChange.hessian, lapseCutoffHessian, Matrix.of_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, covHess, h1, mul_add, Finset.sum_add_distrib]
  have hA : DifferentiableAt ℝ (fun x => χ x * partialD N j x) r :=
    (hdχ r).mul ((partialD_smooth (m := 1) hN j).differentiable one_ne_zero r)
  have hB : DifferentiableAt ℝ (fun x => N x * partialD χ j x) r :=
    (hdN r).mul ((partialD_smooth (m := 1) hχ j).differentiable one_ne_zero r)
  rw [show partialD (fun x => χ x * partialD N j x + N x * partialD χ j x) i r =
      partialD (fun x => χ x * partialD N j x) i r +
        partialD (fun x => N x * partialD χ j x) i r by
    exact congrArg (fun L : Space3 →L[ℝ] ℝ => L (axis i)) (fderiv_fun_add hA hB),
    partialD_mul (hdχ r) ((partialD_smooth (m := 1) hN j).differentiable one_ne_zero r),
    partialD_mul (hdN r) ((partialD_smooth (m := 1) hχ j).differentiable one_ne_zero r)]
  have hcomm (q f : Function3) : (∑ a, gamma3 h r a i j * (q r * partialD f a r)) =
      q r * ∑ a, gamma3 h r a i j * partialD f a r := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hcomm χ N, hcomm N χ]
  ring

/-- Coefficient of the lapse from the scalar momentum divergence. -/
def lapseScalarFlux (A : SliceData) (i : Axis) (r : Space3) : ℝ :=
  ∑ j, densInv A.1 r i j * partialD A.2.2.1 j r

/-- The cutoff correction in the lapse pairing, as a curvature term and a
scalar-momentum flux term. -/
def lapseCutoffDensity (c : Constants) (A T : SliceData) (χ N : Function3) (r : Space3) : ℝ :=
  let B := (A.1 r)⁻¹
  let E := lapseCutoffHessian A.1 χ N r
  dot3 ((Real.sqrt (A.1 r).det / c.gamma) • (dot3 B E • B - raised B E)) (T.1 r) -
    (∑ i, partialD χ i r * (N r * lapseScalarFlux A i r)) * T.2.2.1 r

private theorem raised_add_right (B E H : Mat3) :
    raised B (E+H) = raised B E + raised B H := by
  ext i j
  simp only [raised, Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

private theorem raised_scale_right (B E : Mat3) (a : ℝ) :
    raised B (a • E) = a • raised B E := by
  ext i j
  simp only [raised, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private theorem lapse_stress_mul (c : Constants) (z : Fields) (P : Potentials)
    {χ N : Function3} (hχ : ContDiff ℝ 2 χ) (hN : ContDiff ℝ 2 N) (r : Space3) :
    Hamiltonian.stress c z P (fun x => χ x * N x) r =
      χ r • Hamiltonian.stress c z P N r +
        let B := (z.metric c P r)⁻¹
        let E := lapseCutoffHessian (z.metric c P) χ N r
        (Real.sqrt (z.metric c P r).det / c.gamma) • (dot3 B E • B - raised B E) := by
  let B := (z.metric c P r)⁻¹
  let H := CurvatureChange.hessian (z.metric c P) N r
  have ht : dot3 B (χ r • H) = χ r * dot3 B H := by
    rw [dot3_comm B _, dot3_scale, dot3_comm H B]
  rw [Hamiltonian.stress, Hamiltonian.stress, CurvatureChange.load, CurvatureChange.load,
    lapse_hessian_mul _ hχ hN, raised_add_right, raised_scale_right, dot3_add_right, ht]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem lapse_flux_mul (A : SliceData) (χ N : Function3) (r : Space3)
    (hχ : DifferentiableAt ℝ χ r)
    (hf : ∀ i, DifferentiableAt ℝ (fun x => N x * lapseScalarFlux A i x) r) :
    divergence (fun i x => (χ x * N x) * lapseScalarFlux A i x) r =
      χ r * divergence (fun i x => N x * lapseScalarFlux A i x) r +
        ∑ i, partialD χ i r * (N r * lapseScalarFlux A i r) := by
  simp only [divergence, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he : (fun x => (χ x * N x) * lapseScalarFlux A i x) =
      fun x => χ x * (N x * lapseScalarFlux A i x) := funext fun _ => mul_assoc _ _ _
  rw [he, partialD_mul hχ (hf i), mul_comm (N r * lapseScalarFlux A i r)]

/-- Exact lapse product formula on the canonical pairing. -/
theorem lapseCutoff_pairing (c : Constants) (A T : SliceData) {χ N : Function3}
    (hχ : ContDiff ℝ 2 χ) (hN : ContDiff ℝ 2 N) (r : Space3)
    (hf : ∀ i, DifferentiableAt ℝ (fun x => N x * lapseScalarFlux A i x) r) :
    pairingDensity (sliceGenerator c A ⟨fun x => χ x * N x,0⟩) T r =
      χ r * pairingDensity (sliceGenerator c A ⟨N,0⟩) T r + lapseCutoffDensity c A T χ N r := by
  have hm : metricLie A.1 0 r = 0 := by ext i j; simp [metricLie, lieMetric, partialD]
  have hp : momentumLie A.2.1 0 r = 0 := by ext i j; simp [momentumLie, partialD]
  have hflow (L : Function3) :
      scalarFlow A.1 (sliceFields c A) L 0 = fun i x => L x * lapseScalarFlux A i x := by
    funext i x
    simp [scalarFlow, lapseScalarFlux, sliceFields]
  have hstress := lapse_stress_mul c (sliceFields c A) slicePotentials hχ hN r
  rw [sliceFields_metric] at hstress
  change pairing (generator c (sliceFields c A) slicePotentials (fun x => χ x * N x) 0 r)
      (directionAt T r) = χ r * pairing (generator c (sliceFields c A) slicePotentials N 0 r)
        (directionAt T r) + lapseCutoffDensity c A T χ N r
  simp only [generator, sliceFields_metric, sliceFields_momentum, hm, hp, add_zero,
    zero_sub, Pi.zero_apply, zero_mul, Finset.sum_const_zero, hflow, hstress,
    lapse_flux_mul A χ N r (hχ.differentiable (by decide) r) hf, pairing, directionAt,
    lapseCutoffDensity, neg_add, dot3_add_left, dot3_scale]
  have hneg (B D : Mat3) : dot3 (-B) D = -dot3 B D := by
    simp only [dot3, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
  simp only [hneg, dot3_scale]
  ring

/-- Coefficient of each entry of the cutoff Hessian in the pairing. -/
def lapseHessianWeight (c : Constants) (A T : SliceData) : Metric3 := fun r =>
  let B := (A.1 r)⁻¹
  Matrix.of fun k l => (Real.sqrt (A.1 r).det / c.gamma) *
    (B k l * dot3 B (T.1 r) - ∑ i, ∑ j, B i k * B j l * T.1 r i j)

/-- Weight of the first cutoff derivative multiplying the undifferentiated
lapse. This includes the connection and scalar-momentum terms. -/
def lapseGradientWeight (c : Constants) (A T : SliceData) : Vector3 := fun a r =>
  -(∑ i, ∑ j, lapseHessianWeight c A T r i j * gamma3 A.1 r a i j) -
    lapseScalarFlux A a r * T.2.2.1 r

private theorem swap_double_sums (f : Axis → Axis → Axis → Axis → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  calc
    _ = ∑ i, ∑ k, ∑ l, ∑ j, f i j k l :=
      Finset.sum_congr rfl fun i _ => (sum_cycle (fun k l j => f i j k l)).symm
    _ = ∑ k, ∑ i, ∑ l, ∑ j, f i j k l := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm

private theorem lapse_hessian_dot (c : Constants) (A T : SliceData) (r : Space3) (E : Mat3) :
    let B := (A.1 r)⁻¹
    dot3 ((Real.sqrt (A.1 r).det / c.gamma) • (dot3 B E • B - raised B E)) (T.1 r) =
      dot3 (lapseHessianWeight c A T r) E := by
  let B := (A.1 r)⁻¹
  let S := T.1 r
  let a := Real.sqrt (A.1 r).det / c.gamma
  change dot3 (a • (dot3 B E • B - raised B E)) S = _
  rw [dot3_scale, dot3_sub_left, dot3_scale]
  have h₁ : dot3 B E * dot3 B S = ∑ k, ∑ l, (B k l * dot3 B S) * E k l := by
    change (∑ i, ∑ j, B i j * E i j) * dot3 B S = _
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h₂ : dot3 (raised B E) S = ∑ k, ∑ l, (∑ i, ∑ j, B i k * B j l * S i j) * E k l := by
    simp only [dot3, raised, Matrix.of_apply, Finset.sum_mul]
    rw [swap_double_sums]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h₁,h₂]
  change _ = ∑ i, ∑ j, a *
    (B i j * dot3 B S - ∑ k, ∑ l, B k i * B l j * S k l) * E i j
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]

/-- Separation of the pure Hessian, lapse-gradient, and lower-order terms. -/
theorem lapseCutoffDensity_eq_sum (c : Constants) (A T : SliceData) (χ N : Function3) (r : Space3) :
    lapseCutoffDensity c A T χ N r =
      (∑ i, ∑ j, lapseHessianWeight c A T r i j *
        (N r * partialD (partialD χ j) i r + partialD χ i r * partialD N j r +
          partialD N i r * partialD χ j r)) +
      ∑ i, lapseGradientWeight c A T i r * (N r * partialD χ i r) := by
  dsimp only [lapseCutoffDensity]
  rw [lapse_hessian_dot c A T r _]
  simp only [dot3, lapseCutoffHessian, Matrix.of_apply, covHess, lapseGradientWeight,
    mul_add, mul_sub, sub_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
  have he :
      (∑ i, ∑ j, ∑ a, lapseHessianWeight c A T r i j * (N r * (gamma3 A.1 r a i j * partialD χ a r))) =
        ∑ a, ∑ i, ∑ j, lapseHessianWeight c A T r i j * gamma3 A.1 r a i j * (N r * partialD χ a r) := by
    rw [sum_cycle]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  rw [he]
  have hf : (∑ i, partialD χ i r * (N r * lapseScalarFlux A i r) * T.2.2.1 r) =
      ∑ i, lapseScalarFlux A i r * T.2.2.1 r * (N r * partialD χ i r) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hf]
  ring

private def lapseDerivativeFlux (B : Metric3) (χ : Function3) : Vector3 := fun i r =>
  ∑ j, (B r i j + B r j i) * partialD χ j r

private def lapseCutoffValue (B : Metric3) (D : Vector3) (χ : Function3) : Function3 := fun r =>
  (∑ i, ∑ j, B r i j * partialD (partialD χ j) i r) + ∑ i, D i r * partialD χ i r

/-- Coefficient of the undifferentiated lapse after integration by parts
on the bounded support of the cutoff derivatives. -/
def lapseCutoffAfterIBP (B : Metric3) (D : Vector3) (χ : Function3) : Function3 := fun r =>
  lapseCutoffValue B D χ r - divergence (lapseDerivativeFlux B χ) r

private theorem lapseCutoff_decomp (c : Constants) (A T : SliceData) (χ N : Function3) (r : Space3) :
    lapseCutoffDensity c A T χ N r =
      N r * lapseCutoffValue (lapseHessianWeight c A T) (lapseGradientWeight c A T) χ r +
        ∑ i, partialD N i r * lapseDerivativeFlux (lapseHessianWeight c A T) χ i r := by
  let B := lapseHessianWeight c A T
  let D := lapseGradientWeight c A T
  rw [lapseCutoffDensity_eq_sum]
  change (∑ i, ∑ j, B r i j *
    (N r * partialD (partialD χ j) i r + partialD χ i r * partialD N j r +
      partialD N i r * partialD χ j r)) + ∑ i, D i r * (N r * partialD χ i r) = _
  simp only [lapseCutoffValue, lapseDerivativeFlux, mul_add, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  have hswap : (∑ i, ∑ j, B r i j * (partialD χ i r * partialD N j r)) =
      ∑ i, ∑ j, partialD N i r * (B r j i * partialD χ j r) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hswap]
  have hA : (∑ i, ∑ j, B r i j * (N r * partialD (partialD χ j) i r)) =
      ∑ i, ∑ j, N r * (B r i j * partialD (partialD χ j) i r) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hB : (∑ i, ∑ j, B r i j * (partialD N i r * partialD χ j r)) =
      ∑ i, ∑ j, partialD N i r * (B r i j * partialD χ j r) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hD : (∑ i, D i r * (N r * partialD χ i r)) =
      ∑ i, N r * (D i r * partialD χ i r) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [hA,hB,hD]
  ring

private theorem derivativeFlux_smooth {B : Metric3} {χ : Function3}
    (hB : MatSmooth 1 B) (hχ : ContDiff ℝ 2 χ) (i : Axis) :
    ContDiff ℝ 1 (lapseDerivativeFlux B χ i) :=
  ContDiff.sum fun j _ => ((hB i j).add (hB j i)).mul (partialD_smooth (m := 1) hχ j)

private theorem derivativeFlux_compact (B : Metric3) {χ : Function3}
    (hK : HasCompactSupport χ) (i : Axis) : HasCompactSupport (lapseDerivativeFlux B χ i) := by
  apply hK.mono'
  intro r hr
  by_contra hn
  have hz (j : Axis) : partialD χ j r = 0 := by
    simp [partialD, fderiv_of_notMem_tsupport ℝ hn]
  exact hr (by simp [lapseDerivativeFlux, hz])

private theorem lapseCutoffValue_mul_integrable {B : Metric3} {D : Vector3} {χ N : Function3}
    (hχ : ContDiff ℝ 2 χ) (hK : HasCompactSupport χ) (hN : Continuous N)
    (hB : MatSmooth 1 B) (hD : ∀ i, Continuous (D i)) :
    Integrable (fun r => N r * lapseCutoffValue B D χ r) := by
  have h1 (i j : Axis) : Integrable (fun r => N r * (B r i j * partialD (partialD χ j) i r)) :=
    (hN.mul ((hB i j).continuous.mul
      (partialD_continuous (partialD_smooth (m := 1) hχ j) i))).integrable_of_hasCompactSupport
      (((hK.fderiv_apply ℝ (axis j)).fderiv_apply ℝ (axis i)).mul_left.mul_left)
  have h2 (i : Axis) : Integrable (fun r => N r * (D i r * partialD χ i r)) :=
    (hN.mul ((hD i).mul
      (partialD_continuous (hχ.of_le (by decide)) i))).integrable_of_hasCompactSupport
      ((hK.fderiv_apply ℝ (axis i)).mul_left.mul_left)
  simp only [lapseCutoffValue, mul_add, Finset.mul_sum]
  exact (integrable_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ (fun j _ => h1 i j))).add
    (integrable_finsetSum Finset.univ (fun i _ => h2 i))

/-- At each smooth compact cutoff the lapse correction is volume integrable. -/
theorem integrable_lapseCutoffDensity (c : Constants) (A T : SliceData) {χ N : Function3}
    (hχ : ContDiff ℝ 2 χ) (hK : HasCompactSupport χ) (hN : ContDiff ℝ 1 N)
    (hB : MatSmooth 1 (lapseHessianWeight c A T))
    (hD : ∀ i, Continuous (lapseGradientWeight c A T i)) : Integrable (lapseCutoffDensity c A T χ N) := by
  simp_rw [show lapseCutoffDensity c A T χ N = _ from funext (lapseCutoff_decomp c A T χ N)]
  exact (lapseCutoffValue_mul_integrable hχ hK hN.continuous hB hD).add
    (integrable_finsetSum Finset.univ fun i _ => ((partialD_continuous hN i).mul
      (derivativeFlux_smooth hB hχ i).continuous).integrable_of_hasCompactSupport
      (derivativeFlux_compact _ hK i).mul_left)

/-- The signed integrated correction uses the lapse value only. -/
theorem lapseCutoff_integral_eq (c : Constants) (A T : SliceData) {χ N : Function3}
    (hχ : ContDiff ℝ 2 χ) (hK : HasCompactSupport χ) (hN : ContDiff ℝ 1 N)
    (hB : MatSmooth 1 (lapseHessianWeight c A T))
    (hD : ∀ i, Continuous (lapseGradientWeight c A T i)) :
    (∫ r, lapseCutoffDensity c A T χ N r) =
      ∫ r, N r * lapseCutoffAfterIBP (lapseHessianWeight c A T) (lapseGradientWeight c A T) χ r := by
  let B := lapseHessianWeight c A T
  let D := lapseGradientWeight c A T
  let V := lapseDerivativeFlux B χ
  have hV (i : Axis) := derivativeFlux_smooth hB hχ i
  have hVK (i : Axis) := derivativeFlux_compact B hK i
  have hL (i : Axis) : Integrable (fun r => partialD N i r * V i r) :=
    ((partialD_continuous hN i).mul (hV i).continuous).integrable_of_hasCompactSupport (hVK i).mul_left
  have hR (i : Axis) : Integrable (fun r => N r * partialD (V i) i r) :=
    (hN.continuous.mul (partialD_continuous (hV i) i)).integrable_of_hasCompactSupport
      ((hVK i).fderiv_apply ℝ (axis i)).mul_left
  have hIBP (i : Axis) : (∫ r, partialD N i r * V i r) = -(∫ r, N r * partialD (V i) i r) := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := N) (g := V i) (v := axis i) (hL i) (hR i)
      ((hN.continuous.mul (hV i).continuous).integrable_of_hasCompactSupport (hVK i).mul_left)
      (fun r _ => hN.differentiable one_ne_zero r) (fun r _ => (hV i).differentiable one_ne_zero r)
    change (∫ r, N r * partialD (V i) i r) = -(∫ r, partialD N i r * V i r) at h
    linarith
  have hVAL : Integrable (fun r => N r * lapseCutoffValue B D χ r) :=
    lapseCutoffValue_mul_integrable hχ hK hN.continuous hB hD
  have hdiv : Integrable (fun r => N r * divergence V r) := by
    simpa only [divergence, Finset.mul_sum] using integrable_finsetSum Finset.univ (fun i _ => hR i)
  simp_rw [lapseCutoff_decomp]
  change (∫ r, N r * lapseCutoffValue B D χ r + ∑ i, partialD N i r * V i r) =
    ∫ r, N r * (lapseCutoffValue B D χ r - divergence V r)
  simp only [mul_sub]
  rw [integral_add hVAL (integrable_finsetSum _ fun i _ => hL i),
    integral_sub hVAL hdiv, integral_finsetSum _ (fun i _ => hL i)]
  simp only [divergence, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hR i)]
  simp_rw [hIBP, Finset.sum_neg_distrib, sub_eq_add_neg]


private theorem cutoff_first_dilate {R : ℝ} (hR : 0 < R) (i : Axis) :
    partialD (shiftEndCutoff R hR) i =
      fun r => R⁻¹ * partialD (shiftEndCutoff 1 zero_lt_one) i (R⁻¹ • r) := by
  have he : (shiftEndCutoff R hR : Function3) =
      fun r => shiftEndCutoff 1 zero_lt_one (R⁻¹ • r) := by
    funext r
    simp only [ContDiffBump.apply, shiftEndCutoff, sub_zero,
      mul_div_cancel_right₀ _ hR.ne', div_one, inv_one, one_smul, mul_one]
  rw [he]
  funext r
  simp only [partialD, fderiv_comp_smul, smul_apply, smul_eq_mul]

private theorem cutoff_second_dilate {R : ℝ} (hR : 0 < R) (i j : Axis) :
    partialD (partialD (shiftEndCutoff R hR) j) i =
      fun r => (R⁻¹)^2 * partialD (partialD (shiftEndCutoff 1 zero_lt_one) j) i (R⁻¹ • r) := by
  rw [cutoff_first_dilate hR j, partialD_scale]
  funext r
  let f := partialD (shiftEndCutoff 1 zero_lt_one) j
  change R⁻¹ * fderiv ℝ (fun x => f (R⁻¹ • x)) r (axis i) =
    (R⁻¹)^2 * fderiv ℝ f (R⁻¹ • r) (axis i)
  rw [fderiv_comp_smul, smul_apply, smul_eq_mul, pow_two, mul_assoc]

/-- The two cutoff derivatives vanish off the same transition annulus. -/
theorem shiftEndCutoff_second_zero {R : ℝ} (hR : 0 < R) (i j : Axis) {r : Space3}
    (hr : ‖r‖ < R ∨ 2*R < ‖r‖) : partialD (partialD (shiftEndCutoff R hR) j) i r = 0 := by
  have ho : IsOpen {x : Space3 | ‖x‖ < R ∨ 2*R < ‖x‖} :=
    (isOpen_lt continuous_norm continuous_const).union (isOpen_lt continuous_const continuous_norm)
  have hn : ∀ᶠ x in 𝓝 r, ‖x‖ < R ∨ 2*R < ‖x‖ := ho.mem_nhds hr
  have he : partialD (shiftEndCutoff R hR) j =ᶠ[𝓝 r] fun _ => 0 :=
    hn.mono fun _ hx => shiftEndCutoff_partialD_zero hR j hx
  rw [partialD, (he.fderiv (𝕜 := ℝ)).eq_of_nhds]
  simp

/-- Uniform componentwise Hessian bound under dilation. -/
theorem shiftEndCutoff_second_bound :
    ∃ D ≥ (0 : ℝ), ∀ (R : ℝ) (hR : 0 < R) (i j : Axis) (r : Space3),
      ‖partialD (partialD (shiftEndCutoff R hR) j) i r‖ ≤ D/R^2 := by
  have hB (i j : Axis) : ∃ D : ℝ, ∀ r ∈ closedBall (0 : Space3) 2,
      ‖partialD (partialD (shiftEndCutoff 1 zero_lt_one) j) i r‖ ≤ D := by
    obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : Space3) 2).bddAbove_image
      (partialD_continuous (partialD_smooth (m := 1) (shiftEndCutoff 1 zero_lt_one).contDiff j) i).norm.continuousOn
    exact ⟨D, fun r hr => hD ⟨r,hr,rfl⟩⟩
  choose D hD using hB
  obtain ⟨M, hM⟩ := (Set.finite_range fun a : Axis × Axis => D a.1 a.2).bddAbove
  refine ⟨max 0 M, le_max_left _ _, fun R hR i j r => ?_⟩
  have hb : ‖partialD (partialD (shiftEndCutoff 1 zero_lt_one) j) i (R⁻¹ • r)‖ ≤ max 0 M := by
    by_cases hr : R⁻¹ • r ∈ closedBall (0 : Space3) 2
    · exact (hD i j _ hr).trans ((hM ⟨(i,j),rfl⟩).trans (le_max_right _ _))
    · have hr' : 2*1 < ‖R⁻¹ • r‖ := by simpa [mem_closedBall_zero_iff] using hr
      rw [shiftEndCutoff_second_zero zero_lt_one i j (Or.inr hr'), norm_zero]
      exact le_max_left _ _
  rw [cutoff_second_dilate hR, norm_mul, inv_pow,
    Real.norm_of_nonneg (by positivity : 0 ≤ (R^2)⁻¹),
    div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right hb (by positivity)


/-- Exterior weights needed by the signed lapse estimate. These depend on
the base metric and marked test tangent, independently of the lapse. -/
structure LapseExteriorWeights (B : Metric3) (D : Vector3) (R C : ℝ) : Prop where
  principal (r : Space3) (hr : R < ‖r‖) (i j : Axis) : ‖r‖ * ‖B r i j‖ ≤ C
  derivative (r : Space3) (hr : R < ‖r‖) (i j k : Axis) :
    ‖r‖^2 * ‖partialD (fun x => B x i j) k r‖ ≤ C
  lower (r : Space3) (hr : R < ‖r‖) (i : Axis) : ‖r‖^2 * ‖D i r‖ ≤ C

private theorem norm_axis_sum_le {f : Axis → ℝ} {M : ℝ} (h : ∀ i, ‖f i‖ ≤ M) :
    ‖∑ i, f i‖ ≤ 3*M := by
  calc
    _ ≤ ∑ i, ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Axis, M := Finset.sum_le_sum fun i _ => h i
    _ = 3*M := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, show Fintype.card Axis = 3 by rfl]
      norm_num

private theorem derivativeFlux_partial {B : Metric3} {χ : Function3}
    (hB : MatSmooth 1 B) (hχ : ContDiff ℝ 2 χ) (i : Axis) (r : Space3) :
    partialD (lapseDerivativeFlux B χ i) i r =
      ∑ j, ((B r i j + B r j i) * partialD (partialD χ j) i r +
        partialD χ j r * (partialD (fun x => B x i j) i r + partialD (fun x => B x j i) i r)) := by
  have hd (i j : Axis) := (hB i j).differentiable one_ne_zero r
  have hc (j : Axis) := (partialD_smooth (m := 1) hχ j).differentiable one_ne_zero r
  have hs (j : Axis) : DifferentiableAt ℝ (fun r => (B r i j + B r j i) * partialD χ j r) r :=
    ((hd i j).add (hd j i)).mul (hc j)
  unfold lapseDerivativeFlux
  rw [partialD_sum _ (fun j _ => hs j)]
  apply Finset.sum_congr rfl
  intro j _
  have he : partialD (fun x => B x i j + B x j i) i r =
      partialD (fun x => B x i j) i r + partialD (fun x => B x j i) i r :=
    congrArg (fun L : Space3 →L[ℝ] ℝ => L (axis i)) (fderiv_fun_add (hd i j) (hd j i))
  have hsum : DifferentiableAt ℝ (fun x => B x i j + B x j i) r := (hd i j).add (hd j i)
  rw [partialD_mul hsum (hc j), he]

private theorem lapseAfterIBP_annulus_bound {B : Metric3} {D : Vector3}
    {χ : Function3} (hB : MatSmooth 1 B) (hχ : ContDiff ℝ 2 χ)
    (r : Space3) {b b' d s₁ s₂ : ℝ} (hb : 0 ≤ b) (_hb' : 0 ≤ b') (hd : 0 ≤ d)
    (hs₁ : 0 ≤ s₁) (_hs₂ : 0 ≤ s₂) (hBr : ∀ i j, ‖B r i j‖ ≤ b)
    (hB'r : ∀ i j k, ‖partialD (fun x => B x i j) k r‖ ≤ b')
    (hDr : ∀ i, ‖D i r‖ ≤ d)
    (h₁ : ∀ i, ‖partialD χ i r‖ ≤ s₁)
    (h₂ : ∀ i j, ‖partialD (partialD χ j) i r‖ ≤ s₂) :
    ‖lapseCutoffAfterIBP B D χ r‖ ≤ 27*b*s₂ + 18*b'*s₁ + 3*d*s₁ := by
  have htrace : ‖∑ i, ∑ j, B r i j * partialD (partialD χ j) i r‖ ≤ 3*(3*(b*s₂)) :=
    norm_axis_sum_le fun i => norm_axis_sum_le fun j => by
      rw [norm_mul]
      exact mul_le_mul (hBr i j) (h₂ i j) (norm_nonneg _) hb
  have hlow : ‖∑ i, D i r * partialD χ i r‖ ≤ 3*(d*s₁) := norm_axis_sum_le fun i => by
    rw [norm_mul]
    exact mul_le_mul (hDr i) (h₁ i) (norm_nonneg _) hd
  have hdiv : ‖divergence (lapseDerivativeFlux B χ) r‖ ≤
      3*(3*((b+b)*s₂+s₁*(b'+b'))) := by
    unfold divergence
    apply norm_axis_sum_le
    intro i
    rw [derivativeFlux_partial hB hχ]
    apply norm_axis_sum_le
    intro j
    apply (norm_add_le _ _).trans
    simp only [norm_mul]
    apply add_le_add
    · exact mul_le_mul ((norm_add_le _ _).trans (add_le_add (hBr i j) (hBr j i))) (h₂ i j)
        (norm_nonneg _) (add_nonneg hb hb)
    · exact mul_le_mul (h₁ j) ((norm_add_le _ _).trans (add_le_add (hB'r i j i) (hB'r j i i)))
        (norm_nonneg _) hs₁
  unfold lapseCutoffAfterIBP lapseCutoffValue
  calc
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ _ := add_le_add (add_le_add htrace hlow) hdiv
    _ = _ := by ring

private theorem lapseAfterIBP_zero {B : Metric3} {D : Vector3} {χ : Function3}
    (hB : MatSmooth 1 B) (hχ : ContDiff ℝ 2 χ) {r : Space3}
    (h₁ : ∀ i, partialD χ i r = 0) (h₂ : ∀ i j, partialD (partialD χ j) i r = 0) :
    lapseCutoffAfterIBP B D χ r = 0 := by
  simp only [lapseCutoffAfterIBP, lapseCutoffValue, divergence, derivativeFlux_partial hB hχ,
    h₁, h₂, zero_mul, mul_zero, add_zero, Finset.sum_const_zero, sub_zero]

/-- The (L^1) norm of the correction after moving the lapse derivative
onto the compact coefficients is at most a fixed multiple of the maximum
lapse amplitude on the transition annulus. -/
theorem lapseAfterIBP_integral_bound {B : Metric3} {D : Vector3} {R₀ C : ℝ}
    (hB : MatSmooth 1 B) (h : LapseExteriorWeights B D R₀ C) (hC : 0 ≤ C) :
    ∃ K ≥ (0 : ℝ), ∀ (N : Function3) {R : ℝ} (hR : 0 < R), R₀ < R →
      ∀ {e : ℝ}, 0 ≤ e → (∀ r : Space3, R ≤ ‖r‖ → ‖r‖ ≤ 2*R → ‖N r‖ ≤ e) →
        (∫ r, ‖N r * lapseCutoffAfterIBP B D (shiftEndCutoff R hR) r‖) ≤ K*e := by
  obtain ⟨A₁, hA₁, h₁⟩ := shiftEndCutoff_partialD_bound
  obtain ⟨A₂, hA₂, h₂⟩ := shiftEndCutoff_second_bound
  let M := 27*C*A₂+18*C*A₁+3*C*A₁
  let K := (Real.pi*4/3)*8*M
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨K, by dsimp [K]; positivity, fun N R hR hR₀ e he hN => ?_⟩
  let χ := shiftEndCutoff R hR
  have hχ : ContDiff ℝ 2 (χ : Function3) := χ.contDiff
  let E := closedBall (0 : Space3) (2*R)
  let g : Function3 := E.indicator fun _ => M*e/R^3
  have hg : Integrable g := (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const ((isCompact_closedBall _ _).measure_lt_top.ne))
  have hpt (r : Space3) : ‖N r * lapseCutoffAfterIBP B D χ r‖ ≤ g r := by
    by_cases houter : ‖r‖ ≤ 2*R
    · rw [show g r = M*e/R^3 from Set.indicator_of_mem (mem_closedBall_zero_iff.mpr houter) _]
      by_cases hinner : R ≤ ‖r‖
      · have hr := hR₀.trans_le hinner
        have hR₂ := pow_le_pow_left₀ hR.le hinner 2
        have hBr (i j : Axis) : ‖B r i j‖ ≤ C/R := by
          rw [le_div_iff₀ hR, mul_comm]
          exact (mul_le_mul_of_nonneg_right hinner (norm_nonneg (B r i j))).trans (h.principal r hr i j)
        have hB'r (i j k : Axis) : ‖partialD (fun x => B x i j) k r‖ ≤ C/R^2 := by
          rw [le_div_iff₀ (by positivity : 0 < R^2), mul_comm]
          exact (mul_le_mul_of_nonneg_right hR₂ (norm_nonneg (partialD (fun x => B x i j) k r))).trans
            (h.derivative r hr i j k)
        have hDr (i : Axis) : ‖D i r‖ ≤ C/R^2 := by
          rw [le_div_iff₀ (by positivity : 0 < R^2), mul_comm]
          exact (mul_le_mul_of_nonneg_right hR₂ (norm_nonneg (D i r))).trans (h.lower r hr i)
        rw [norm_mul]
        calc
          _ ≤ e * (27*(C/R)*(A₂/R^2) + 18*(C/R^2)*(A₁/R) + 3*(C/R^2)*(A₁/R)) :=
            mul_le_mul (hN r hinner houter)
              (lapseAfterIBP_annulus_bound hB hχ r (by positivity) (by positivity)
                (by positivity) (by positivity) (by positivity) hBr hB'r hDr (fun i => h₁ R hR i r)
                (fun i j => h₂ R hR i j r)) (norm_nonneg _) he
          _ = M*e/R^3 := by dsimp [M]; field_simp
      · have hz : ‖r‖ < R ∨ 2*R < ‖r‖ := Or.inl (lt_of_not_ge hinner)
        rw [lapseAfterIBP_zero hB hχ (fun i => shiftEndCutoff_partialD_zero hR i hz)
          (fun i j => shiftEndCutoff_second_zero hR i j hz), mul_zero, norm_zero]
        positivity
    · have hz : ‖r‖ < R ∨ 2*R < ‖r‖ := Or.inr (lt_of_not_ge houter)
      rw [show g r = 0 from Set.indicator_of_notMem (fun hm =>
        houter (mem_closedBall_zero_iff.mp hm)) _,
        lapseAfterIBP_zero hB hχ (fun i => shiftEndCutoff_partialD_zero hR i hz)
          (fun i j => shiftEndCutoff_second_zero hR i j hz), mul_zero, norm_zero]
  calc
    _ ≤ ∫ r, g r := integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) hg (.of_forall hpt)
    _ = K*e := by
      change (∫ r, E.indicator (fun _ => M*e/R^3) r) = _
      rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul,
        measureReal_def, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*R),
        ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi*4/3)]
      dsimp [K]
      field_simp
      ring

/-- Signed lapse cutoff convergence from its exterior coefficients and
vanishing of the lapse on the spatial end. -/
theorem lapseCutoff_integral_tendsto_of_weights (c : Constants) (A T : SliceData) {N : Function3}
    (hN : ContDiff ℝ 1 N) (hN₀ : Tendsto N (cocompact Space3) (𝓝 0))
    (hB : MatSmooth 1 (lapseHessianWeight c A T))
    (hD : ∀ i, Continuous (lapseGradientWeight c A T i))
    (hend : ∃ R C, 0 ≤ C ∧ LapseExteriorWeights (lapseHessianWeight c A T)
      (lapseGradientWeight c A T) R C) :
    Tendsto (fun n => ∫ r, lapseCutoffDensity c A T
      (shiftEndCutoff (shiftEndRadius n) (shiftEndRadius_pos n)) N r) atTop (𝓝 0) := by
  obtain ⟨R₀,C,hC,h⟩ := hend
  obtain ⟨K,hK,hbound⟩ := lapseAfterIBP_integral_bound hB h hC
  have hR : Tendsto shiftEndRadius atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  apply Metric.tendsto_nhds.2
  intro a ha
  let e := a/(K+1)
  have hKp : 0 < K+1 := by positivity
  have he : 0 < e := div_pos ha hKp
  have htail : ∀ᶠ r : Space3 in cocompact Space3, ‖N r‖ ≤ e :=
    ((Metric.tendsto_nhds.mp hN₀) e he).mono fun _ h => by simpa only [dist_zero_right] using h.le
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, eventually_comap] at htail
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp htail
  filter_upwards [hR.eventually_gt_atTop R₀, hR.eventually_ge_atTop s₀] with n hn hsn
  let χ := shiftEndCutoff (shiftEndRadius n) (shiftEndRadius_pos n)
  rw [dist_zero_right, lapseCutoff_integral_eq c A T χ.contDiff χ.hasCompactSupport hN hB hD]
  apply ((norm_integral_le_integral_norm _).trans (hbound N (shiftEndRadius_pos n) hn he.le
    (fun r hr _ => hs₀ ‖r‖ (hsn.trans hr) r rfl))).trans_lt
  dsimp [e]
  rw [← mul_div_assoc, div_lt_iff₀ hKp]
  nlinarith

private theorem end_profile_first {I : Set ℝ} {R : ℝ} {k : ℕ} {f : ℝ → Function3}
    (h : QG.Canonical.EndFamily.Profile I R k f) (h₀ : 0 ∈ I) :
    ∃ C : ℝ, ∀ r, R < ‖r‖ → ∀ i, ScalarModel.bracket r^(1+k) * ‖partialD (f 0) i r‖ ≤ C ∧
      ScalarModel.bracket r^(1+k) * ‖partialD (fun x => deriv (fun a => f a x) 0) i r‖ ≤ C := by
  obtain ⟨C,hC⟩ := h.decay 1
  refine ⟨C, fun r hr i => ?_⟩
  have hb := hC 0 h₀ r hr
  simp only [norm_iteratedFDeriv_one] at hb
  have haxis : ‖axis i‖ = 1 := by simp [axis]
  have hD (u : Function3) : ‖partialD u i r‖ ≤ ‖fderiv ℝ u r‖ := by
    simpa only [partialD, haxis, mul_one] using (fderiv ℝ u r).le_opNorm (axis i)
  have hw : 0 ≤ ScalarModel.bracket r^(1+k) := pow_nonneg (Real.sqrt_nonneg _) _
  exact ⟨(mul_le_mul_of_nonneg_left (hD _) hw).trans hb.1,
    (mul_le_mul_of_nonneg_left (hD _) hw).trans hb.2⟩

variable {c : Constants} {Z : Development} {u : OpenPartialHomeomorph ScalarModel.Four ScalarModel.Four}
  {old new : Set ScalarModel.Four} {p : ScalarModel.Four}

/-- First spatial derivatives of the metric and scalar, and of their
actual marked tangent components, have exterior weight two. -/
theorem movedSlice_lapse_derivative_exterior (F : ConstrainedFamily c Z u old new p) :
    ∃ R > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ r, R < ‖r‖ → ∀ k,
      (∀ i j, ScalarModel.bracket r^2 * ‖partialD (fun x => (F.movedSlice 0).1 x i j) k r‖ ≤ C ∧
        ScalarModel.bracket r^2 * ‖partialD (fun x => F.movedTangent.1 x i j) k r‖ ≤ C) ∧
      ScalarModel.bracket r^2 * ‖partialD (F.movedSlice 0).2.2.1 k r‖ ≤ C ∧
        ScalarModel.bracket r^2 * ‖partialD F.movedTangent.2.2.1 k r‖ ≤ C := by
  obtain ⟨I, _, _, h₀, R, hR, _, h⟩ := F.ends
  choose g hg using fun i j : Axis => end_profile_first (h.metric i.succ j.succ) h₀
  obtain ⟨S, hS⟩ := end_profile_first h.scalar h₀
  obtain ⟨Cg, hCg⟩ := (Set.finite_range fun a : Axis × Axis => g a.1 a.2).bddAbove
  let C := max 0 (max Cg S)
  have hgC : Cg ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hSC : S ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨R,hR,C,le_max_left _ _,fun r hr k => ⟨fun i j => ?_,?_,?_⟩⟩
  · have h_ij : g i j ≤ C := (hCg ⟨(i,j),rfl⟩).trans hgC
    have h_jet := hg i j r hr k
    simp only [partialD, fderiv_sub_const, deriv_sub_const] at h_jet
    exact ⟨h_jet.1.trans h_ij, h_jet.2.trans h_ij⟩
  · exact (hS r hr k).1.trans hSC
  · exact (hS r hr k).2.trans hSC

private theorem bracket_weight (k : ℕ) (r : Space3) :
    weight (4*k) r * ScalarModel.bracket r^k = 1 := by
  have h₀ : 0 ≤ 1 + ‖r‖^2 := by positivity
  have hbr : 0 < ScalarModel.bracket r := zero_lt_one.trans_le (Geometry.one_le_bracket r)
  have he : -(((4*k : ℕ) : ℝ) / 4) / 2 = (1/2 : ℝ) * -(k : ℝ) := by push_cast; ring
  rw [weight, he, Real.rpow_mul h₀, ← Real.sqrt_eq_rpow]
  change ScalarModel.bracket r ^ (-(k : ℝ)) * ScalarModel.bracket r ^ k = 1
  rw [Real.rpow_neg hbr.le, Real.rpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hbr.ne')]

private theorem falls_of_bracket_bound {f : Function3} {k : ℕ} {R C : ℝ}
    (hf : Continuous f) (hb : ∀ r, R < ‖r‖ → ScalarModel.bracket r^k * ‖f r‖ ≤ C) : Falls (4*k) f := by
  let g : Function3 := fun r => ScalarModel.bracket r^k * f r
  have hw : Continuous ScalarModel.bracket := by unfold ScalarModel.bracket; fun_prop
  have hg : Continuous g := (hw.pow k).mul hf
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space3) R).bddAbove_image hg.norm.continuousOn
  have hG (r : Space3) : ‖g r‖ ≤ max M C := by
    by_cases hr : R < ‖r‖
    · have hw : 0 ≤ ScalarModel.bracket r^k := pow_nonneg (Real.sqrt_nonneg _) _
      rw [show g r = ScalarModel.bracket r^k * f r from rfl, norm_mul, Real.norm_of_nonneg hw]
      exact (hb r hr).trans (le_max_right _ _)
    · exact (hM ⟨r, mem_closedBall_zero_iff.mpr (le_of_not_gt hr),rfl⟩).trans (le_max_left _ _)
  let G : BoundedField := BoundedContinuousFunction.ofNormedAddCommGroup g hg _ hG
  refine ⟨fun _ => G, analyticAt_const, .of_forall fun _ r => ?_⟩
  change f r = weight (4*k) r * (ScalarModel.bracket r^k * f r)
  rw [← mul_assoc, bracket_weight, one_mul]

private theorem falls_bracket_bound {f : Function3} {k : ℕ} (h : Falls (4*k) f) :
    ∃ C ≥ (0 : ℝ), ∀ r, ScalarModel.bracket r^k * ‖f r‖ ≤ C := by
  obtain ⟨G, hG⟩ := h.rep
  refine ⟨‖G‖, norm_nonneg _, fun r => ?_⟩
  have h₁ : 0 ≤ weight (4*k) r := by unfold weight; positivity
  rw [hG, norm_mul, Real.norm_of_nonneg h₁, ← mul_assoc, mul_comm (ScalarModel.bracket r ^ k),
    bracket_weight, one_mul]
  exact G.norm_coe_le_norm r

private theorem falls_of_cocompact_limit {f : Function3} {b : ℝ}
    (hf : Continuous f) (h : Tendsto f (cocompact Space3) (𝓝 b)) : Falls 0 f := by
  have ht : ∀ᶠ r : Space3 in cocompact Space3, ‖f r‖ ≤ ‖b‖ + 1 :=
    ((Metric.tendsto_nhds.mp h) 1 zero_lt_one).mono fun r hr => by
      have he := (norm_sub_norm_le (f r) b).trans (show ‖f r - b‖ ≤ 1 by exact hr.le)
      linarith
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, eventually_comap] at ht
  obtain ⟨R, hR⟩ := eventually_atTop.mp ht
  exact falls_of_bracket_bound (k := 0) hf fun r hr => by simpa using hR ‖r‖ hr.le r rfl

private theorem inverse_smooth_of_regular {h : Metric3} (H : RegularMetric h) :
    MatSmooth 1 (fun x => (h x)⁻¹) := by
  intro i j
  have he : (fun x => (h x)⁻¹ i j) = fun x => densInv h x i j / Real.sqrt (h x).det := by
    funext x
    simp only [densInv, Matrix.smul_apply, smul_eq_mul]
    field_simp [(Real.sqrt_pos.mpr (H.pos x)).ne']
  rw [he]
  exact (densInv_smooth H.smooth H.pos i j).div H.volume fun x => (Real.sqrt_pos.mpr (H.pos x)).ne'

private theorem inverse_partial_of_regular {h : Metric3} (H : RegularMetric h) (k : Axis)
    (r : Space3) : matD (fun x => (h x)⁻¹) k r = -((h r)⁻¹ * matD h k r * (h r)⁻¹) := by
  have hu (x : Space3) : IsUnit (h x).det := isUnit_iff_ne_zero.mpr (H.pos x).ne'
  have he : matD h k r * (h r)⁻¹ + h r * matD (fun x => (h x)⁻¹) k r = 0 := by
    rw [← matD_mul (H.smooth.of_le (by decide)) (inverse_smooth_of_regular H),
      show (fun x => h x * (h x)⁻¹) = (fun _ => 1) from funext fun x => Matrix.mul_nonsing_inv _ (hu x),
      matD_const]
  calc
    _ = (h r)⁻¹ * (h r * matD (fun x => (h x)⁻¹) k r) := by
      rw [← mul_assoc, Matrix.nonsing_inv_mul _ (hu r), one_mul]
    _ = _ := by rw [eq_neg_of_add_eq_zero_right he, mul_neg, mul_assoc]

variable {F : ConstrainedFamily c Z u old new p}

private theorem movedSlice_metric_limit (hF : SliceVariation F) :
    Tendsto (F.movedSlice 0).1 (cocompact Space3) (𝓝 (1 : Mat3)) := by
  let A := F.movedSlice 0
  have hA (i j : Axis) : Continuous (fun r => A.1 r i j) := by
    simpa only [sliceFields_metric] using ((movedSlice_baseRegularState hF).metric.smooth i j).continuous
  obtain ⟨R, _, C, _, hEnd⟩ := movedSlice_exterior F
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have hflat : flat4 i.succ j.succ = (1 : Mat3) i j := rfl
  have hh : Falls 4 (fun r => A.1 r i j - (1 : Mat3) i j) :=
    falls_of_bracket_bound (k := 1) ((hA i j).sub continuous_const) fun r hr => by
      simpa only [pow_one, hflat] using (hEnd.metric r hr i j).1
  have hlim := (hh.limit (by decide)).add (tendsto_const_nhds (x := (1 : Mat3) i j))
  simpa only [sub_add_cancel, zero_add, Metric.cobounded_eq_cocompact] using hlim

private structure WeightedFirstJet (d : ℕ) (f : Function3) : Prop where
  smooth : ContDiff ℝ 1 f
  value : Falls d f
  derivative (k : Axis) : Falls (d+4) (partialD f k)

private theorem WeightedFirstJet.mul {d e : ℕ} {f g : Function3}
    (hf : WeightedFirstJet d f) (hg : WeightedFirstJet e g) :
    WeightedFirstJet (d+e) (fun r => f r * g r) := by
  refine ⟨hf.smooth.mul hg.smooth, hf.value.mul hg.value, fun k => ?_⟩
  rw [show partialD (fun r => f r * g r) k =
    (fun r => f r * partialD g k r + g r * partialD f k r) from funext fun r =>
      partialD_mul (hf.smooth.differentiable one_ne_zero r) (hg.smooth.differentiable one_ne_zero r) k]
  have hl := hf.value.mul (hg.derivative k)
  have hr := hg.value.mul (hf.derivative k)
  rw [show d+(e+4) = d+e+4 by omega] at hl
  rw [show e+(d+4) = d+e+4 by omega] at hr
  exact hl.add hr

private theorem WeightedFirstJet.sub {d : ℕ} {f g : Function3}
    (hf : WeightedFirstJet d f) (hg : WeightedFirstJet d g) :
    WeightedFirstJet d (fun r => f r - g r) := by
  refine ⟨hf.smooth.sub hg.smooth, hf.value.sub hg.value, fun k => ?_⟩
  rw [show partialD (fun r => f r - g r) k = fun r => partialD f k r - partialD g k r from
    funext fun r => congrArg (fun L : Space3 →L[ℝ] ℝ => L (axis k))
      (fderiv_fun_sub (hf.smooth.differentiable one_ne_zero r) (hg.smooth.differentiable one_ne_zero r))]
  exact (hf.derivative k).sub (hg.derivative k)

private theorem WeightedFirstJet.sum {d : ℕ} {f : Axis → Function3}
    (hf : ∀ i, WeightedFirstJet d (f i)) : WeightedFirstJet d (fun r => ∑ i, f i r) := by
  refine ⟨ContDiff.sum fun i _ => (hf i).smooth,
    Falls.sum Finset.univ fun i _ => (hf i).value, fun k => ?_⟩
  rw [show partialD (fun r => ∑ i, f i r) k = fun r => ∑ i, partialD (f i) k r from
    funext fun r => partialD_sum Finset.univ (fun i _ => (hf i).smooth.differentiable one_ne_zero r) k]
  exact Falls.sum Finset.univ fun i _ => (hf i).derivative k

private theorem WeightedFirstJet.const (a : ℝ) : WeightedFirstJet 0 (fun _ => a) := by
  refine ⟨contDiff_const, Falls.const a, fun k => ?_⟩
  have he : partialD (fun (_ : Space3) => a) k = 0 := by ext r; simp [partialD]
  rw [he]
  exact Falls.zero _

private theorem movedSlice_lapse_metric_weights (hF : SliceVariation F) :
    let A := F.movedSlice 0
    (∀ i j k, Falls 8 (partialD (fun r => A.1 r i j) k)) ∧
      (∀ i j, WeightedFirstJet 0 (fun r => (A.1 r)⁻¹ i j)) ∧
      WeightedFirstJet 0 (fun r => Real.sqrt (A.1 r).det) ∧
      (∀ a i j, Falls 8 (fun r => gamma3 A.1 r a i j)) := by
  let A := F.movedSlice 0
  have H : RegularMetric A.1 := by
    simpa only [sliceFields_metric] using (movedSlice_baseRegularState hF).metric
  obtain ⟨R, _, C, _, hEnd⟩ := movedSlice_lapse_derivative_exterior F
  have hDer (i j k : Axis) : Falls 8 (partialD (fun r => A.1 r i j) k) :=
    falls_of_bracket_bound (k := 2) (partialD_continuous (H.smooth.of_le (by decide) i j) k)
      fun r hr => ((hEnd r hr k).1 i j).1
  have hA : Tendsto A.1 (cocompact Space3) (𝓝 (1 : Mat3)) := movedSlice_metric_limit hF
  have hInvAt : ContinuousAt Inv.inv (1 : Mat3) := by
    apply continuousAt_matrix_inv
    rw [Matrix.det_one, show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)
  have hOne : (1 : Mat3)⁻¹ = 1 := by
    simpa only [mul_one] using Matrix.nonsing_inv_mul (1 : Mat3) (by simp)
  have hInv : Tendsto (fun r => (A.1 r)⁻¹) (cocompact Space3) (𝓝 (1 : Mat3)) := by
    rw [← hOne]
    exact hInvAt.tendsto.comp hA
  have hB (i j : Axis) : Falls 0 (fun r => (A.1 r)⁻¹ i j) :=
    falls_of_cocompact_limit (inverse_smooth_of_regular H i j).continuous
      ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hInv) i)) j)
  have hV : Falls 0 (fun r => Real.sqrt (A.1 r).det) := by
    apply falls_of_cocompact_limit H.volume.continuous
    exact (Real.continuous_sqrt.continuousAt.tendsto.comp
      (continuous_id.matrix_det.continuousAt.tendsto.comp hA))
  have hΓ (a i j : Axis) : Falls 8 (fun r => gamma3 A.1 r a i j) :=
    (Falls.sum Finset.univ (fun b _ =>
      (hB a b).mul (((hDer b j i).add (hDer b i j)).sub (hDer i j b)))).div_const 2
  refine ⟨hDer, fun i j => ⟨inverse_smooth_of_regular H i j, hB i j, fun k => ?_⟩,
    ⟨H.volume, hV, fun k => ?_⟩, hΓ⟩
  · rw [show partialD (fun r => (A.1 r)⁻¹ i j) k =
      fun r => -∑ b, ∑ a, (A.1 r)⁻¹ i a * partialD (fun x => A.1 x a b) k r * (A.1 r)⁻¹ b j from
        funext fun r => by
          change matD (fun x => (A.1 x)⁻¹) k r i j = _
          rw [inverse_partial_of_regular H k r]
          simp only [Matrix.neg_apply, Matrix.mul_apply, Finset.sum_mul, matD_apply]]
    have he := (Falls.sum Finset.univ (fun b _ => Falls.sum Finset.univ fun a _ =>
      ((hB i a).mul (hDer a b k)).mul (hB b j))).scale (-1)
    simpa only [neg_one_mul] using he.weaken (by decide : 0+4 ≤ 0+8+0)
  · rw [show partialD (fun r => Real.sqrt (A.1 r).det) k =
      fun r => Real.sqrt (A.1 r).det * ∑ l, gamma3 A.1 r l k l from
        funext fun r => partialD_volume (H.smooth.of_le (by decide)) H.symm H.pos k r]
    exact ((hV.mul (Falls.sum Finset.univ fun l _ => hΓ l k l))).weaken (by decide)

/-- The coefficient of the lapse in the scalar-momentum divergence is C¹. -/
theorem lapseScalarFlux_smooth {A : SliceData} (H : RegularMetric A.1)
    (hφ : ContDiff ℝ 2 A.2.2.1) (i : Axis) : ContDiff ℝ 1 (lapseScalarFlux A i) :=
  ContDiff.sum fun j _ => (densInv_smooth H.smooth H.pos i j).mul (partialD_smooth hφ j)

private theorem uniform_falls_bracket_bound {ι : Type*} [Finite ι] {f : ι → Function3} {k : ℕ}
    (h : ∀ i, Falls (4*k) (f i)) : ∃ C ≥ (0 : ℝ), ∀ i r, ScalarModel.bracket r^k * ‖f i r‖ ≤ C := by
  choose C hC using fun i => falls_bracket_bound (h i)
  obtain ⟨M, hM⟩ := (Set.finite_range C).bddAbove
  exact ⟨max 0 M, le_max_left _ _, fun i r =>
    ((hC i).2 r).trans ((hM ⟨i,rfl⟩).trans (le_max_right _ _))⟩

/-- The actual marked base and an exterior-weighted direction supply the
coefficients of the integrated lapse correction. -/
theorem movedSlice_lapse_weights_of_exterior (hF : SliceVariation F)
    {T : SliceData} (hTg : MatSmooth 1 T.1) (hTφ : ContDiff ℝ 1 T.2.2.1)
    {R C RD CD : ℝ} (hEnd : MovedSliceExterior (F.movedSlice 0) T R C)
    (hTDer : ∀ r, RD < ‖r‖ → ∀ k i j,
      ScalarModel.bracket r ^ 2 * ‖entryD T.1 k i j r‖ ≤ CD) :
    let A := F.movedSlice 0
    MatSmooth 1 (lapseHessianWeight c A T) ∧
      (∀ i, Continuous (lapseGradientWeight c A T i)) ∧
      ∃ R C, 0 ≤ C ∧ LapseExteriorWeights (lapseHessianWeight c A T) (lapseGradientWeight c A T) R C := by
  let A := F.movedSlice 0
  have H : RegularMetric A.1 := by
    simpa only [sliceFields_metric] using (movedSlice_baseRegularState hF).metric
  have hφ : ContDiff ℝ 2 A.2.2.1 := (movedSlice_baseRegularState hF).scalar
  obtain ⟨_, hInv, hVol, hΓ⟩ := movedSlice_lapse_metric_weights hF
  change (∀ i j, WeightedFirstJet 0 (fun r => (A.1 r)⁻¹ i j)) at hInv
  change WeightedFirstJet 0 (fun r => Real.sqrt (A.1 r).det) at hVol
  change (∀ a i j, Falls 8 (fun r => gamma3 A.1 r a i j)) at hΓ
  obtain ⟨R', _, C', _, hDer⟩ := movedSlice_lapse_derivative_exterior F
  have hT (i j : Axis) : WeightedFirstJet 4 (fun r => T.1 r i j) := by
    refine ⟨hTg i j, falls_of_bracket_bound (k := 1) (hTg i j).continuous (R := R) (C := C) ?_, fun k => ?_⟩
    · intro r hr
      simpa only [pow_one] using (hEnd.metric r hr i j).2
    · exact falls_of_bracket_bound (k := 2) (partialD_continuous (hTg i j) k) (R := RD) (C := CD)
        fun r hr => hTDer r hr k i j
  have hTφFalls : Falls 4 T.2.2.1 :=
    falls_of_bracket_bound (k := 1) hTφ.continuous fun r hr => by
      simpa only [pow_one] using (hEnd.scalar r hr).2
  have hφDer (k : Axis) : Falls 8 (partialD A.2.2.1 k) :=
    falls_of_bracket_bound (k := 2) (partialD_continuous (hφ.of_le (by decide)) k)
      (R := R') (C := C') fun r hr => (hDer r hr k).2.1
  have hVγ : WeightedFirstJet 0 (fun r => Real.sqrt (A.1 r).det / c.gamma) := by
    simpa only [div_eq_mul_inv] using hVol.mul (WeightedFirstJet.const c.gamma⁻¹)
  have hB (k l : Axis) : WeightedFirstJet 4 (fun r => lapseHessianWeight c A T r k l) := by
    have hl : WeightedFirstJet 4 (fun r => dot3 (A.1 r)⁻¹ (T.1 r)) :=
      WeightedFirstJet.sum fun i => WeightedFirstJet.sum fun j => (hInv i j).mul (hT i j)
    have hr : WeightedFirstJet 4 (fun r => ∑ i, ∑ j, (A.1 r)⁻¹ i k * (A.1 r)⁻¹ j l * T.1 r i j) :=
      WeightedFirstJet.sum fun i => WeightedFirstJet.sum fun j => ((hInv i k).mul (hInv j l)).mul (hT i j)
    simpa only [lapseHessianWeight, Matrix.of_apply] using hVγ.mul (((hInv k l).mul hl).sub hr)
  have hD_cont (a : Axis) : Continuous (lapseGradientWeight c A T a) := by
    have hConn (i j : Axis) : Continuous (fun r => gamma3 A.1 r a i j) := by
      simpa only [christ, Matrix.of_apply] using (christ_smooth H.smooth H.pos i a j).continuous
    have hConnTerm : Continuous (fun r => ∑ i, ∑ j,
        lapseHessianWeight c A T r i j * gamma3 A.1 r a i j) :=
      continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun j _ =>
        (hB i j).smooth.continuous.mul (hConn i j)
    have hScalarTerm : Continuous (fun r => lapseScalarFlux A a r * T.2.2.1 r) :=
      (lapseScalarFlux_smooth H hφ a).continuous.mul hTφ.continuous
    unfold lapseGradientWeight
    exact hConnTerm.neg.sub hScalarTerm
  have hFlux (i : Axis) : Falls 8 (lapseScalarFlux A i) := by
    have hDense (j : Axis) : Falls 0 (fun r => densInv A.1 r i j) := by
      unfold densInv
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact Falls.mul (d := 0) (e := 0) hVol.value (hInv i j).value
    have hTerm (j : Axis) : Falls 8 (fun r => densInv A.1 r i j * partialD A.2.2.1 j r) :=
      Falls.mul (d := 0) (e := 8) (hDense j) (hφDer j)
    unfold lapseScalarFlux
    exact Falls.sum Finset.univ fun j _ => hTerm j
  have hD (a : Axis) : Falls 8 (lapseGradientWeight c A T a) := by
    have hConnTerm : Falls 12 (fun r => ∑ i, ∑ j,
        lapseHessianWeight c A T r i j * gamma3 A.1 r a i j) :=
      Falls.sum Finset.univ fun i _ => Falls.sum Finset.univ fun j _ =>
        Falls.mul (d := 4) (e := 8) (hB i j).value (hΓ a i j)
    have hNeg : Falls 12 (fun r => -(∑ i, ∑ j,
        lapseHessianWeight c A T r i j * gamma3 A.1 r a i j)) := by
      simpa only [neg_one_mul] using hConnTerm.scale (-1)
    have hScalarTerm : Falls 12 (fun r => lapseScalarFlux A a r * T.2.2.1 r) :=
      Falls.mul (d := 8) (e := 4) (hFlux a) hTφFalls
    unfold lapseGradientWeight
    exact Falls.weaken (d := 12) (k := 8) (Falls.sub (d := 12) hNeg hScalarTerm) (by decide)
  obtain ⟨M, hM, hb⟩ := uniform_falls_bracket_bound (ι := Axis × Axis) (k := 1)
    (fun ij => (hB ij.1 ij.2).value)
  obtain ⟨M', _, hb'⟩ := uniform_falls_bracket_bound (ι := Axis × Axis × Axis) (k := 2)
    (fun ijk => (hB ijk.1 ijk.2.1).derivative ijk.2.2)
  obtain ⟨S, _, hd⟩ := uniform_falls_bracket_bound (k := 2) hD
  have hn (r : Space3) : ‖r‖ ≤ ScalarModel.bracket r := Real.le_sqrt_of_sq_le (by linarith)
  refine ⟨fun i j => (hB i j).smooth, hD_cont, 0, max (max M M') S,
    hM.trans ((le_max_left _ _).trans (le_max_left _ _)), ⟨?_, ?_, ?_⟩⟩
  · intro r _ i j
    exact ((mul_le_mul_of_nonneg_right (hn r) (norm_nonneg _)).trans
      (by simpa only [pow_one] using hb (i,j) r)).trans ((le_max_left _ _).trans (le_max_left _ _))
  · intro r _ i j k
    exact ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hn r) 2) (norm_nonneg _)).trans
      (hb' (i,j,k) r)).trans ((le_max_right _ _).trans (le_max_left _ _))
  · intro r _ i
    exact ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hn r) 2) (norm_nonneg _)).trans
      (hd i r)).trans (le_max_right _ _)

/-- The actual marked slice and its tangent supply all coefficients of the
integrated lapse cutoff estimate. The exterior bounds use Euclidean radius. -/
theorem movedSlice_lapse_weights (hF : SliceVariation F) :
    let A := F.movedSlice 0
    let T := F.movedTangent
    MatSmooth 1 (lapseHessianWeight c A T) ∧
      (∀ i, Continuous (lapseGradientWeight c A T i)) ∧
      ∃ R C, 0 ≤ C ∧ LapseExteriorWeights (lapseHessianWeight c A T) (lapseGradientWeight c A T) R C := by
  obtain ⟨hTg, _, hTφ, _⟩ := movedTangent_spatialJets hF 1
  obtain ⟨R, _, C, _, hEnd⟩ := movedSlice_exterior F
  obtain ⟨RD, _, CD, _, hDer⟩ := movedSlice_lapse_derivative_exterior F
  exact movedSlice_lapse_weights_of_exterior hF hTg hTφ hEnd fun r hr k i j =>
    ((hDer r hr k).1 i j).2

/-- The signed cutoff correction on the actual moved slice vanishes for any
spatially C¹ lapse tending to zero at infinity. -/
theorem movedSlice_lapseCutoff_integral_tendsto (hF : SliceVariation F) {N : Function3}
    (hN : ContDiff ℝ 1 N) (hN₀ : Tendsto N (cocompact Space3) (𝓝 0)) :
    Tendsto (fun n => ∫ r, lapseCutoffDensity c (F.movedSlice 0) F.movedTangent
      (shiftEndCutoff (shiftEndRadius n) (shiftEndRadius_pos n)) N r) atTop (𝓝 0) := by
  obtain ⟨hB, hD, hEnd⟩ := movedSlice_lapse_weights hF
  exact lapseCutoff_integral_tendsto_of_weights c (F.movedSlice 0) F.movedTangent hN hN₀ hB hD hEnd

end QG.Scalar.Integration
