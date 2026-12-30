import QG.Scalar.Fields.Peierls.WaitLoweredSource

/-! Trace and index conversion of the exact affine Einstein–scalar variation. -/

noncomputable section

open Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

set_option maxHeartbeats 1300000

open ScalarModel QG.Scalar.Geometry.ADM
open QG.Scalar.Geometry.Gauge (ricci_eq_scalarDyad_of_fieldEq)

open private traceAdjust_smul traceAdjust_traceAdjust from QG.Scalar.Geometry.Spacetime.HarmonicEinstein
open private tensorDeriv_mul from QG.Scalar.Fields.Peierls.MetricWaveVariation

private theorem traceAdjust_sub (G D E : Tensor) :
    traceAdjust G (D - E) = traceAdjust G D - traceAdjust G E := by
  have hc : contract G⁻¹ (D - E) = contract G⁻¹ D - contract G⁻¹ E := by
    simp only [contract, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [traceAdjust, hc, sub_div, sub_smul, traceAdjust, traceAdjust]
  abel

private theorem fieldEq_traceAdjust (c : Constants) (g : Metric4) (φ : Function4) (p : Four)
    (hγ : c.gamma ≠ 0) :
    (ScalarModel.fieldEq c g φ p).1 =
      raise (g p) ((-c.gamma⁻¹) • traceAdjust (g p) (ricciScalarDefect c.gamma g φ p)) := by
  unfold ScalarModel.fieldEq
  change raise (g p) ((-c.gamma⁻¹) • traceAdjust (g p) (ricci g p) +
    (2 : ℝ)⁻¹ • traceAdjust (g p) (scalarDyad φ p)) = _
  have hD : ricciScalarDefect c.gamma g φ p = ricci g p - (c.gamma / 2) • scalarDyad φ p := by
    ext i j
    simp only [ricciScalarDefect, scalarDyad, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
  rw [hD, traceAdjust_sub, traceAdjust_smul, smul_sub, smul_smul,
    show -c.gamma⁻¹ * (c.gamma / 2) = -(2 : ℝ)⁻¹ by field_simp]
  simp only [neg_smul, sub_neg_eq_add]

private theorem hasDerivAt_traceAdjust_at_zero {A B : ℝ → Tensor} {U T : Tensor}
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) (U i j) 0)
    (hI : ∀ i j, DifferentiableAt ℝ (fun t => (A t)⁻¹ i j) 0)
    (hB : ∀ i j, HasDerivAt (fun t => B t i j) (T i j) 0) (hB₀ : B 0 = 0) (i j : Index) :
    HasDerivAt (fun t => traceAdjust (A t) (B t) i j) (traceAdjust (A 0) T i j) 0 := by
  have hc : HasDerivAt (fun t => contract (A t)⁻¹ (B t)) (contract (A 0)⁻¹ T) 0 := by
    simp only [contract]
    apply HasDerivAt.fun_sum
    intro a _
    apply HasDerivAt.fun_sum
    intro b _
    have he := (hI a b).hasDerivAt.mul (hB a b)
    rw [hB₀, Matrix.zero_apply, mul_zero, zero_add] at he
    exact he
  have hd := ((hc.div_const 2).mul (hA i j))
  have hz : contract (A 0)⁻¹ (B 0) = 0 := by
    simp [hB₀, contract]
  have he := (hB i j).sub hd
  rw [hz, zero_div, zero_mul, add_zero] at he
  exact he

/-- At a solution the affine derivative has the raised trace reversal
of the Ricci defect and the scalar wave variation, with the action sign. -/
theorem hasDerivAt_fieldEq_at_solution {c : Constants} {g m : Metric4} {φ ψ : Function4}
    {p : Four} (hg : ∀ i j, ContDiffAt ℝ 2 (fun q => g q i j) p)
    (hm : ∀ i j, ContDiffAt ℝ 2 (fun q => m q i j) p)
    (hφ : ContDiffAt ℝ 2 φ p) (hψ : ContDiffAt ℝ 2 ψ p)
    (hdet : IsUnit (g p).det) (hgs : (g p).IsSymm) (hsol : ScalarModel.fieldEq c g φ p = 0) :
    let T : Tensor := Matrix.of (metricScalarRicciVariation c.gamma g m φ ψ p)
    HasDerivAt (fun t : ℝ => ScalarModel.fieldEq c (g + t • m) (φ + t • ψ) p)
      (raise (g p) ((-c.gamma⁻¹) • traceAdjust (g p) T), scalarWaveVariation g m φ ψ p) 0 := by
  intro T
  have hγ : c.gamma ≠ 0 := (show 0 < c.gamma from
    mul_pos (mul_pos (by norm_num : (0:ℝ) < 16) Real.pi_pos) c.gravity).ne'
  let A (t : ℝ) := affineMetric g m t p
  let B (t : ℝ) := ricciScalarDefect c.gamma (affineMetric g m t) (affineScalar φ ψ t) p
  have hA (i j : Index) : HasDerivAt (fun t => A t i j) (m p i j) 0 :=
    hasDerivAt_affine_value ..
  have hI (i j : Index) : HasDerivAt (fun t => (A t)⁻¹ i j) ((-raise (g p) (m p)) i j) 0 :=
    hasDerivAt_inverseMetric_entry (g p) (m p) hdet i j
  have hB (i j : Index) : HasDerivAt (fun t => B t i j) (T i j) 0 :=
    hasDerivAt_metricScalarRicci_affine hg hm hdet (hφ.differentiableAt two_ne_zero)
      (hψ.differentiableAt two_ne_zero) c.gamma i j
  have hB₀ : B 0 = 0 := by
    have hR := (ricci_eq_scalarDyad_of_fieldEq hdet hgs hsol).1
    ext i j
    simp only [B, affineMetric_zero, affineScalar_zero, ricciScalarDefect,
      Matrix.of_apply, Matrix.zero_apply, hR, scalarDyad, Matrix.smul_apply, smul_eq_mul, sub_self]
  let R (t : ℝ) := (-c.gamma⁻¹) • traceAdjust (A t) (B t)
  let D : Tensor := (-c.gamma⁻¹) • traceAdjust (g p) T
  have hR₀ : R 0 = 0 := by simp [R, hB₀, traceAdjust, contract]
  have hR (i j : Index) : HasDerivAt (fun t => R t i j) (D i j) 0 := by
    simpa only [R, D, Matrix.smul_apply, smul_eq_mul, A, affineMetric_zero] using
      (hasDerivAt_traceAdjust_at_zero hA (fun a b => (hI a b).differentiableAt) hB hB₀ i j).const_mul
        (-c.gamma⁻¹)
  have hRaised (i j : Index) :
      HasDerivAt (fun t => raise (A t) (R t) i j) (raise (g p) D i j) 0 := by
    simpa only [A, affineMetric_zero, hR₀, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
      raise] using tensorDeriv_mul (tensorDeriv_mul hI hR) hI i j
  have hMetric (i j : Index) : HasDerivAt
      (fun t : ℝ => (ScalarModel.fieldEq c (g + t • m) (φ + t • ψ) p).1 i j) (raise (g p) D i j) 0 := by
    have he (t : ℝ) : (ScalarModel.fieldEq c (g + t • m) (φ + t • ψ) p).1 = raise (A t) (R t) :=
      fieldEq_traceAdjust c _ _ p hγ
    simp_rw [he]
    exact hRaised i j
  let A₀ : (Index → Index → ℝ) ≃L[ℝ] Tensor := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have hM : HasDerivAt (fun t : ℝ => (ScalarModel.fieldEq c (g + t • m) (φ + t • ψ) p).1)
      (raise (g p) D) 0 :=
    A₀.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => hMetric i j)
  exact hM.prodMk (hasDerivAt_box_affine (fun i j => (hg i j).differentiableAt two_ne_zero)
    (fun i j => (hm i j).differentiableAt two_ne_zero) hdet hφ hψ)

/-- The lower trace-reversed and scalar equations with the source on the
right imply the certified raised Euler source equation on the same field. -/
theorem hasDerivAt_fieldEq_of_lowered_source {c : Constants} {g m : Metric4} {φ ψ : Function4}
    {p : Four} {J : Source} (hg : ∀ i j, ContDiffAt ℝ 2 (fun q => g q i j) p)
    (hm : ∀ i j, ContDiffAt ℝ 2 (fun q => m q i j) p)
    (hφ : ContDiffAt ℝ 2 φ p) (hψ : ContDiffAt ℝ 2 ψ p)
    (hdet : IsUnit (g p).det) (hgs : (g p).IsSymm) (hsol : ScalarModel.fieldEq c g φ p = 0)
    (hT : ∀ i j, metricScalarRicciVariation c.gamma g m φ ψ p i j =
      -c.gamma * traceAdjust (g p) (loweredSourceTensor g J.1 p) i j)
    (hS : scalarWaveVariation g m φ ψ p = J.2 p) :
    HasDerivAt (fun t : ℝ => ScalarModel.fieldEq c (g + t • m) (φ + t • ψ) p) (J.1 p,J.2 p) 0 := by
  have h := hasDerivAt_fieldEq_at_solution hg hm hφ hψ hdet hgs hsol
  dsimp only at h
  have hγ : c.gamma ≠ 0 := (show 0 < c.gamma from
    mul_pos (mul_pos (by norm_num : (0:ℝ) < 16) Real.pi_pos) c.gravity).ne'
  have hT' : Matrix.of (metricScalarRicciVariation c.gamma g m φ ψ p) =
      (-c.gamma) • traceAdjust (g p) (loweredSourceTensor g J.1 p) := Matrix.ext hT
  rw [hT', traceAdjust_smul, traceAdjust_traceAdjust _ _ hdet hgs, smul_smul,
    show -c.gamma⁻¹ * -c.gamma = 1 by field_simp, one_smul, hS] at h
  have hRaise : raise (g p) (loweredSourceTensor g J.1 p) = J.1 p := by
    unfold raise loweredSourceTensor
    calc
      _ = ((g p)⁻¹ * g p) * J.1 p * (g p * (g p)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = J.1 p := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet,
        Matrix.one_mul, Matrix.mul_one]
  rwa [hRaise] at h

end QG.Scalar.Fields
