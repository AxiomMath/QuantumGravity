import QG.Scalar.Fields.Peierls.WaitActionDensity
import QG.Scalar.Fields.Reconstruction.StressVariation
import QG.Scalar.Fields.Peierls.WaitEulerVariation

/-! The metric, scalar and volume terms in the local action derivative. -/

noncomputable section

open Matrix
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.ADM (traceAdjust)
open private massElement_ray contract_cycles contract_neg_left contract_sub_right contract_smul_right
  from QG.Scalar.Fields.Reconstruction.StressVariation
open private fieldEq_traceAdjust from QG.Scalar.Fields.Peierls.WaitEulerVariation

private theorem contract_comm_action (B D : Tensor) : contract B D = contract D B := by
  simp only [contract, mul_comm (B _ _) (D _ _)]

private theorem contract_action_ricciVariation (γ : ℝ) (g m : Metric4)
    (φ ψ : Function4) (p : Four) (hg : (g p).IsSymm) :
    contract (g p)⁻¹ (Matrix.of (metricScalarRicciVariation γ g m φ ψ p)) =
      contract (g p)⁻¹ (ricciVariation g m p) -
        γ * ∑ i, ∑ j, (g p)⁻¹ i j * (d4 ψ i p * d4 φ j p) := by
  have h (i j : Index) :
      (g p)⁻¹ i j * (γ / 2 * (d4 ψ i p * d4 φ j p + d4 φ i p * d4 ψ j p)) =
        (γ / 2) * ((g p)⁻¹ i j * (d4 ψ i p * d4 φ j p)) +
        (γ / 2) * ((g p)⁻¹ j i * (d4 ψ j p * d4 φ i p)) := by
    rw [hg.inv.apply j i]
    ring
  simp only [contract, Matrix.of_apply, metricScalarRicciVariation, mul_sub, h,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hs :
      (∑ i, ∑ j, (g p)⁻¹ j i * (d4 ψ j p * d4 φ i p)) =
        ∑ i, ∑ j, (g p)⁻¹ i j * (d4 ψ i p * d4 φ j p) := Finset.sum_comm
  rw [hs]
  ring

private theorem raise_traceAdjust_action (G D : Tensor) (h : IsUnit G.det) :
    raise G (traceAdjust G D) = raise G D - (contract G⁻¹ D / 2) • G⁻¹ := by
  unfold raise traceAdjust
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.nonsing_inv_mul _ h, Matrix.one_mul]

/-- The algebraic first variation before writing the Ricci and scalar-gradient
terms as a divergence. No equation on the background is used. -/
theorem hasDerivAt_einsteinScalarActionDensity_affine {c : Constants} {g : Metric4}
    {φ : Function4} {u : Source} {p : Four}
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun q => g q i j) p)
    (hm : ∀ i j, ContDiffAt ℝ 2 (fun q => u.1 q i j) p)
    (hφ : DifferentiableAt ℝ φ p) (hψ : DifferentiableAt ℝ u.2 p)
    (hgs : (g p).IsSymm) (hms : (u.1 p).IsSymm) (hdet : (g p).det < 0) :
    HasDerivAt (fun t : ℝ => einsteinScalarActionDensity c
        (affineMetric g u.1 t) (affineScalar φ u.2 t) p)
      (massElement (g p) * (contract (fieldEq c g φ p).1 (u.1 p) +
        c.gamma⁻¹ * contract (g p)⁻¹ (ricciVariation g u.1 p) -
        ∑ i, ∑ j, (g p)⁻¹ i j * (d4 u.2 i p * d4 φ j p))) 0 := by
  let G := g p
  let M := u.1 p
  let D := ricciScalarDefect c.gamma g φ p
  let T := Matrix.of (metricScalarRicciVariation c.gamma g u.1 φ u.2 p)
  let Dₜ (t : ℝ) := ricciScalarDefect c.gamma (affineMetric g u.1 t) (affineScalar φ u.2 t) p
  have hγ : c.gamma ≠ 0 := (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 16) Real.pi_pos) c.gravity).ne'
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.mpr hdet.ne
  have hD (i j : Index) : HasDerivAt (fun t : ℝ => Dₜ t i j) (T i j) 0 := by
    simpa only [Dₜ, T, ricciScalarDefect, Matrix.of_apply] using
      hasDerivAt_metricScalarRicci_affine hg hm hunit hφ hψ c.gamma i j
  have hInv (i j : Index) : HasDerivAt (fun t : ℝ => (G + t • M)⁻¹ i j) ((-raise G M) i j) 0 :=
    hasDerivAt_inverseMetric_entry G M hunit i j
  have hCon : HasDerivAt (fun t : ℝ => contract (G + t • M)⁻¹ (Dₜ t))
      (-contract M (raise G D) + contract G⁻¹ T) 0 := by
    change HasDerivAt _ (-contract M (G⁻¹ * D * G⁻¹) + contract G⁻¹ T) 0
    rw [← contract_cycles G⁻¹ M D hgs.inv hms, ← contract_neg_left]
    unfold contract
    simp only [← Finset.sum_add_distrib]
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j _
    simpa only [Pi.mul_def, raise, zero_smul, add_zero, Dₜ, D, affineMetric_zero, affineScalar_zero] using (hInv i j).mul (hD i j)
  simp only [einsteinScalarActionDensity_eq]
  change HasDerivAt (fun t : ℝ => c.gamma⁻¹ * contract (G + t • M)⁻¹ (Dₜ t) *
    massElement (G + t • M)) _ 0
  have hFull := (hCon.const_mul c.gamma⁻¹).mul (massElement_ray G M hms hdet)
  convert hFull using 1
  simp only [zero_smul, add_zero, Dₜ, affineMetric_zero, affineScalar_zero]
  have hE : contract (fieldEq c g φ p).1 M =
      -c.gamma⁻¹ * (contract M (raise G D) - (contract G⁻¹ D / 2) * contract M G⁻¹) := by
    rw [fieldEq_traceAdjust c g φ p hγ]
    change contract (raise G ((-c.gamma⁻¹) • traceAdjust G D)) M = _
    have hraise (t : ℝ) (B : Tensor) : raise G (t • B) = t • raise G B := by
      simp only [raise, Matrix.mul_smul, Matrix.smul_mul]
    rw [hraise, contract_comm_action ((-c.gamma⁻¹) • _) M, contract_smul_right,
      raise_traceAdjust_action G D hunit, contract_sub_right, contract_smul_right]
  have hT := contract_action_ricciVariation c.gamma g u.1 φ u.2 p hgs
  change contract G⁻¹ T = _ at hT
  rw [hE, hT]
  field_simp
  ring

end QG.Scalar.Fields
