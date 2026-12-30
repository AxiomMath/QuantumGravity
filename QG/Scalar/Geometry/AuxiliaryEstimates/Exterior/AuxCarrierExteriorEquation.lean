import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierEndCharge
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxReducedDifferenceForce

/-! The differentiated reduced equation on the actual exterior development. -/

noncomputable section
open Filter Set Matrix QG.ScalarModel
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.Scalar.Geometry.Gauge QG.Scalar.Fields
open private reducedRateProduct ricciRateProduct_diag metricJet scalarJet from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxReducedCoefficients
open private box_eq_principal_sub_contracted from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxReducedDifferenceForce
open private d4_eventuallyEq_of_germ from
  QG.Scalar.Geometry.Spacetime.HarmonicScalarCauchy

/-- The undivided coefficient of the quadratic gradient source. -/
def exteriorWaveCoefficient (c : Constants) (z : (ReducedComponent → ℝ))
    (j : ReducedComponent) (a b : ReducedRate) : ℝ :=
  reducedInverse z 0 0 * reducedQuadratic c z j a b

theorem analyticAt_exteriorWaveCoefficient (c : Constants) (j : ReducedComponent)
    (a b : ReducedRate) : AnalyticAt ℝ (fun z => exteriorWaveCoefficient c z j a b) 0 :=
  (analyticAt_reducedInverse 0 0).fun_mul (analyticAt_reducedQuadratic c j a b)

private theorem reducedMetric_carrierField (Z : Development) (p : Four) :
    reducedMetric (fun j => carrierField Z j p) = Z.1 p := by
  ext i j
  simp only [reducedMetric, Matrix.add_apply, Matrix.of_apply, carrierField]
  change flat4 i j + (Z.1 p i j - flat4 i j) = _
  ring

private theorem carrierField_metricD (Z : Development) (a i j : Index) (p : Four) :
    d4 (carrierField Z (.inl (i,j))) a p = matrixD Z.1 a p i j := by
  change d4 (fun q => Z.1 q i j - flat4 i j) a p = d4 (fun q => Z.1 q i j) a p
  simp only [d4, fderiv_sub_const]

/-- The physical covariant wave of the metric offsets and scalar on
the harmonic development, in the original undivided coefficients. -/
theorem carrierExterior_box_eq {c : Constants} {Z : Development} {p : Four}
    (hB : (Z.1 p)⁻¹ 0 0 ≠ 0) (hH : waveGauge Z.1 p)
    (hEq : ReducedEinsteinScalar c Z.1 Z.2 p) (j : ReducedComponent) :
    let z := fun a => carrierField Z a p
    let w := fun r : ReducedRate => d4 (carrierField Z r.2) r.1 p
    box Z.1 (carrierField Z j) p =
      ∑ a, ∑ b, exteriorWaveCoefficient c z j a b * (w a * w b) := by
  intro z w
  have hInv : reducedInverse z = (Z.1 p)⁻¹ := by unfold reducedInverse; rw [reducedMetric_carrierField]
  have hJ : metricJet w = fun a => matrixD Z.1 a p := by
    funext k
    exact Matrix.ext (fun i j => carrierField_metricD Z k i j p)
  have hS (k : Index) : scalarJet w k = d4 Z.2 k p := rfl
  have hGauge (k : Index) : contractedConnection Z.1 k p = 0 := hH k
  rw [box_eq_principal_sub_contracted]
  simp only [hGauge,zero_mul,Finset.sum_const_zero,sub_zero, exteriorWaveCoefficient,
    mul_assoc, ← Finset.mul_sum, reducedQuadratic_sum, hInv]
  cases j with
  | inl ij =>
    simp only [reducedRateProduct,Sum.elim_inl,hJ,hS,ricciRateProduct_diag]
    rw [mul_div_cancel₀ _ hB]
    have hField (b : Index) :
        d4 (carrierField Z (.inl ij)) b = d4 (fun q => Z.1 q ij.1 ij.2) b :=
      funext fun q => carrierField_metricD Z b ij.1 ij.2 q
    simpa only [wavePrincipalPart,metricWaveTerm,contract,secondDerivative,Matrix.of_apply,
      hField] using hEq.1 ij.1 ij.2
  | inr u =>
    simpa only [reducedRateProduct,Sum.elim_inr,mul_zero,wavePrincipalPart,
      contract,secondDerivative,Matrix.of_apply,carrierField,Sum.elim_inr] using hEq.2

private theorem exterior_d4_comm_outer {f : Function4} {O : Set Four}
    (hO : IsOpen O) (hf : ContDiffOn ℝ 3 f O) {p : Four} (hp : p ∈ O) (i j k : Index) :
    d4 (d4 (d4 f j) i) k p = d4 (d4 (d4 f k) j) i p := by
  have hj := (contDiffOn_d4_of_succ (n := 2) hO hf j).contDiffAt (hO.mem_nhds hp)
  rw [ADM.d4_comm_at hj]
  have hjk : d4 (d4 f j) k =ᶠ[𝓝 p] d4 (d4 f k) j :=
    Filter.mem_of_superset (hO.mem_nhds hp) fun q hq =>
      ADM.d4_comm_at ((hf.contDiffAt (hO.mem_nhds hq)).of_le (by decide)) j k
  exact (d4_eventuallyEq_of_germ hjk i).eq_of_nhds

/-- Commuting one coordinate derivative through the physical wave keeps
the same principal operator. Its commutator uses only one inverse-metric
derivative and second field derivatives. -/
theorem carrierExterior_box_d4 {c : Constants} {Z : Development} {O : Set Four}
    (hO : IsOpen O) (hM : ∀ i j, ContDiffOn ℝ 3 (fun p => Z.1 p i j) O)
    (hφ : ContDiffOn ℝ 3 Z.2 O)
    (hInv : ∀ p ∈ O, (Z.1 p).det ≠ 0) (hB : ∀ p ∈ O, (Z.1 p)⁻¹ 0 0 ≠ 0)
    (hH : ∀ p ∈ O, waveGauge Z.1 p) (hEq : ∀ p ∈ O, ReducedEinsteinScalar c Z.1 Z.2 p)
    {p : Four} (hp : p ∈ O) (j : ReducedComponent) (k : Index) :
    let u := carrierField Z j
    let F (q : Four) :=
      ∑ a, ∑ b, exteriorWaveCoefficient c (fun l => carrierField Z l q) j a b *
        (d4 (carrierField Z a.2) a.1 q * d4 (carrierField Z b.2) b.1 q)
    box Z.1 (d4 u k) p =
      d4 F k p - ∑ a, ∑ b, d4 (fun q => (Z.1 q)⁻¹ a b) k p * d4 (d4 u b) a p := by
  intro u F
  have hu : ContDiffOn ℝ 3 u O := by
    rcases j with ⟨i,j⟩ | ⟨⟩
    · exact (hM i j).sub contDiffOn_const
    · exact hφ
  rw [box_eq_principal_sub_contracted]
  have hg (a : Index) : contractedConnection Z.1 a p = 0 := hH p hp a
  simp only [hg,zero_mul,Finset.sum_const_zero,sub_zero]
  let G (q : Four) := wavePrincipalPart (Z.1 q)⁻¹ u q
  have hG : G =ᶠ[𝓝 p] F := Filter.mem_of_superset (hO.mem_nhds hp) fun q hq => by
    have ht := carrierExterior_box_eq (hB q hq) (hH q hq) (hEq q hq) j
    have he (a : Index) : contractedConnection Z.1 a q = 0 := hH q hq a
    change wavePrincipalPart (Z.1 q)⁻¹ u q = F q
    simpa only [box_eq_principal_sub_contracted,he,zero_mul,Finset.sum_const_zero,sub_zero] using ht
  rw [← (d4_eventuallyEq_of_germ hG k).eq_of_nhds]
  have hD (a b : Index) : DifferentiableAt ℝ (fun q => (Z.1 q)⁻¹ a b) p :=
    ((Fields.inv_contDiffOn_entries hM hInv a b).contDiffAt (hO.mem_nhds hp)).differentiableAt
      (by decide)
  have hU (a b : Index) : DifferentiableAt ℝ (d4 (d4 u b) a) p :=
    ((contDiffOn_d4_of_succ (n := 1) hO (contDiffOn_d4_of_succ (n := 2) hO hu b) a).contDiffAt
      (hO.mem_nhds hp)).differentiableAt one_ne_zero
  let a (i j : Index) : Function4 := fun q => (Z.1 q)⁻¹ i j
  let v (i j : Index) : Function4 := d4 (d4 u j) i
  have hS (i : Index) :
      d4 (fun q => ∑ l, a i l q * v i l q) k p =
        ∑ l, (d4 (a i l) k p * v i l p + a i l p * d4 (v i l) k p) := by
    rw [d4_sum Finset.univ (f := fun l q => a i l q * v i l q)
      (fun l _ => (hD i l).mul (hU i l)) k]
    exact Finset.sum_congr rfl fun l _ => d4_mul (hD i l) (hU i l) k
  have hSum :
      d4 G k p = ∑ i, ∑ l, (d4 (a i l) k p * v i l p + a i l p * d4 (v i l) k p) := by
    change d4 (fun q => ∑ i, ∑ l, a i l q * v i l q) k p = _
    rw [d4_sum Finset.univ (f := fun i q => ∑ l, a i l q * v i l q)
      (fun i _ => DifferentiableAt.fun_sum fun l _ => (hD i l).mul (hU i l)) k]
    exact Finset.sum_congr rfl fun i _ => hS i
  rw [hSum]
  simp only [wavePrincipalPart,contract,secondDerivative,Matrix.of_apply,a,v,Finset.sum_add_distrib,
    exterior_d4_comm_outer hO hu hp]
  ring

end QG.Scalar.Geometry.AuxiliaryPrice
