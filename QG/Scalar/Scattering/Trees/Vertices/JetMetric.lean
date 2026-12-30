import QG.Scalar.Scattering.Trees.Vertices.CoeffPhase
import QG.Scalar.Scattering.Trees.Vertices.CoeffMatrix
import QG.Scalar.Scattering.Trees.Vertices.CoeffDet
import QG.Scalar.Scattering.Trees.Vertices.CoeffVolume

/-! Square-free origin recursions for the inverse metric and volume factor. -/

open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Scattering
open ScalarModel

variable {ι K : Type} [DecidableEq ι]

section RingCoefficients

variable [CommRing K]

/-- The flat metric over the evaluation ring. -/
def metricEta : Matrix Index Index K := Matrix.diagonal fun i => if i = 0 then -1 else 1

/-- Origin data for the inverse metric, computed in order of increasing subset size. -/
def inverseMetricJet (g : Finset ι → Matrix Index Index K) (A : Finset ι) : Matrix Index Index K :=
  if A.Nonempty then
    -(∑ B ∈ A.ssubsets.attach, inverseMetricJet g B.1 * g (A \ B.1)) * metricEta
  else metricEta
termination_by A.card
decreasing_by
  exact Finset.card_lt_card (Finset.mem_ssubsets.mp B.2)

@[simp]
theorem inverseMetricJet_empty (g : Finset ι → Matrix Index Index K) :
    inverseMetricJet g ∅ = metricEta := by
  rw [inverseMetricJet]
  simp

theorem inverseMetricJet_nonempty (g : Finset ι → Matrix Index Index K) (A : Finset ι)
    (hA : A.Nonempty) :
    inverseMetricJet g A = -(∑ B ∈ A.ssubsets, inverseMetricJet g B * g (A \ B)) * metricEta := by
  rw [inverseMetricJet, ite_eq_left hA,
    Finset.sum_attach A.ssubsets (fun B => inverseMetricJet g B * g (A \ B))]

/-- Determinant origin data, using all ordered decompositions into four subsets. -/
def metricDeterminantJet (g : Finset ι → Matrix Index Index K) (A : Finset ι) : K :=
  ∑ σ : Equiv.Perm Index, ((Equiv.Perm.sign σ : ℤ) : K) *
    ∑ B ∈ A.powerset, ∑ C ∈ (A \ B).powerset, ∑ D ∈ ((A \ B) \ C).powerset,
      g B (σ 0) 0 * g C (σ 1) 1 * g D (σ 2) 2 * g (((A \ B) \ C) \ D) (σ 3) 3

private theorem proper_nonempty_complement {A B : Finset ι} (h : B ∈ A.ssubsets.erase ∅) :
    A \ B ⊂ A :=
  Finset.sdiff_ssubset (Finset.mem_ssubsets.mp (Finset.mem_erase.mp h).2).subset
    (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp h).1)

/-- Origin data for the volume factor with a supplied multiplier `half` for each
nonconstant coefficient. The constant coefficient is `1`. -/
def volumeFactorJetWithHalf (half : K) (d : Finset ι → K) (A : Finset ι) : K :=
  if A.Nonempty then
    (-d A - ∑ B ∈ (A.ssubsets.erase ∅).attach,
      volumeFactorJetWithHalf half d B.1 * volumeFactorJetWithHalf half d (A \ B.1)) * half
  else 1
termination_by A.card
decreasing_by
  · exact Finset.card_lt_card (Finset.mem_ssubsets.mp (Finset.mem_erase.mp B.2).2)
  · exact Finset.card_lt_card (proper_nonempty_complement B.2)

@[simp]
theorem volumeFactorJetWithHalf_empty (half : K) (d : Finset ι → K) :
    volumeFactorJetWithHalf half d ∅ = 1 := by
  rw [volumeFactorJetWithHalf]
  simp

theorem volumeFactorJetWithHalf_nonempty (half : K) (d : Finset ι → K)
    (A : Finset ι) (hA : A.Nonempty) :
    volumeFactorJetWithHalf half d A =
      (-d A - ∑ B ∈ A.ssubsets.erase ∅,
        volumeFactorJetWithHalf half d B * volumeFactorJetWithHalf half d (A \ B)) * half := by
  rw [volumeFactorJetWithHalf, ite_eq_left hA,
    Finset.sum_attach (A.ssubsets.erase ∅)
      (fun B => volumeFactorJetWithHalf half d B * volumeFactorJetWithHalf half d (A \ B))]

end RingCoefficients

section FieldCoefficients

variable [Field K]

/-- Origin data for the volume factor over a field. -/
def volumeFactorJet (d : Finset ι → K) (A : Finset ι) : K :=
  volumeFactorJetWithHalf (2 : K)⁻¹ d A

theorem volumeFactorJet_eq_withHalf (d : Finset ι → K) (A : Finset ι) :
    volumeFactorJet d A = volumeFactorJetWithHalf (2 : K)⁻¹ d A := rfl

@[simp]
theorem volumeFactorJet_empty (d : Finset ι → K) : volumeFactorJet d ∅ = 1 :=
  volumeFactorJetWithHalf_empty (2 : K)⁻¹ d

theorem volumeFactorJet_nonempty (d : Finset ι → K) (A : Finset ι) (hA : A.Nonempty) :
    volumeFactorJet d A =
      (-d A - ∑ B ∈ A.ssubsets.erase ∅, volumeFactorJet d B * volumeFactorJet d (A \ B)) / 2 := by
  simpa only [volumeFactorJet, div_eq_mul_inv] using volumeFactorJetWithHalf_nonempty (2 : K)⁻¹ d A hA

end FieldCoefficients

variable [Fintype ι]

omit [DecidableEq ι] in
private theorem metric_slice {G : (ι → ℝ) → Four → CTensor} {X : Four}
    (hG : ContDiffAt ℝ ∞ (Function.uncurry G) (0, X)) :
    ContDiffAt ℝ ∞ (fun t => G t X) 0 :=
  hG.comp (f := fun t => (t, X)) 0 (contDiffAt_id.prodMk contDiffAt_const)

private theorem coefficient_metric_matrix {k : ι → Four} {G : (ι → ℝ) → Four → CTensor}
    {g : Finset ι → CTensor} (hG : ∀ X, ContDiffAt ℝ ∞ (Function.uncurry G) (0, X))
    (hg : ∀ i j, HasPlaneCoefficients k (fun t X => G t X i j) (fun A => g A i j))
    (A : Finset ι) (X : Four) :
    coefficient A (fun t => G t X) = coefficientPhase k A X • g A := by
  ext i j
  exact (coefficient_clm (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap A
    (metric_slice (hG X))).symm.trans ((hg i j).2 A X)

/-- Inverse metric entries have the subset momentum phases with recursively computed
origin data. -/
theorem hasPlaneCoefficients_inverseMetric (k : ι → Four) {G : (ι → ℝ) → Four → CTensor}
    {g : Finset ι → CTensor} (hG : ∀ X, ContDiffAt ℝ ∞ (Function.uncurry G) (0, X))
    (h0 : ∀ X, G 0 X = eta)
    (hg : ∀ i j, HasPlaneCoefficients k (fun t X => G t X i j) (fun A => g A i j))
    (i j : Index) :
    HasPlaneCoefficients k (fun t X => ((G t X)⁻¹) i j) (fun A => inverseMetricJet g A i j) := by
  have hinv (X : Four) : ContDiffAt ℝ ∞ (Function.uncurry fun t Y => (G t Y)⁻¹) (0, X) :=
    smooth_matrix_inv (hG X) (by rw [h0 X, det_eta]; norm_num)
  refine ⟨fun X => smooth_matrix_entry (hinv X) i j, fun A X => ?_⟩
  have hmatrix : coefficient A (fun t => (G t X)⁻¹) = coefficientPhase k A X • inverseMetricJet g A := by
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      obtain rfl | hA := A.eq_empty_or_nonempty
      · rw [coefficient_empty, h0 X, eta_inv, inverseMetricJet_empty, coefficientPhase_empty, one_smul]
        rfl
      rw [coefficient_matrix_inv A hA (metric_slice (hG X)) (h0 X), inverseMetricJet_nonempty g A hA]
      have hsum :
          (∑ B ∈ A.ssubsets, coefficient B (fun t => (G t X)⁻¹) * coefficient (A \ B) (fun t => G t X)) =
            coefficientPhase k A X • ∑ B ∈ A.ssubsets, inverseMetricJet g B * g (A \ B) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun B hB => ?_
        have hBA := Finset.mem_ssubsets.mp hB
        rw [ih B hBA, coefficient_metric_matrix hG hg (A \ B) X, smul_mul_assoc, mul_smul_comm,
          smul_smul, coefficientPhase_split k hBA.subset X]
      change -(∑ B ∈ A.ssubsets, coefficient B (fun t => (G t X)⁻¹) *
        coefficient (A \ B) (fun t => G t X)) * eta = _
      rw [hsum, ← smul_neg, smul_mul_assoc]
      rfl
  calc
    _ = (coefficient A (fun t => (G t X)⁻¹)) i j :=
      coefficient_clm (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap A
        (metric_slice (hinv X))
    _ = _ := congrArg (fun M : CTensor => M i j) hmatrix

/-- A determinant has the total subset phase, with the determinant convolution as
its origin data. -/
theorem hasPlaneCoefficients_metricDeterminant (k : ι → Four) {G : (ι → ℝ) → Four → CTensor}
    {g : Finset ι → CTensor} (hG : ∀ X, ContDiffAt ℝ ∞ (Function.uncurry G) (0, X))
    (hg : ∀ i j, HasPlaneCoefficients k (fun t X => G t X i j) (fun A => g A i j)) :
    HasPlaneCoefficients k (fun t X => (G t X).det) (metricDeterminantJet g) := by
  refine ⟨fun X => smooth_matrix_det (hG X), fun A X => ?_⟩
  rw [coefficient_det A (metric_slice (hG X)), metricDeterminantJet]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun B hB =>
    Finset.sum_congr rfl fun C hC => Finset.sum_congr rfl fun D hD => ?_
  rw [(hg (σ 0) 0).2, (hg (σ 1) 1).2, (hg (σ 2) 2).2, (hg (σ 3) 3).2,
    ← coefficientPhase_split k (Finset.mem_powerset.mp hB) X,
    ← coefficientPhase_split k (Finset.mem_powerset.mp hC) X,
    ← coefficientPhase_split k (Finset.mem_powerset.mp hD) X]
  ring

/-- The principal volume factor has the subset momentum phases with recursively
computed origin data. -/
theorem hasPlaneCoefficients_volumeFactor (k : ι → Four) {G : (ι → ℝ) → Four → CTensor}
    {g : Finset ι → CTensor} (hG : ∀ X, ContDiffAt ℝ ∞ (Function.uncurry G) (0, X))
    (h0 : ∀ X, G 0 X = eta)
    (hg : ∀ i j, HasPlaneCoefficients k (fun t X => G t X i j) (fun A => g A i j)) :
    HasPlaneCoefficients k (fun t X => (-(G t X).det) ^ (1 / 2 : ℂ))
      (volumeFactorJet (metricDeterminantJet g)) := by
  let V (t : ι → ℝ) (X : Four) := (-(G t X).det) ^ (1 / 2 : ℂ)
  let d := metricDeterminantJet g
  have hdet (X : Four) : (G 0 X).det = -1 := by rw [h0 X, det_eta]
  have hnegdet (A : Finset ι) (X : Four) :
      coefficient A (fun t => -(G t X).det) = coefficientPhase k A X * -d A := by
    simpa only [neg_one_mul] using ((hasPlaneCoefficients_metricDeterminant k hG hg).scale (-1)).2 A X
  refine ⟨fun X => smooth_volume_factor (hG X) (hdet X), fun A X => ?_⟩
  change coefficient A (fun t => V t X) = coefficientPhase k A X * volumeFactorJet d A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    obtain rfl | hA := A.eq_empty_or_nonempty
    · simp [coefficient_empty, V, hdet X]
    rw [coefficient_volume_factor A hA (metric_slice (hG X)) (h0 X), volumeFactorJet_nonempty d A hA,
      hnegdet]
    have hsum :
        (∑ B ∈ A.ssubsets.erase ∅, coefficient B (fun t => V t X) * coefficient (A \ B) (fun t => V t X)) =
          coefficientPhase k A X * ∑ B ∈ A.ssubsets.erase ∅, volumeFactorJet d B * volumeFactorJet d (A \ B) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B hB => ?_
      have hBA := Finset.mem_ssubsets.mp (Finset.mem_erase.mp hB).2
      rw [ih B hBA, ih (A \ B) (proper_nonempty_complement hB), mul_mul_mul_comm,
        coefficientPhase_split k hBA.subset X]
    change (coefficientPhase k A X * -d A - ∑ B ∈ A.ssubsets.erase ∅,
      coefficient B (fun t => V t X) * coefficient (A \ B) (fun t => V t X)) / 2 = _
    rw [hsum, ← mul_sub, mul_div_assoc]

end QG.Scalar.Scattering
