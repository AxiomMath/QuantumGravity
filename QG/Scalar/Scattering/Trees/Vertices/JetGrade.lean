import QG.Scalar.Scattering.Trees.Vertices.JetMetric
import QG.Scalar.Scattering.Trees.Vertices.JetCurvature

/-! Cardinality grading of square-free coefficients and the metric and curvature jets. -/

namespace QG.Scalar.Scattering
open ScalarModel

variable {ι K : Type} [DecidableEq ι]

/-- Multiply the coefficient of a subset of size `n` by `s ^ n`. -/
def scaleJetByCard {K M : Type} [Monoid K] [SMul K M]
    (s : K) (f : Finset ι → M) (A : Finset ι) : M :=
  s ^ A.card • f A

section Rings

variable [CommRing K]

theorem pow_card_split (s : K) {A B : Finset ι} (hB : B ⊆ A) :
    s ^ B.card * s ^ (A \ B).card = s ^ A.card := by
  rw [← pow_add, add_comm B.card, Finset.card_sdiff_add_card_eq_card hB]

/-- A scalar subset convolution preserves the cardinality grading. -/
theorem scalarConvolution_grade (s : K) (f g : Finset ι → K) (A : Finset ι)
    (S : Finset (Finset ι)) (hS : ∀ B ∈ S, B ⊆ A) :
    (∑ B ∈ S, scaleJetByCard s f B * scaleJetByCard s g (A \ B)) =
      s ^ A.card * ∑ B ∈ S, f B * g (A \ B) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun B hB => ?_
  simp only [scaleJetByCard, smul_eq_mul]
  rw [mul_mul_mul_comm, pow_card_split s (hS B hB)]

/-- A matrix subset convolution preserves the cardinality grading, including for
rectangular matrix factors. -/
theorem matrixConvolution_grade {m n p : Type} [Fintype n] (s : K)
    (f : Finset ι → Matrix m n K) (g : Finset ι → Matrix n p K) (A : Finset ι)
    (S : Finset (Finset ι)) (hS : ∀ B ∈ S, B ⊆ A) :
    (∑ B ∈ S, scaleJetByCard s f B * scaleJetByCard s g (A \ B)) =
      s ^ A.card • ∑ B ∈ S, f B * g (A \ B) := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun B hB => ?_
  simp only [scaleJetByCard]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_card_split s (hS B hB)]

theorem jetMul_grade (s : K) (f g : Finset ι → K) (A : Finset ι) :
    jetMul (scaleJetByCard s f) (scaleJetByCard s g) A = scaleJetByCard s (jetMul f g) A :=
  scalarConvolution_grade s f g A A.powerset fun _ hB => Finset.mem_powerset.mp hB

omit [DecidableEq ι] in
theorem jetD_grade (s : K) (d : Finset ι → Index → K) (i : Index) (f : Finset ι → K) (A : Finset ι) :
    jetD d i (scaleJetByCard s f) A = scaleJetByCard s (jetD d i f) A := by
  simp only [jetD, scaleJetByCard, smul_eq_mul, mul_left_comm (d A i)]

omit [DecidableEq ι] in
theorem scaleJetByCard_matrix_entry {m n : Type} (s : K) (f : Finset ι → Matrix m n K) (i : m) (j : n) :
    (fun A => scaleJetByCard s f A i j) = scaleJetByCard s (fun A => f A i j) := rfl

theorem inverseMetricJet_grade (s : K) (g : Finset ι → Matrix Index Index K) (A : Finset ι) :
    inverseMetricJet (scaleJetByCard s g) A = scaleJetByCard s (inverseMetricJet g) A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    obtain rfl | hA := A.eq_empty_or_nonempty
    · simp [scaleJetByCard]
    change inverseMetricJet (scaleJetByCard s g) A = s ^ A.card • inverseMetricJet g A
    rw [inverseMetricJet_nonempty _ A hA, inverseMetricJet_nonempty g A hA]
    have hsum :
        (∑ B ∈ A.ssubsets, inverseMetricJet (scaleJetByCard s g) B * scaleJetByCard s g (A \ B)) =
          s ^ A.card • ∑ B ∈ A.ssubsets, inverseMetricJet g B * g (A \ B) := calc
      _ = ∑ B ∈ A.ssubsets, scaleJetByCard s (inverseMetricJet g) B * scaleJetByCard s g (A \ B) :=
        Finset.sum_congr rfl fun B hB => by rw [ih B (Finset.mem_ssubsets.mp hB)]
      _ = _ := matrixConvolution_grade s (inverseMetricJet g) g A A.ssubsets
        fun _ hB => (Finset.mem_ssubsets.mp hB).subset
    rw [hsum, ← smul_neg, Matrix.smul_mul]

theorem metricDeterminantJet_grade (s : K) (g : Finset ι → Matrix Index Index K) (A : Finset ι) :
    metricDeterminantJet (scaleJetByCard s g) A = scaleJetByCard s (metricDeterminantJet g) A := by
  simp only [metricDeterminantJet, scaleJetByCard, Matrix.smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun B hB =>
    Finset.sum_congr rfl fun C hC => Finset.sum_congr rfl fun D hD => ?_
  rw [← pow_card_split s (Finset.mem_powerset.mp hB),
    ← pow_card_split s (Finset.mem_powerset.mp hC),
    ← pow_card_split s (Finset.mem_powerset.mp hD)]
  ring

theorem volumeFactorJetWithHalf_grade (s half : K) (d : Finset ι → K) (A : Finset ι) :
    volumeFactorJetWithHalf half (scaleJetByCard s d) A =
      scaleJetByCard s (volumeFactorJetWithHalf half d) A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    obtain rfl | hA := A.eq_empty_or_nonempty
    · simp [scaleJetByCard]
    change volumeFactorJetWithHalf half (scaleJetByCard s d) A =
      s ^ A.card * volumeFactorJetWithHalf half d A
    rw [volumeFactorJetWithHalf_nonempty half _ A hA, volumeFactorJetWithHalf_nonempty half d A hA]
    let v := volumeFactorJetWithHalf half d
    have hsum :
        (∑ B ∈ A.ssubsets.erase ∅, volumeFactorJetWithHalf half (scaleJetByCard s d) B *
          volumeFactorJetWithHalf half (scaleJetByCard s d) (A \ B)) =
            s ^ A.card * ∑ B ∈ A.ssubsets.erase ∅, v B * v (A \ B) := calc
      _ = ∑ B ∈ A.ssubsets.erase ∅, scaleJetByCard s v B * scaleJetByCard s v (A \ B) := by
        refine Finset.sum_congr rfl fun B hB => ?_
        obtain ⟨hB0, hBproper⟩ := Finset.mem_erase.mp hB
        have hBA := Finset.mem_ssubsets.mp hBproper
        have hcomp := Finset.sdiff_ssubset hBA.subset (Finset.nonempty_iff_ne_empty.mpr hB0)
        rw [ih B hBA, ih (A \ B) hcomp]
      _ = _ := scalarConvolution_grade s v v A (A.ssubsets.erase ∅)
        fun _ hB => (Finset.mem_ssubsets.mp (Finset.mem_erase.mp hB).2).subset
    rw [hsum]
    simp only [scaleJetByCard, smul_eq_mul, ← mul_neg, ← mul_sub, mul_assoc]
    rfl

theorem jetChristoffel_grade (s half : K) (d : Finset ι → Index → K)
    (g h : Finset ι → Matrix Index Index K) (a i j : Index) (A : Finset ι) :
    jetChristoffel half d (scaleJetByCard s g) (scaleJetByCard s h) a i j A =
      scaleJetByCard s (jetChristoffel half d g h a i j) A := by
  have hderivatives (b : Index) :
      (fun B => jetD d i (scaleJetByCard s (fun C => g C b j)) B +
        jetD d j (scaleJetByCard s (fun C => g C b i)) B -
        jetD d b (scaleJetByCard s (fun C => g C i j)) B) =
      scaleJetByCard s (fun B => jetD d i (fun C => g C b j) B +
        jetD d j (fun C => g C b i) B - jetD d b (fun C => g C i j) B) := by
    funext B
    simp only [jetD_grade, scaleJetByCard, smul_eq_mul, ← mul_add, ← mul_sub]
  simp only [jetChristoffel, scaleJetByCard_matrix_entry, hderivatives, jetMul_grade]
  simp only [scaleJetByCard, smul_eq_mul, ← Finset.mul_sum, mul_left_comm half, jetChristoffel]

theorem jetRicci_grade (s : K) (d : Finset ι → Index → K)
    (Γ : Index → Index → Index → Finset ι → K) (A : Finset ι) :
    jetRicci d (fun a i j => scaleJetByCard s (Γ a i j)) A =
      scaleJetByCard s (jetRicci d Γ) A := by
  ext i j
  simp only [jetRicci, Matrix.of_apply, jetD_grade, jetMul_grade]
  simp only [scaleJetByCard, Matrix.smul_apply, smul_eq_mul, ← mul_sub, ← Finset.mul_sum, ← mul_add,
    jetRicci, Matrix.of_apply]

theorem jetGradProduct_grade (s : K) (d : Finset ι → Index → K) (φ : Finset ι → K) (A : Finset ι) :
    jetGradProduct d (scaleJetByCard s φ) A = scaleJetByCard s (jetGradProduct d φ) A := by
  ext i j
  have hD (k : Index) : jetD d k (scaleJetByCard s φ) = scaleJetByCard s (jetD d k φ) :=
    funext (jetD_grade s d k φ)
  simp only [jetGradProduct, Matrix.of_apply, hD, jetMul_grade]
  rfl

theorem jetBox_grade (s : K) (d : Finset ι → Index → K) (h : Finset ι → Matrix Index Index K)
    (Γ : Index → Index → Index → Finset ι → K) (φ : Finset ι → K) (A : Finset ι) :
    jetBox d (scaleJetByCard s h) (fun a i j => scaleJetByCard s (Γ a i j)) (scaleJetByCard s φ) A =
      scaleJetByCard s (jetBox d h Γ φ) A := by
  have hD (k : Index) : jetD d k (scaleJetByCard s φ) = scaleJetByCard s (jetD d k φ) :=
    funext (jetD_grade s d k φ)
  have hoperator (i j : Index) :
      (fun B => jetD d i (jetD d j (scaleJetByCard s φ)) B -
        ∑ a, jetMul (scaleJetByCard s (Γ a i j)) (jetD d a (scaleJetByCard s φ)) B) =
      scaleJetByCard s (fun B => jetD d i (jetD d j φ) B - ∑ a, jetMul (Γ a i j) (jetD d a φ) B) := by
    funext B
    simp only [hD, jetD_grade, jetMul_grade]
    simp only [scaleJetByCard, smul_eq_mul, ← Finset.mul_sum, ← mul_sub]
  simp only [jetBox, scaleJetByCard_matrix_entry, hoperator, jetMul_grade]
  simp only [scaleJetByCard, smul_eq_mul, ← Finset.mul_sum, jetBox]

end Rings

theorem volumeFactorJet_grade [Field K] (s : K) (d : Finset ι → K) (A : Finset ι) :
    volumeFactorJet (scaleJetByCard s d) A = scaleJetByCard s (volumeFactorJet d) A :=
  volumeFactorJetWithHalf_grade s (2 : K)⁻¹ d A

end QG.Scalar.Scattering
