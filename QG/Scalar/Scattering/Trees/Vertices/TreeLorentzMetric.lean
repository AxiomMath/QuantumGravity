import QG.Scalar.Scattering.Trees.Vertices.TreeLorentzAction

/-! Transport of the flat boundary conditions and the determinant recursion. -/

open scoped Matrix ContDiff Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel

variable {ι K : Type} [DecidableEq ι] [CommRing K]

theorem metricEta_mul_self : (metricEta : TreeMatrix K) * metricEta = 1 := by
  rw [metricEta, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  split <;> simp

@[simp] theorem metricEta_transpose : (metricEta : TreeMatrix K)ᵀ = metricEta := by
  ext i j
  by_cases h : i = j
  · subst j; rfl
  · simp [metricEta, h, Ne.symm h]

theorem metricEta_mul_forward (P Q : TreeMatrix K) (hQP : Q * P = 1)
    (hQ : Qᵀ * metricEta * Q = metricEta) :
    metricEta * P = Qᵀ * metricEta := by
  calc
    _ = (Qᵀ * metricEta * Q) * P := by rw [hQ]
    _ = _ := by rw [Matrix.mul_assoc (Qᵀ * metricEta), hQP, Matrix.mul_one]

theorem forward_transpose_mul_metricEta (P Q : TreeMatrix K) (hQP : Q * P = 1)
    (hQ : Qᵀ * metricEta * Q = metricEta) :
    Pᵀ * metricEta = metricEta * Q := by
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, metricEta_transpose] using
    congrArg Matrix.transpose (metricEta_mul_forward P Q hQP hQ)

private theorem forward_mul_eta_transpose (P Q : TreeMatrix K) (hQP : Q * P = 1)
    (hQ : Qᵀ * metricEta * Q = metricEta) :
    Q * metricEta = metricEta * Pᵀ := by
  have h := forward_transpose_mul_metricEta P Q hQP hQ
  calc
    _ = (metricEta * metricEta) * Q * metricEta := by rw [metricEta_mul_self, Matrix.one_mul]
    _ = metricEta * (metricEta * Q) * metricEta := by rw [Matrix.mul_assoc metricEta metricEta Q]
    _ = _ := by rw [← h, Matrix.mul_assoc, Matrix.mul_assoc Pᵀ,
      metricEta_mul_self, Matrix.mul_one]

theorem jetMetric_transport (Q : TreeMatrix K) (hQ : Qᵀ * metricEta * Q = metricEta)
    (vertex : K) (u : Finset ι → JetMode K) :
    jetMetric vertex (fun B => (Qᵀ * (u B).1 * Q, (u B).2)) =
      pullJet Q (jetMetric vertex u) := by
  funext B
  simp only [jetMetric, pullJet, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  by_cases h : B = ∅ <;> simp [h, hQ]

theorem inverseMetricJet_transport (P Q : TreeMatrix K) (hQP : Q * P = 1) (hPQ : P * Q = 1)
    (hQ : Qᵀ * metricEta * Q = metricEta) (g : JetTensor ι K) :
    inverseMetricJet (pullJet Q g) = pushJet P (inverseMetricJet g) := by
  have ht : Pᵀ * Qᵀ = 1 := by rw [← Matrix.transpose_mul, hQP, Matrix.transpose_one]
  have hqe := forward_mul_eta_transpose P Q hQP hQ
  funext A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    obtain rfl | hA := A.eq_empty_or_nonempty
    · simp only [inverseMetricJet_empty, pushJet]
      rw [Matrix.mul_assoc, ← hqe, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
    rw [inverseMetricJet_nonempty _ _ hA]
    unfold pushJet
    rw [inverseMetricJet_nonempty _ _ hA]
    have he :
        (∑ B ∈ A.ssubsets, inverseMetricJet (pullJet Q g) B * pullJet Q g (A \ B)) =
          P * (∑ B ∈ A.ssubsets, inverseMetricJet g B * g (A \ B)) * Q := by
      simp only [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun B hB => ?_
      rw [ih B (Finset.mem_ssubsets.mp hB)]
      simp only [pushJet, pullJet]
      calc
        _ = P * (inverseMetricJet g B * (Pᵀ * Qᵀ) * g (A \ B)) * Q := by
          simp only [Matrix.mul_assoc]
        _ = _ := by rw [ht, Matrix.mul_one]
    rw [he]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, hqe]

theorem jetDeDonder_transport (P Q : TreeMatrix K) (hQP : Q * P = 1)
    (hQ : Qᵀ * metricEta * Q = metricEta)
    (half weight : K) (u : JetMode K) :
    jetDeDonder half weight (P * u.1 * Pᵀ, u.2) =
      let v := jetDeDonder half weight u
      (Qᵀ * v.1 * Q, v.2) := by
  have he := metricEta_mul_forward P Q hQP hQ
  have ht := forward_transpose_mul_metricEta P Q hQP hQ
  have htrace :
      (∑ i, ∑ j, (metricEta : TreeMatrix K) i j * (P * u.1 * Pᵀ) i j) =
        ∑ i, ∑ j, (metricEta : TreeMatrix K) i j * u.1 i j := by
    have h := matrixPair_transport P Q u.1 metricEta hQP
    rw [hQ] at h
    simpa only [mul_comm] using h
  simp only [jetDeDonder, htrace]
  refine Prod.ext ?_ rfl
  simp only [Prod.smul_fst, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hQ]
  congr 2
  calc
    _ = (metricEta * P) * u.1 * (Pᵀ * metricEta) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [he, ht]; simp only [Matrix.mul_assoc]

end QG.Scalar.Scattering
