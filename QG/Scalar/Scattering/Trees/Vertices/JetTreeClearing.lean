import QG.Scalar.Scattering.Trees.Vertices.JetTreeMap
import QG.Scalar.Scattering.Trees.Vertices.JetGrade

/-! Cardinality-graded denominator clearing of the finite tree. -/

namespace QG.Scalar.Scattering
open ScalarModel

variable {ι K L : Type} [DecidableEq ι] [CommRing K]

theorem jetMatrixMul_grade (s : K) (f g : JetTensor ι K) (A : Finset ι) :
    jetMatrixMul (scaleJetByCard s f) (scaleJetByCard s g) A =
      scaleJetByCard s (jetMatrixMul f g) A :=
  matrixConvolution_grade s f g A A.powerset fun _ h => Finset.mem_powerset.mp h

theorem jetMatrixScale_grade (s : K) (f : Finset ι → K) (g : JetTensor ι K) (A : Finset ι) :
    jetMatrixScale (scaleJetByCard s f) (scaleJetByCard s g) A =
      scaleJetByCard s (jetMatrixScale f g) A := by
  simp only [jetMatrixScale, scaleJetByCard, smul_eq_mul, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun B hB => by
    rw [mul_right_comm _ (f B), pow_card_split s (Finset.mem_powerset.mp hB)]

theorem jetTrace_grade (s : K) (f g : JetTensor ι K) (A : Finset ι) :
    jetTrace (scaleJetByCard s f) (scaleJetByCard s g) A =
      scaleJetByCard s (jetTrace f g) A := by
  unfold jetTrace
  simp_rw [scaleJetByCard_matrix_entry, jetMul_grade]
  simp only [scaleJetByCard, Finset.smul_sum]

theorem jetTraceAdjust_grade (s half : K) (g h R : JetTensor ι K) (A : Finset ι) :
    jetTraceAdjust half (scaleJetByCard s g) (scaleJetByCard s h) (scaleJetByCard s R) A =
      scaleJetByCard s (jetTraceAdjust half g h R) A := by
  have ht : (fun B => half * jetTrace (scaleJetByCard s h) (scaleJetByCard s R) B) =
      scaleJetByCard s (fun B => half * jetTrace h R B) := by
    funext B
    rw [jetTrace_grade]
    simp only [scaleJetByCard, smul_eq_mul, mul_left_comm half]
  simp only [jetTraceAdjust, ht, jetMatrixScale_grade, scaleJetByCard, smul_sub]

omit [DecidableEq ι] in
private theorem grade_add {V : Type} [AddCommMonoid V] [DistribSMul K V] (s : K)
    (f g : Finset ι → V) (A : Finset ι) :
    scaleJetByCard s f A + scaleJetByCard s g A = scaleJetByCard s (fun B => f B + g B) A :=
  (smul_add _ _ _).symm

omit [DecidableEq ι] in
private theorem grade_sub {V : Type} [AddCommGroup V] [Module K V] (s : K)
    (f g : Finset ι → V) (A : Finset ι) :
    scaleJetByCard s f A - scaleJetByCard s g A = scaleJetByCard s (fun B => f B - g B) A :=
  (smul_sub _ _ _).symm

omit [DecidableEq ι] in
private theorem grade_smul {V : Type} [MulAction K V] (s a : K)
    (f : Finset ι → V) (A : Finset ι) :
    a • scaleJetByCard s f A = scaleJetByCard s (fun B => a • f B) A :=
  smul_comm _ _ _

theorem jetEuler_grade (s vertex α half : K) (g h R T : JetTensor ι K)
    (v box : Finset ι → K) (A : Finset ι) :
    jetEuler vertex α half (scaleJetByCard s g) (scaleJetByCard s h) (scaleJetByCard s R)
      (scaleJetByCard s T) (scaleJetByCard s v) (scaleJetByCard s box) A =
      scaleJetByCard s (jetEuler vertex α half g h R T v box) A := by
  let J : JetTensor ι K :=
    fun B => -α • jetTraceAdjust half g h R B + half • jetTraceAdjust half g h T B
  have hJ : (fun B => -α • jetTraceAdjust half (scaleJetByCard s g) (scaleJetByCard s h)
      (scaleJetByCard s R) B + half • jetTraceAdjust half (scaleJetByCard s g)
      (scaleJetByCard s h) (scaleJetByCard s T) B) = scaleJetByCard s J := by
    funext B
    simp only [J, jetTraceAdjust_grade, grade_smul, grade_add]
  have hmul : jetMatrixMul (scaleJetByCard s h) (scaleJetByCard s J) =
      scaleJetByCard s (jetMatrixMul h J) := funext (jetMatrixMul_grade s h J)
  have hraise : (fun B => vertex • jetMatrixMul
        (jetMatrixMul (scaleJetByCard s h) (scaleJetByCard s J)) (scaleJetByCard s h) B) =
      scaleJetByCard s (fun B => vertex • jetMatrixMul (jetMatrixMul h J) h B) := by
    funext B
    rw [hmul, jetMatrixMul_grade, grade_smul]
  simp only [jetEuler, hJ, hraise, jetMatrixScale_grade, jetMul_grade]
  rfl

theorem jetLagrangian_grade (s α half : K) (h R T : JetTensor ι K)
    (v : Finset ι → K) (A : Finset ι) :
    jetLagrangian α half (scaleJetByCard s h) (scaleJetByCard s R) (scaleJetByCard s T)
      (scaleJetByCard s v) A =
      scaleJetByCard s (jetLagrangian α half h R T v) A := by
  let J : JetTensor ι K := fun B => α • R B - half • T B
  have hJ : (fun B => α • scaleJetByCard s R B - half • scaleJetByCard s T B) =
      scaleJetByCard s J := funext fun B => by simp only [J, grade_smul, grade_sub]
  have htr : jetTrace (scaleJetByCard s h) (scaleJetByCard s J) =
      scaleJetByCard s (jetTrace h J) := funext (jetTrace_grade s h J)
  simp only [jetLagrangian, hJ, htr, jetMul_grade]
  rfl

theorem jetMetric_grade (s vertex : K) (u : Finset ι → JetMode K) (A : Finset ι) :
    jetMetric vertex (scaleJetByCard s u) A = scaleJetByCard s (jetMetric vertex u) A := by
  simp only [jetMetric, scaleJetByCard, Prod.smul_fst, smul_add, smul_comm vertex]
  split
  · rename_i h
    simp [h]
  · rw [smul_zero]

theorem jetEulerAt_grade (s vertex α half j : K) (d : Finset ι → Index → K)
    (u : Finset ι → JetMode K) (A : Finset ι) :
    jetEulerAt vertex α half j d (scaleJetByCard s u) A =
      scaleJetByCard s (jetEulerAt vertex α half j d u) A := by
  let g := jetMetric vertex u
  let h := inverseMetricJet g
  have hg : jetMetric vertex (scaleJetByCard s u) = scaleJetByCard s g :=
    funext (jetMetric_grade s vertex u)
  have hh : inverseMetricJet (scaleJetByCard s g) = scaleJetByCard s h :=
    funext (inverseMetricJet_grade s g)
  have hdet : metricDeterminantJet (scaleJetByCard s g) =
      scaleJetByCard s (metricDeterminantJet g) := funext (metricDeterminantJet_grade s g)
  have hvol : volumeFactorJetWithHalf half (scaleJetByCard s (metricDeterminantJet g)) =
      scaleJetByCard s (volumeFactorJetWithHalf half (metricDeterminantJet g)) :=
    funext (volumeFactorJetWithHalf_grade s half (metricDeterminantJet g))
  have hΓ : jetChristoffel half d (scaleJetByCard s g) (scaleJetByCard s h) =
      (fun a i j => scaleJetByCard s (jetChristoffel half d g h a i j)) :=
    funext fun a => funext fun i => funext fun j => funext (jetChristoffel_grade s half d g h a i j)
  simp only [jetEulerAt, hg, hh, hdet, hvol, hΓ, jetRicci_grade, jetGradProduct_grade, jetBox_grade,
    show (fun B => (scaleJetByCard s u B).2) = scaleJetByCard s (fun B => (u B).2) from rfl,
    ← smul_eq_mul j, grade_smul, jetEuler_grade]
  rfl

theorem jetLagrangianAt_grade (s vertex α half j : K) (d : Finset ι → Index → K)
    (u : Finset ι → JetMode K) (A : Finset ι) :
    jetLagrangianAt vertex α half j d (scaleJetByCard s u) A =
      scaleJetByCard s (jetLagrangianAt vertex α half j d u) A := by
  let g := jetMetric vertex u
  let h := inverseMetricJet g
  have hg : jetMetric vertex (scaleJetByCard s u) = scaleJetByCard s g :=
    funext (jetMetric_grade s vertex u)
  have hh : inverseMetricJet (scaleJetByCard s g) = scaleJetByCard s h :=
    funext (inverseMetricJet_grade s g)
  have hdet : metricDeterminantJet (scaleJetByCard s g) =
      scaleJetByCard s (metricDeterminantJet g) := funext (metricDeterminantJet_grade s g)
  have hvol : volumeFactorJetWithHalf half (scaleJetByCard s (metricDeterminantJet g)) =
      scaleJetByCard s (volumeFactorJetWithHalf half (metricDeterminantJet g)) :=
    funext (volumeFactorJetWithHalf_grade s half (metricDeterminantJet g))
  have hΓ : jetChristoffel half d (scaleJetByCard s g) (scaleJetByCard s h) =
      (fun a i j => scaleJetByCard s (jetChristoffel half d g h a i j)) :=
    funext fun a => funext fun i => funext fun j => funext (jetChristoffel_grade s half d g h a i j)
  simp only [jetLagrangianAt, hg, hh, hdet, hvol, hΓ, jetRicci_grade, jetGradProduct_grade,
    show (fun B => (scaleJetByCard s u B).2) = scaleJetByCard s (fun B => (u B).2) from rfl,
    grade_smul, jetLagrangian_grade]
  rfl

theorem jetDeDonder_smul (half w s : K) (u : JetMode K) :
    jetDeDonder half w (s • u) = s • jetDeDonder half w u := by
  have htr : (∑ i : Index, ∑ j : Index, metricEta i j * (s • u.1) i j) =
      s * ∑ i : Index, ∑ j : Index, metricEta i j * u.1 i j := by
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm s]
  simp only [jetDeDonder, Prod.smul_fst, Prod.smul_snd, htr,
    Matrix.mul_smul, Matrix.smul_mul, mul_left_comm half, ← smul_smul s, ← smul_sub,
    ← Prod.smul_mk, smul_comm w s]

variable [Fintype ι]

theorem jetSeed_grade (s : K) (u : ι → JetMode K) (A : Finset ι) :
    jetSeed (fun i => s • u i) A = scaleJetByCard s (jetSeed u) A := by
  simp only [jetSeed, scaleJetByCard, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : A = {i}
  · simp [hi]
  · simp [hi]

/-- Clear a common factor from the external modes and one factor from each
propagator. At every correction step the subset of cardinality n picks up an
additional n powers of the common denominator. -/
def jetClearedPartialTree (den vertex α half j : K) (d : Finset ι → Index → K)
    (wClear : Finset ι → K) (uClear : ι → JetMode K) : ℕ → Finset ι → JetMode K
  | 0 => jetSeed uClear
  | n + 1 => fun A =>
    let U := jetClearedPartialTree den vertex α half j d wClear uClear n
    den ^ A.card • U A + if A.card = n + 2 then jetDeDonder half
      (den ^ (A.card - 1) * wClear A) (jetEulerAt vertex α half j d U A) else 0

def jetClearedTree (den vertex α half j : K) (d : Finset ι → Index → K)
    (wClear : Finset ι → K) (uClear : ι → JetMode K) : K :=
  jetLagrangianAt vertex α half j d
    (jetClearedPartialTree den vertex α half j d wClear uClear (Fintype.card ι - 3)) Finset.univ

theorem jetClearedPartialTree_eq (den vertex α half j : K) (d : Finset ι → Index → K)
    (wClear w : Finset ι → K) (u : ι → JetMode K) (n : ℕ)
    (hw : ∀ A, 2 ≤ A.card → A.card ≤ n + 1 → wClear A = den * w A) (A : Finset ι) :
    jetClearedPartialTree den vertex α half j d wClear (fun i => den • u i) n A =
      scaleJetByCard (den^(n+1)) (jetPartialTree vertex α half j d w u n) A := by
  induction n generalizing A with
  | zero => simpa only [jetClearedPartialTree, jetPartialTree, Nat.zero_add, pow_one] using
      jetSeed_grade den u A
  | succ n ih =>
    let U := jetPartialTree vertex α half j d w u n
    have hh : jetClearedPartialTree den vertex α half j d wClear
        (fun i => den • u i) n = scaleJetByCard (den^(n+1)) U :=
      funext fun B => ih (fun C h₁ h₂ => hw C h₁ (by omega)) B
    simp only [jetClearedPartialTree, jetPartialTree, hh, jetEulerAt_grade, scaleJetByCard,
      smul_smul, smul_add, jetDeDonder_smul]
    have hpow : den ^ A.card * (den ^ (n+1)) ^ A.card = (den ^ (n+1+1)) ^ A.card := by
      rw [← mul_pow, mul_comm den, ← pow_succ]
    rw [hpow]
    congr 1
    split
    · rename_i h
      rw [hw A (by omega) (by omega)]
      have hp : den ^ (A.card - 1) * (den * w A) = den ^ A.card * w A := by
        rw [← mul_assoc, ← pow_succ, show A.card - 1 + 1 = A.card by omega]
      rw [hp]
      simp only [jetDeDonder, smul_smul, ← hpow]
      rw [mul_left_comm, ← mul_assoc]
    · rw [smul_zero]

theorem jetClearedTree_eq (den vertex α half j : K) (d : Finset ι → Index → K)
    (wClear w : Finset ι → K) (u : ι → JetMode K)
    (hw : ∀ A ∈ internal ι, wClear A = den * w A) :
    jetClearedTree den vertex α half j d wClear (fun i => den • u i) =
      (den ^ (Fintype.card ι - 3 + 1)) ^ Fintype.card ι *
        jetTree vertex α half j d w u := by
  have hw' (A : Finset ι) (h₁ : 2 ≤ A.card) (h₂ : A.card ≤ Fintype.card ι - 3 + 1) :
      wClear A = den * w A := hw A (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ A), h₁, by omega⟩)
  have hU := funext (jetClearedPartialTree_eq den vertex α half j d wClear w u _ hw')
  simp only [jetClearedTree, hU, jetLagrangianAt_grade, scaleJetByCard, Finset.card_univ,
    smul_eq_mul, jetTree]

variable [CommRing L]

theorem map_jetClearedPartialTree (F : K →+* L) (den vertex α half j : K)
    (d : Finset ι → Index → K) (wClear : Finset ι → K) (uClear : ι → JetMode K)
    (n : ℕ) (A : Finset ι) :
    jetModeMap F (jetClearedPartialTree den vertex α half j d wClear uClear n A) =
      jetClearedPartialTree (F den) (F vertex) (F α) (F half) (F j) (fun B i => F (d B i))
        (fun B => F (wClear B)) (fun i => jetModeMap F (uClear i)) n A := by
  induction n generalizing A with
  | zero => simp only [jetClearedPartialTree, jetSeed, map_sum, apply_ite (jetModeMap F), map_zero]
  | succ n ih =>
    simp only [jetClearedPartialTree, map_add, map_jetMode_smul, map_pow, apply_ite (jetModeMap F),
      map_zero, ih, map_jetDeDonder, map_mul, map_jetEulerAt]

theorem map_jetClearedTree (F : K →+* L) (den vertex α half j : K)
    (d : Finset ι → Index → K) (wClear : Finset ι → K) (uClear : ι → JetMode K) :
    F (jetClearedTree den vertex α half j d wClear uClear) =
      jetClearedTree (F den) (F vertex) (F α) (F half) (F j) (fun B i => F (d B i))
        (fun B => F (wClear B)) (fun i => jetModeMap F (uClear i)) := by
  simp only [jetClearedTree, map_jetLagrangianAt, map_jetClearedPartialTree]

end QG.Scalar.Scattering
