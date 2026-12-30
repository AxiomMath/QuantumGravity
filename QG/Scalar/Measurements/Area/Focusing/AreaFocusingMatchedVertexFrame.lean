import QG.Canonical.ProperChange
import QG.Scalar.Geometry.Spacetime.NormalGaussVariation
import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation

/-! A smooth orthonormal launch frame for the signed vertex metric. -/

noncomputable section
open Filter Set Matrix QG.ScalarModel
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry.Gauge
  (coordinate_apply linear_expansion unit_expansion matrixOf_apply matrixOf_id)
open private metricBilinear metricBilinear_apply metricPair_unit from QG.Canonical.ProperChange
open private metricPair_comm from QG.Scalar.Geometry.Spacetime.NormalGaussVariation
open private flatBlock from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMetricRegular
open private flatBlock_pair from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation

private def vertexSign (i : Index) : ℝ := if i = 0 then -1 else 1

private theorem vertexSign_sq (i : Index) : vertexSign i ^ 2 = 1 := by
  by_cases hi : i = 0 <;> norm_num [vertexSign,hi]

private theorem vertexVacuum_basis (i j : Index) :
    metricPair (assemble 1 1 0) (unit4 i) (unit4 j) =
      if i = j then vertexSign i else 0 := by
  rw [metricPair_unit]
  refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j
  all_goals simp [assemble, vertexSign, Matrix.one_apply, Ne.symm (Fin.succ_ne_zero _)]

private theorem vertexVacuum_pair (v w : Four) :
    metricPair (assemble 1 1 0) v w = minkowski v w := by
  have h : assemble 1 1 0 = flatBlock 1 := by
    ext i j
    refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j
    all_goals simp [assemble,flatBlock]
  rw [h]
  exact flatBlock_pair v w

private theorem vertexPair_contDiffAt {h : ℝ → Tensor} {v w : ℝ → Four} {a : ℝ}
    {m : ℕ∞ω} (hh : ∀ i j, ContDiffAt ℝ m (fun a => h a i j) a)
    (hv : ContDiffAt ℝ m v a) (hw : ContDiffAt ℝ m w a) :
    ContDiffAt ℝ m (fun a => metricPair (h a) (v a) (w a)) a := by
  have hv' (i : Index) : ContDiffAt ℝ m (fun a => at4 (v a) i) a := by
    simpa only [Function.comp_def,coordinate_apply] using
      (QG.Scalar.Geometry.Gauge.coordinate i).contDiff.contDiffAt.comp a hv
  have hw' (i : Index) : ContDiffAt ℝ m (fun a => at4 (w a) i) a := by
    simpa only [Function.comp_def,coordinate_apply] using
      (QG.Scalar.Geometry.Gauge.coordinate i).contDiff.contDiffAt.comp a hw
  unfold metricPair
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((hh i j).mul (hv' i)).mul (hw' j)

private def vertexGramStep (h : Tensor) (k : Index) (W : Index → Four) (j : Index) : Four :=
  if k < j then
    W j - (metricPair h (W k) (W j) / metricPair h (W k) (W k)) • W k
  else W j

private theorem vertexGramStep_orthogonal {h : Tensor} {k : Index} {W : Index → Four}
    (hp : metricPair h (W k) (W k) ≠ 0)
    (hPrev : ∀ i j, i < k → i < j → metricPair h (W i) (W j) = 0) :
    ∀ i j, i ≤ k → i < j →
      metricPair h (vertexGramStep h k W i) (vertexGramStep h k W j) = 0 := by
  intro i j hik hij
  rw [show vertexGramStep h k W i = W i from ite_eq_right (not_lt_of_ge hik)]
  by_cases hj : k < j
  · rw [show vertexGramStep h k W j =
      W j - (metricPair h (W k) (W j) / metricPair h (W k) (W k)) • W k from ite_eq_left hj]
    rw [← metricBilinear_apply, map_sub, map_smul]
    simp only [metricBilinear_apply,smul_eq_mul]
    rcases eq_or_lt_of_le hik with rfl | hi
    · rw [div_mul_cancel₀ _ hp,sub_self]
    · rw [hPrev i j hi hij,hPrev i k hi hi,mul_zero,sub_zero]
  · rw [show vertexGramStep h k W j = W j from ite_eq_right hj]
    exact hPrev i j (hij.trans_le (le_of_not_gt hj)) hij

private theorem vertexGramStep_vacuum (k : Index) :
    vertexGramStep (assemble 1 1 0) k unit4 = unit4 := by
  funext j
  by_cases hj : k < j
  · simp [vertexGramStep,hj,vertexVacuum_basis,hj.ne]
  · exact ite_eq_right hj

private theorem vertexGramStep_contDiffAt {h : ℝ → Tensor} {W : ℝ → Index → Four}
    {a : ℝ} {m : ℕ∞ω} (hh : ∀ i j, ContDiffAt ℝ m (fun a => h a i j) a)
    (hW : ∀ j, ContDiffAt ℝ m (fun a => W a j) a) {k : Index}
    (hp : metricPair (h a) (W a k) (W a k) ≠ 0) (j : Index) :
    ContDiffAt ℝ m (fun a => vertexGramStep (h a) k (W a) j) a := by
  by_cases hj : k < j
  · simp only [vertexGramStep,hj,ite_true]
    exact (hW j).sub
      (((vertexPair_contDiffAt hh (hW k) (hW j)).div
        (vertexPair_contDiffAt hh (hW k) (hW k)) hp).smul (hW k))
  · simpa only [vertexGramStep,hj,ite_false] using hW j

private def vertexFrameOfColumns (W : Index → Four) : Four →L[ℝ] Four :=
  ∑ j, (QG.Scalar.Geometry.Gauge.coordinate j).smulRight (W j)

private theorem vertexFrameOfColumns_unit (W : Index → Four) (i : Index) :
    vertexFrameOfColumns W (unit4 i) = W i := by
  have hCoord (j : Index) : at4 (unit4 i) j = if j = i then 1 else 0 := by
    have h := congrArg (fun M : Tensor => M j i) matrixOf_id
    simpa only [matrixOf_apply,ContinuousLinearMap.id_apply,Matrix.one_apply] using h
  simp [vertexFrameOfColumns,_root_.sum_apply,ContinuousLinearMap.smulRight_apply,hCoord,ite_smul]

private theorem vertexPair_eq_of_basis {g h : Tensor} (E : Four →L[ℝ] Four)
    (hPair : ∀ i j, metricPair g (E (unit4 i)) (E (unit4 j)) =
      metricPair h (unit4 i) (unit4 j)) (v w : Four) :
    metricPair g (E v) (E w) = metricPair h v w := by
  have hRead (i : Index) : metricBilinear g (E (unit4 i)) (E w) =
      metricBilinear h (unit4 i) w := by
    conv_lhs => rw [linear_expansion E w]
    conv_rhs => rw [← unit_expansion w]
    simp only [map_sum,map_smul,metricBilinear_apply,hPair]
  simp only [← metricBilinear_apply]
  conv_lhs => rw [linear_expansion E v]
  conv_rhs => rw [← unit_expansion v]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,hRead]

set_option maxHeartbeats 900000 in
/-- The actual signed vertex metric admits a smooth launch frame on one signed
interval. The first column stays on the positive observer time line and the
remaining columns complete the Minkowski frame in the fixed coordinate order. -/
theorem matchedSky_vertex_frame {h : ℝ → Tensor} {O : Set ℝ} (hO : IsOpen O) (hZero : 0 ∈ O)
    (hVac : h 0 = assemble 1 1 0)
    (hSymm : ∀ a ∈ O, (h a).IsSymm)
    (hSmooth : ∀ (m : ℕ) i j, ContDiffOn ℝ m (fun a => h a i j) O) :
    ∃ E : ℝ → Four →L[ℝ] Four, E 0 = ContinuousLinearMap.id ℝ Four ∧
      ∃ ε > (0 : ℝ), Ioo (-ε) ε ⊆ O ∧
        (∀ m : ℕ, ContDiffOn ℝ m E (Ioo (-ε) ε)) ∧
        ∀ a ∈ Ioo (-ε) ε,
          (∃ ν > (0 : ℝ), E a (1,0) = ν • ((1 : ℝ),(0 : Space3))) ∧
          ∀ v w : Four, metricPair (h a) (E a v) (E a w) = minkowski v w := by
  let W₀ : ℝ → Index → Four := fun _ => unit4
  let W₁ (a : ℝ) := vertexGramStep (h a) 0 (W₀ a)
  let W₂ (a : ℝ) := vertexGramStep (h a) 1 (W₁ a)
  let W₃ (a : ℝ) := vertexGramStep (h a) 2 (W₂ a)
  have hW₁₀ : W₁ 0 = unit4 := by simpa only [W₁,W₀,hVac] using vertexGramStep_vacuum 0
  have hW₂₀ : W₂ 0 = unit4 := by simpa only [W₂,hW₁₀,hVac] using vertexGramStep_vacuum 1
  have hW₃₀ : W₃ 0 = unit4 := by simpa only [W₃,hW₂₀,hVac] using vertexGramStep_vacuum 2
  have hKeep₀ (a : ℝ) : W₃ a 0 = W₀ a 0 := by
    simp [W₃,W₂,W₁,vertexGramStep]
  have hKeep₁ (a : ℝ) : W₃ a 1 = W₁ a 1 := by
    simp [W₃,W₂,vertexGramStep]
  have hKeep₂ (a : ℝ) : W₃ a 2 = W₂ a 2 := by
    simp [W₃,vertexGramStep]
  let D (a : ℝ) (i : Index) := vertexSign i * metricPair (h a) (W₃ a i) (W₃ a i)
  have hD₀ (i : Index) : D 0 i = 1 := by
    change vertexSign i * metricPair (h 0) (W₃ 0 i) (W₃ 0 i) = 1
    rw [hVac,hW₃₀,vertexVacuum_basis,ite_eq_left rfl,← pow_two,vertexSign_sq]
  have hWAt (m : ℕ) (a : ℝ) (ha : a ∈ O)
      (hD : ∀ i, D a i ≠ 0) :
      ∀ i, ContDiffAt ℝ m (fun a => W₃ a i) a := by
    have hh (i j : Index) : ContDiffAt ℝ m (fun a => h a i j) a :=
      (hSmooth m i j).contDiffAt (hO.mem_nhds ha)
    have hPivot (i : Index) : metricPair (h a) (W₃ a i) (W₃ a i) ≠ 0 :=
      (mul_ne_zero_iff.mp (hD i)).2
    have hp₀ : metricPair (h a) (W₀ a 0) (W₀ a 0) ≠ 0 := by
      simpa only [hKeep₀ a] using hPivot 0
    have hp₁ : metricPair (h a) (W₁ a 1) (W₁ a 1) ≠ 0 := by
      simpa only [hKeep₁ a] using hPivot 1
    have hp₂ : metricPair (h a) (W₂ a 2) (W₂ a 2) ≠ 0 := by
      simpa only [hKeep₂ a] using hPivot 2
    have h₁ (i : Index) : ContDiffAt ℝ m (fun a => W₁ a i) a :=
      vertexGramStep_contDiffAt (W := W₀) (k := 0) hh (fun _ => contDiffAt_const) hp₀ i
    have h₂ (i : Index) : ContDiffAt ℝ m (fun a => W₂ a i) a :=
      vertexGramStep_contDiffAt (k := 1) hh h₁ hp₁ i
    exact vertexGramStep_contDiffAt (k := 2) hh h₂ hp₂
  have hDAt (m : ℕ) (a : ℝ) (ha : a ∈ O) (hD : ∀ i, D a i ≠ 0)
      (i : Index) : ContDiffAt ℝ m (fun a => D a i) a := by
    have hh (j k : Index) : ContDiffAt ℝ m (fun a => h a j k) a :=
      (hSmooth m j k).contDiffAt (hO.mem_nhds ha)
    exact contDiffAt_const.mul (vertexPair_contDiffAt hh (hWAt m a ha hD i) (hWAt m a ha hD i))
  have hNear : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ i, 0 < D a i := by
    apply eventually_all.mpr
    intro i
    have hc := (hDAt 0 0 hZero (fun j => by rw [hD₀]; exact one_ne_zero) i).continuousAt
    exact continuousAt_const.eventually_lt hc (by rw [hD₀]; exact zero_lt_one)
  have hIn : ∀ᶠ a in 𝓝 (0 : ℝ), a ∈ O := hO.mem_nhds hZero
  have hBoth : ∀ᶠ a in 𝓝 (0 : ℝ), a ∈ O ∧ ∀ i, 0 < D a i := hIn.and hNear
  obtain ⟨ε,hε,hBall⟩ := Metric.eventually_nhds_iff_ball.mp hBoth
  have hInterval (a : ℝ) (ha : a ∈ Ioo (-ε) ε) : a ∈ O ∧ ∀ i, 0 < D a i := by
    refine hBall a ?_
    simpa only [Real.ball_eq_Ioo,zero_sub,zero_add] using ha
  let N (a : ℝ) (i : Index) := (Real.sqrt (D a i))⁻¹ • W₃ a i
  let E (a : ℝ) := vertexFrameOfColumns (N a)
  have hEUnit (a : ℝ) (i : Index) : E a (unit4 i) = N a i :=
    vertexFrameOfColumns_unit (N a) i
  have hE₀ : E 0 = ContinuousLinearMap.id ℝ Four := by
    apply ContinuousLinearMap.ext
    intro v
    rw [linear_expansion (E 0) v]
    simp only [hEUnit, N, hD₀, hW₃₀, Real.sqrt_one, inv_one, one_smul]
    exact unit_expansion v
  refine ⟨E,hE₀,ε,hε,fun a ha => (hInterval a ha).1,?_,?_⟩
  · intro m a ha
    obtain ⟨haO,hD⟩ := hInterval a ha
    have hDne (i : Index) : D a i ≠ 0 := (hD i).ne'
    have hN (i : Index) : ContDiffAt ℝ m (fun a => N a i) a :=
      (((hDAt m a haO hDne i).sqrt (hDne i)).inv (Real.sqrt_pos.mpr (hD i)).ne').smul
        (hWAt m a haO hDne i)
    exact (ContDiffAt.sum fun i _ => contDiffAt_const.smulRight (hN i)).contDiffWithinAt
  · intro a ha
    obtain ⟨haO,hD⟩ := hInterval a ha
    have hPivot (i : Index) : metricPair (h a) (W₃ a i) (W₃ a i) ≠ 0 :=
      (mul_ne_zero_iff.mp (hD i).ne').2
    have hp₀ : metricPair (h a) (W₀ a 0) (W₀ a 0) ≠ 0 := by
      simpa only [hKeep₀ a] using hPivot 0
    have hp₁ : metricPair (h a) (W₁ a 1) (W₁ a 1) ≠ 0 := by
      simpa only [hKeep₁ a] using hPivot 1
    have hp₂ : metricPair (h a) (W₂ a 2) (W₂ a 2) ≠ 0 := by
      simpa only [hKeep₂ a] using hPivot 2
    have hFirst : ∀ i j, i ≤ (0 : Index) → i < j → metricPair (h a) (W₁ a i) (W₁ a j) = 0 :=
      vertexGramStep_orthogonal (k := 0) hp₀ (fun i _ hi _ => (Fin.not_lt_zero i hi).elim)
    have hSecond : ∀ i j, i ≤ (1 : Index) → i < j → metricPair (h a) (W₂ a i) (W₂ a j) = 0 :=
      vertexGramStep_orthogonal (k := 1) hp₁ (fun i j hi hij => hFirst i j (by
        change i.val < 1 at hi
        change i.val ≤ 0
        omega) hij)
    have hThird : ∀ i j, i ≤ (2 : Index) → i < j → metricPair (h a) (W₃ a i) (W₃ a j) = 0 :=
      vertexGramStep_orthogonal (k := 2) hp₂ (fun i j hi hij => hSecond i j (by
        change i.val < 2 at hi
        change i.val ≤ 1
        omega) hij)
    have hBelowLast (i j : Index) (hij : i < j) : i ≤ (2 : Index) := by
      have hij' : i.val < j.val := hij
      have hj := j.isLt
      change i.val ≤ 2
      omega
    have hOrth (i j : Index) (hij : i ≠ j) : metricPair (h a) (W₃ a i) (W₃ a j) = 0 := by
      rcases lt_or_gt_of_ne hij with hij | hji
      · exact hThird i j (hBelowLast i j hij) hij
      · rw [metricPair_comm (hSymm a haO)]
        exact hThird j i (hBelowLast j i hji) hji
    have hPair (i j : Index) : metricPair (h a) (E a (unit4 i)) (E a (unit4 j)) =
        metricPair (assemble 1 1 0) (unit4 i) (unit4 j) := by
      rw [hEUnit,hEUnit,vertexVacuum_basis]
      simp only [N, ← metricBilinear_apply, map_smul, _root_.smul_apply, smul_eq_mul]
      simp only [metricBilinear_apply]
      by_cases hij : i = j
      · subst j
        rw [ite_eq_left rfl]
        let r := Real.sqrt (D a i)
        change r⁻¹ * (r⁻¹ * metricPair (h a) (W₃ a i) (W₃ a i)) = vertexSign i
        have hs : r ^ 2 = D a i := Real.sq_sqrt (hD i).le
        have hrr : vertexSign i * r ^ 2 = metricPair (h a) (W₃ a i) (W₃ a i) := by
          rw [hs]
          change vertexSign i * (vertexSign i * metricPair (h a) (W₃ a i) (W₃ a i)) = _
          rw [← mul_assoc,← pow_two,vertexSign_sq,one_mul]
        rw [← hrr]
        have hr : r ≠ 0 := (Real.sqrt_pos.mpr (hD i)).ne'
        field_simp [hr]
      · rw [ite_eq_right hij,hOrth i j hij,mul_zero,mul_zero]
    refine ⟨⟨(Real.sqrt (D a 0))⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr (hD 0)), ?_⟩, ?_⟩
    · change E a (unit4 0) = _
      rw [hEUnit]
      change (Real.sqrt (D a 0))⁻¹ • W₃ a 0 = _
      rw [hKeep₀]
      rfl
    · intro v w
      exact (vertexPair_eq_of_basis (E a) hPair v w).trans (vertexVacuum_pair v w)

end QG.Scalar.Laboratory
