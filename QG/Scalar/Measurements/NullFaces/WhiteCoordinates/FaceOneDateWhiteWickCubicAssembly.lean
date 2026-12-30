import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalMarkedKernel

/-! Finite compact products on the three marked Wick slots. -/

noncomputable section

open InnerProductSpace QG.Boson QG.ScalarModel
open scoped Classical InnerProductSpace TensorProduct
open QG.Scalar.Evaporation.TerminalMarkedProjection QG.Scalar.Evaporation.TerminalMarkedKernel
open QG.Scalar.Evaporation.TerminalShiftProjection

namespace QG.Scalar.Laboratory

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

open private insert insert_norm eval_sub eval_insert extendCompletion extendCompletion_coe swap12 swap23 swap12_norm_le swap23_norm_le
  swap12Raw_pure swap23Raw_pure eval_add eval_swap12 eval_swap23 rankOneTensor
  complement_projection_norm_le from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalMarkedProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Algebraic span of two products with both factors in the specified row space. -/
def whiteWickProductPair (S : Submodule ℝ E) : Submodule ℝ (Tensor2 E) :=
  Submodule.span ℝ {T | ∃ x ∈ S, ∃ y ∈ S, T = pure2 x y}

/-- Algebraic span of products with all three factors in the specified row space. -/
def whiteWickProductCubic (S : Submodule ℝ E) : Submodule ℝ (Tensor3 E) :=
  Submodule.span ℝ {T | ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, T = pure3 x y z}

private theorem insert_pure2 (x y z : E) : insert x (pure2 y z) = pure3 x y z := by
  change extendCompletion (TensorProduct.mkL ℝ E (E ⊗[ℝ] E) x) _ = _
  simp only [pure2, pure3, extendCompletion_coe, TensorProduct.mkL_apply_apply]

private theorem insert_product_mem (S : Submodule ℝ E) {x : E} (hx : x ∈ S)
    {T : Tensor2 E} (hT : T ∈ whiteWickProductPair S) : insert x T ∈ whiteWickProductCubic S := by
  change T ∈ (whiteWickProductCubic S).comap (insert x).toLinearMap
  refine (Submodule.span_le.mpr ?_) hT
  rintro _ ⟨y, hy, z, hz, rfl⟩
  change insert x (pure2 y z) ∈ whiteWickProductCubic S
  rw [insert_pure2]
  exact Submodule.subset_span ⟨x, hx, y, hy, z, hz, rfl⟩

private theorem map3_product_mem (S : Submodule ℝ E) (A B C : E →L[ℝ] E)
    (hA : ∀ x ∈ S, A x ∈ S) (hB : ∀ x ∈ S, B x ∈ S) (hC : ∀ x ∈ S, C x ∈ S)
    {T : Tensor3 E} (hT : T ∈ whiteWickProductCubic S) : map3 A B C T ∈ whiteWickProductCubic S := by
  change T ∈ (whiteWickProductCubic S).comap (map3 A B C).toLinearMap
  refine (Submodule.span_le.mpr ?_) hT
  rintro _ ⟨x, hx, y, hy, z, hz, rfl⟩
  change map3 A B C (pure3 x y z) ∈ whiteWickProductCubic S
  rw [map3_pure]
  exact Submodule.subset_span ⟨A x, hA x hx, B y, hB y hy, C z, hC z hz, rfl⟩

private theorem swap12_product_mem (S : Submodule ℝ E) {T : Tensor3 E}
    (hT : T ∈ whiteWickProductCubic S) : swap12 T ∈ whiteWickProductCubic S := by
  change T ∈ (whiteWickProductCubic S).comap swap12.toLinearMap
  refine (Submodule.span_le.mpr ?_) hT
  rintro _ ⟨x, hx, y, hy, z, hz, rfl⟩
  change swap12 (pure3 x y z) ∈ whiteWickProductCubic S
  simp only [swap12, pure3, extendCompletion_coe, swap12Raw_pure]
  exact Submodule.subset_span ⟨y, hy, x, hx, z, hz, rfl⟩

private theorem swap23_product_mem (S : Submodule ℝ E) {T : Tensor3 E}
    (hT : T ∈ whiteWickProductCubic S) : swap23 T ∈ whiteWickProductCubic S := by
  change T ∈ (whiteWickProductCubic S).comap swap23.toLinearMap
  refine (Submodule.span_le.mpr ?_) hT
  rintro _ ⟨x, hx, y, hy, z, hz, rfl⟩
  change swap23 (pure3 x y z) ∈ whiteWickProductCubic S
  simp only [swap23, pure3, extendCompletion_coe, swap23Raw_pure]
  exact Submodule.subset_span ⟨x, hx, z, hz, y, hy, rfl⟩

private def averageSlots : Tensor3 E →L[ℝ] Tensor3 E :=
  let A := swap12 (E := E)
  let B := swap23 (E := E)
  (1 / 6 : ℝ) • (ContinuousLinearMap.id ℝ (Tensor3 E) + A + B + (A ∘L B) +
    (B ∘L A) + (A ∘L B ∘L A))

private theorem averageSlots_eval (T : Tensor3 E) (x y z : E) :
    eval (averageSlots T) x y z = (1/6 : ℝ) *
      (eval T x y z + eval T y x z + eval T x z y + eval T y z x +
        eval T z x y + eval T z y x) := by
  simp only [averageSlots, smul_apply, add_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]
  have hSmul (Y : Tensor3 E) : eval ((1/6 : ℝ) • Y) x y z = (1/6 : ℝ) * eval Y x y z :=
    real_inner_smul_left Y (pure3 x y z) (1/6 : ℝ)
  rw [hSmul]
  simp only [eval_add, eval_swap12, eval_swap23]

private theorem averageSlots_contract (T : Tensor3 E) : ‖averageSlots T‖ ≤ ‖T‖ := by
  have h12 (U : Tensor3 E) : ‖swap12 U‖ ≤ ‖U‖ :=
    (swap12.le_opNorm U).trans (mul_le_of_le_one_left (norm_nonneg _) swap12_norm_le)
  have h23 (U : Tensor3 E) : ‖swap23 U‖ ≤ ‖U‖ :=
    (swap23.le_opNorm U).trans (mul_le_of_le_one_left (norm_nonneg _) swap23_norm_le)
  simp only [averageSlots, smul_apply, add_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]
  have hSix (Z : Tensor3 E) : ‖(1/6 : ℝ) • Z‖ = (1/6 : ℝ) * ‖Z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp
    rw [← real_inner_self_eq_norm_sq,
      real_inner_smul_left Z ((1/6 : ℝ) • Z) (1/6), real_inner_smul_right Z Z (1/6),
      real_inner_self_eq_norm_sq]
    ring
  rw [hSix]
  calc
    _ ≤ (1 / 6 : ℝ) * (‖T‖ + ‖T‖ + ‖T‖ + ‖T‖ + ‖T‖ + ‖T‖) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      calc
        _ ≤ ‖T + swap12 T + swap23 T + swap12 (swap23 T) + swap23 (swap12 T)‖ +
            ‖swap12 (swap23 (swap12 T))‖ := norm_add_le _ _
        _ ≤ (‖T‖ + ‖T‖ + ‖T‖ + ‖T‖ + ‖T‖) + ‖T‖ := by
          apply add_le_add _ ((h12 _).trans ((h23 _).trans (h12 _)))
          apply (norm_add_le _ _).trans (add_le_add _ ((h23 _).trans (h12 _)))
          apply (norm_add_le _ _).trans (add_le_add _ ((h12 _).trans (h23 _)))
          apply (norm_add_le _ _).trans (add_le_add _ (h23 _))
          exact (norm_add_le _ _).trans (add_le_add le_rfl (h12 _))
    _ = _ := by ring

private theorem averageSlots_mem (S : Submodule ℝ E) {T : Tensor3 E}
    (hT : T ∈ whiteWickProductCubic S) : averageSlots T ∈ whiteWickProductCubic S := by
  simp only [averageSlots, smul_apply, add_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]
  have h₁ := swap12_product_mem S hT
  have h₂ := swap23_product_mem S hT
  exact (whiteWickProductCubic S).smul_mem _ (add_mem
    (add_mem (add_mem (add_mem (add_mem hT h₁) h₂) (swap12_product_mem S h₂))
      (swap23_product_mem S h₁)) (swap12_product_mem S (swap23_product_mem S h₁)))

private theorem averageSlots_fixed {T : Tensor3 E}
    (h₁ : ∀ x y z, eval T x y z = eval T y x z)
    (h₂ : ∀ x y z, eval T x y z = eval T x z y) : averageSlots T = T := by
  refine ext_eval fun x y z => ?_
  have hxy := h₁ x y z
  have hxz := h₂ x y z
  have hyz := (h₁ x y z).trans (h₂ y x z)
  have hzx := (h₂ x y z).trans (h₁ x z y)
  have hzy := hzx.trans (h₂ z x y)
  rw [averageSlots_eval, ← hxy, ← hxz, ← hyz, ← hzx, ← hzy]
  ring

private theorem map3_apply_le (A B C : E →L[ℝ] E) (T : Tensor3 E) :
    ‖map3 A B C T‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ * ‖T‖ :=
  ((map3 A B C).le_opNorm T).trans (mul_le_mul_of_nonneg_right (map3_norm_le A B C) (norm_nonneg _))

variable [CompleteSpace E]

private theorem map3_left_sub (A D B C : E →L[ℝ] E) (T : Tensor3 E) :
    map3 A B C T - map3 D B C T = map3 (A - D) B C T := by
  refine ext_eval fun x y z => ?_
  rw [eval_sub]
  simp only [eval_map3, map_sub, sub_apply]
  unfold eval pure3
  rw [TensorProduct.sub_tmul, UniformSpace.Completion.coe_sub]
  exact (inner_sub_right (𝕜 := ℝ) T _ _).symm

private theorem map3_middle_sub (A B D C : E →L[ℝ] E) (T : Tensor3 E) :
    map3 A B C T - map3 A D C T = map3 A (B - D) C T := by
  refine ext_eval fun x y z => ?_
  rw [eval_sub]
  simp only [eval_map3, map_sub, sub_apply]
  unfold eval pure3
  rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub, UniformSpace.Completion.coe_sub]
  exact (inner_sub_right (𝕜 := ℝ) T _ _).symm

private def markedSlots (C : E →L[ℝ] E) : Tensor3 E →L[ℝ] Tensor3 E :=
  let I := ContinuousLinearMap.id ℝ E
  ContinuousLinearMap.id ℝ _ + map3 C I I ∘L swap12 + map3 C C I ∘L swap23 ∘L swap12

omit [CompleteSpace E] in
private theorem markedSlots_mem (S : Submodule ℝ E) (C : E →L[ℝ] E)
    (hC : ∀ x ∈ S, C x ∈ S) {U : Tensor3 E} (hU : U ∈ whiteWickProductCubic S) :
    markedSlots C U ∈ whiteWickProductCubic S := by
  exact add_mem (add_mem hU (map3_product_mem S _ _ _ hC (fun _ h => h) (fun _ h => h)
    (swap12_product_mem S hU))) (map3_product_mem S _ _ _ hC hC (fun _ h => h)
    (swap23_product_mem S (swap12_product_mem S hU)))

private theorem markedSlots_error (C D : E →L[ℝ] E) (T U : Tensor3 E)
    (hC : ‖C‖ ≤ 1) (hD : ‖D‖ ≤ 2) :
    ‖markedSlots C T - markedSlots D U‖ ≤ 4 * ‖C - D‖ * ‖T‖ + 7 * ‖T - U‖ := by
  let I := ContinuousLinearMap.id ℝ E
  have hI : ‖I‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h₁ (Z : Tensor3 E) : ‖swap12 Z‖ ≤ ‖Z‖ :=
    (swap12.le_opNorm Z).trans (mul_le_of_le_one_left (norm_nonneg _) swap12_norm_le)
  have h₂ (Z : Tensor3 E) : ‖swap23 (swap12 Z)‖ ≤ ‖Z‖ :=
    (swap23.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) swap23_norm_le).trans (h₁ Z))
  have hPrice (A B : E →L[ℝ] E) (Z : Tensor3 E) :
      ‖map3 A B I Z‖ ≤ ‖A‖ * ‖B‖ * ‖Z‖ := by
    apply (map3_apply_le A B I Z).trans
    calc
      _ ≤ ‖A‖ * ‖B‖ * 1 * ‖Z‖ := by gcongr
      _ = _ := by simp
  have hDPrice (Z : Tensor3 E) : ‖markedSlots D Z‖ ≤ 7 * ‖Z‖ := by
    change ‖Z + map3 D I I (swap12 Z) + map3 D D I (swap23 (swap12 Z))‖ ≤ _
    have h : (‖Z‖ + 2 * 1 * ‖Z‖) + 2 * 2 * ‖Z‖ = 7 * ‖Z‖ := by ring
    rw [← h]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
    · calc
        _ ≤ ‖Z‖ + ‖D‖ * ‖I‖ * ‖swap12 Z‖ := by gcongr; exact hPrice _ _ _
        _ ≤ ‖Z‖ + 2 * 1 * ‖Z‖ := by gcongr; exact h₁ Z
    · exact (hPrice _ _ _).trans (show _ ≤ 2 * 2 * ‖Z‖ by gcongr; exact h₂ Z)
  have hEq : markedSlots C T - markedSlots D U =
      (map3 (C-D) I I (swap12 T) + map3 (C-D) C I (swap23 (swap12 T)) +
        map3 D (C-D) I (swap23 (swap12 T))) + markedSlots D (T-U) := by
    rw [← map3_left_sub, ← map3_left_sub, ← map3_middle_sub, map_sub]
    change T + map3 C I I (swap12 T) + map3 C C I (swap23 (swap12 T)) - markedSlots D U = _
    change _ = _ + ((T + map3 D I I (swap12 T) + map3 D D I (swap23 (swap12 T))) - markedSlots D U)
    abel
  rw [hEq]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hDPrice _))
  calc
    _ ≤ (‖map3 (C-D) I I (swap12 T)‖ + ‖map3 (C-D) C I (swap23 (swap12 T))‖) +
        ‖map3 D (C-D) I (swap23 (swap12 T))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (‖C-D‖ * 1 * ‖T‖ + ‖C-D‖ * 1 * ‖T‖) + 2 * ‖C-D‖ * ‖T‖ := by
      refine add_le_add (add_le_add ((hPrice _ _ _).trans ?_) ((hPrice _ _ _).trans ?_))
        ((hPrice _ _ _).trans ?_)
      · gcongr; exact h₁ T
      · gcongr; exact h₂ T
      · gcongr; exact h₂ T
    _ = _ := by ring

omit [CompleteSpace E] in
private theorem insert_sub_row (u w : E) (T : Tensor2 E) :
    insert u T - insert w T = insert (u-w) T := by
  refine ext_eval fun x y z => ?_
  rw [eval_sub]
  simp only [eval_insert, inner_sub_left, sub_mul]

/-- The finite mixed rank-one correction preserves the specified row space.
The original and corrected projections use the same list indices. -/
theorem whiteWickCompactCubic_assemble (K : OneLeg E) {M : ℝ}
    (hM : 0 ≤ M) (hKernel : ∀ x, ‖K.kernel x‖ ≤ M * ‖x‖)
    {ι : Type*} [Fintype ι] (u g w : ι → E) (S : Submodule ℝ E)
    (B : ι → Tensor2 E)
    (hRank : projection u = ∑ i, rankOne ℝ (u i) (u i))
    (hw : ∀ i, w i ∈ S) (hB : ∀ i, B i ∈ whiteWickProductPair S)
    {op budget : ℝ} (hProjection : ProjectionDifferenceBound u g op budget)
    (hSmall : ∑ i, ‖u i - w i‖ * ‖u i‖ ≤ 1) :
    ∃ U ∈ whiteWickProductCubic S,
      (∀ x y z, eval U x y z = eval U y x z) ∧
      (∀ x y z, eval U x y z = eval U x z y) ∧
      ‖markedShift K g - U‖ ≤ 3 * M * budget +
        4 * (∑ i, ‖u i - w i‖ * ‖u i‖) * (∑ i, ‖u i‖ * ‖K.kernel (u i)‖) +
        7 * ∑ i, (‖u i - w i‖ * ‖K.kernel (u i)‖ +
          ‖w i‖ * ‖K.kernel (u i) - B i‖) := by
  let C := complement (projection u)
  let D := complement (∑ i, rankOne ℝ (w i) (u i))
  let F := firstMarked K u u
  let G := ∑ i, insert (w i) (B i)
  let T := markedShift K u
  have hT : T = markedSlots C F := by
    change markedShift K u = marked K (projection u) u u
    refine ext_eval fun x y z => ?_
    rw [eval_markedShift, eval_marked K _ _ _ hRank]
    have hSelf : (projection u).adjoint = projection u :=
      (isSelfAdjoint_starProjection (shiftSpan u)).star_eq
    simp only [complement, map_sub, ContinuousLinearMap.adjoint_id, hSelf]
  have hDmem (x : E) (hx : x ∈ S) : D x ∈ S := by
    change x - (∑ i, rankOne ℝ (w i) (u i)) x ∈ S
    simp only [sum_apply, rankOne_apply]
    exact S.sub_mem hx (S.sum_mem fun i _ => S.smul_mem _ (hw i))
  have hG : G ∈ whiteWickProductCubic S :=
    (whiteWickProductCubic S).sum_mem fun i _ => insert_product_mem S (hw i) (hB i)
  have hC : ‖C‖ ≤ 1 := complement_projection_norm_le u
  have hDiff : ‖C - D‖ ≤ ∑ i, ‖u i - w i‖ * ‖u i‖ := by
    have hEq : C - D = -(∑ i, rankOne ℝ (u i - w i) (u i)) := by
      apply ContinuousLinearMap.ext
      intro x
      simp only [C, D, complement, hRank, sub_apply,
        ContinuousLinearMap.id_apply, neg_apply, sum_apply,
        rankOne_apply, smul_sub, Finset.sum_sub_distrib]
      abel
    rw [hEq, norm_neg]
    exact (norm_sum_le _ _).trans (by simp only [norm_rankOne]; exact le_rfl)
  have hD : ‖D‖ ≤ 2 := by
    calc
      _ = ‖C - (C-D)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖C‖ + ‖C-D‖ := norm_sub_le _ _
      _ ≤ _ := by linarith only [hC, hDiff.trans hSmall]
  have hF : ‖F‖ ≤ ∑ i, ‖u i‖ * ‖K.kernel (u i)‖ := by
    simpa only [F, firstMarked, rankOneTensor, insert_norm] using
      norm_sum_le Finset.univ (fun i => insert (u i) (K.kernel (u i)))
  have hFG : ‖F-G‖ ≤ ∑ i, (‖u i-w i‖ * ‖K.kernel (u i)‖ +
        ‖w i‖ * ‖K.kernel (u i) - B i‖) := by
    simp only [F, firstMarked, rankOneTensor, G, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [show insert (u i) (K.kernel (u i)) - insert (w i) (B i) =
        insert (u i - w i) (K.kernel (u i)) + insert (w i) (K.kernel (u i) - B i) by
      rw [← insert_sub_row, map_sub]; abel]
    simpa only [insert_norm] using norm_add_le (insert (u i-w i) (K.kernel (u i)))
      (insert (w i) (K.kernel (u i) - B i))
  let U := averageSlots (markedSlots D G)
  refine ⟨U, averageSlots_mem S (markedSlots_mem S D hDmem hG), ?_, ?_, ?_⟩
  · intro x y z
    change eval (averageSlots _) x y z = eval (averageSlots _) y x z
    rw [averageSlots_eval, averageSlots_eval]
    ring
  · intro x y z
    change eval (averageSlots _) x y z = eval (averageSlots _) x z y
    rw [averageSlots_eval, averageSlots_eval]
    ring
  have hFix : averageSlots T = T := by
    apply averageSlots_fixed
    · intro x y z
      change eval (markedShift K u) x y z = eval (markedShift K u) y x z
      rw [eval_markedShift, eval_markedShift]
      exact congrArg₂ (· - ·) (K.swap₁ _ _ _) (K.swap₁ _ _ _)
    · intro x y z
      change eval (markedShift K u) x y z = eval (markedShift K u) x z y
      rw [eval_markedShift, eval_markedShift]
      exact congrArg₂ (· - ·) (K.swap₂ _ _ _) (K.swap₂ _ _ _)
  have hLocal : ‖T-U‖ ≤ 4 * ‖C-D‖ * ‖F‖ + 7 * ‖F-G‖ := by
    calc
      _ = ‖averageSlots (T - markedSlots D G)‖ := by rw [map_sub, hFix]
      _ ≤ ‖T - markedSlots D G‖ := averageSlots_contract _
      _ ≤ _ := by rw [hT]; exact markedSlots_error C D F G hC hD
  calc
    _ ≤ ‖markedShift K g - T‖ + ‖T - U‖ := by
      have hEq : markedShift K g - U = (markedShift K g - T) + (T - U) := by abel
      rw [hEq]
      exact norm_add_le _ _
    _ ≤ _ := by
      rw [add_assoc]
      apply add_le_add (markedShift_sub_le K u g hProjection hM hKernel) (hLocal.trans ?_)
      gcongr

end QG.Scalar.Laboratory
