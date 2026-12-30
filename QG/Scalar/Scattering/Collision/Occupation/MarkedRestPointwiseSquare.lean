import QG.Scalar.Scattering.Collision.Occupation.MarkedRestPermutation
import QG.Scalar.Scattering.Collision.Occupation.MarkedRestColumn

/-! The exact squared marked column at each small positive total. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

/-- The recursively defined occupation fibre at count three is exactly the
separate last-leg coarea chart at each total momentum. -/
theorem lintegral_occupationFibreMeasure_one (P : Four) {F : Shell 3 → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ q, F q ∂occupationFibreMeasure 1 P) =
      ∫⁻ k in threeBodySoftDomain P, ∫⁻ u : Angle,
        ENNReal.ofReal (legMeasure k) * F (markedTripleAtTotal P k u) ∂phaseTwo := by
  rw [lintegral_occupationFibreMeasure 1 P hF]
  unfold occupationFibreIntegral
  simp only [occupationLegMeasure]
  have htest : Measurable (fun k : Space3 => occupationFibreIntegral 0 (P - nullVec k)
      (fun p => F (Fin.snoc p k))) := by
    exact measurable_occupationFibreIntegral_param 0 (Q := fun k => P - nullVec k)
      (by unfold nullVec; fun_prop) <| hF.comp
        ((measurable_shell_snoc 2).comp (measurable_snd.prodMk measurable_fst))
  rw [lintegral_withDensity_eq_lintegral_mul _ measurable_occupationLegWeight htest,
    ← lintegral_indicator (measurableSet_threeBodySoftDomain P)]
  apply lintegral_congr
  intro k
  simp only [occupationFibreIntegral]
  by_cases hk : k ∈ threeBodySoftDomain P
  · have hP : P - nullVec k ∈ futureCone := hk
    simp only [Pi.mul_apply, indicator_of_mem hk, ite_eq_left hP]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    apply lintegral_congr
    intro u
    congr 1
    funext i
    fin_cases i <;> rfl
  · have hP : P - nullVec k ∉ futureCone := hk
    simp only [Pi.mul_apply, indicator_of_notMem hk, ite_eq_right hP, mul_zero]

private theorem markedRestEntrySquare_eq (A : CollisionData) (c : Constants)
    {P : Four} (hP : P ∈ futureCone) (i : Hel) (j : Spins 3) :
    markedRestEntrySquare A c i j P =
      ∫⁻ u : Angle, ∫⁻ q, ENNReal.ofReal (‖marked A c true (boostedRestPair P u) q ![sc, Sum.inl i] j -
        marked A c false (boostedRestPair P u) q ![sc, Sum.inl i] j‖^2)
        ∂occupationFibreMeasure 1 P ∂phaseTwo := by
  let F (z : Shell 2 × Shell 3) := ENNReal.ofReal
    (‖marked A c true z.1 z.2 ![sc, Sum.inl i] j -
        marked A c false z.1 z.2 ![sc, Sum.inl i] j‖^2)
  have hF : Measurable F := (((measurable_marked A c true _ _).sub
    (measurable_marked A c false _ _)).norm.pow_const 2).ennreal_ofReal
  change restFibreWeight 1 P * (∫⁻ uv : Angle × RestShapes 1,
    F (markedRestPairTripleMap (P, uv)) ∂phaseTwo.prod (restShapeVolume 1)) = _
  have hG : Measurable (fun uv : Angle × RestShapes 1 => F (markedRestPairTripleMap (P, uv))) :=
    (hF.comp measurable_markedRestPairTripleMap).comp measurable_prodMk_left
  rw [lintegral_prod _ hG.aemeasurable, ← lintegral_const_mul' _ _ (restFibreWeight_ne_top 1 P)]
  refine lintegral_congr fun u => ?_
  exact (lintegral_occupationFibreMeasure_restShape 1 hP
    (hF.comp (measurable_prodMk_left (x := boostedRestPair P u)))).symm

private theorem lintegral_addedMarkSlot_last (A : CollisionData) (c : Constants)
    (P : Four) (i : Spins 2) (j : Spins 3) :
    (∫⁻ u : Angle, ∫⁻ q, ENNReal.ofReal
      (‖addedMarkSlot A c (boostedRestPair P u) q 2 i j‖^2)
      ∂occupationFibreMeasure 1 P ∂phaseTwo) = addedMarkComponentSquare A c P i j := by
  unfold addedMarkComponentSquare
  refine lintegral_congr fun u => ?_
  have hF : Measurable (fun q : Shell 3 =>
      ENNReal.ofReal (‖addedMarkSlot A c (boostedRestPair P u) q 2 i j‖^2)) :=
    ((measurable_addedMarkSlot A c 2 i j).comp
      (measurable_prodMk_left (x := boostedRestPair P u))).norm.pow_const 2 |>.ennreal_ofReal
  rw [lintegral_occupationFibreMeasure_one P hF]
  refine lintegral_congr fun k => lintegral_congr fun v => ?_
  rw [ENNReal.ofReal_mul (show 0 ≤ legMeasure k by unfold legMeasure; positivity)]

private theorem lintegral_addedMarkSlot_perm (A : CollisionData) (c : Constants)
    {P : Four} (hP : P ∈ futureCone) (a : Fin 3) (i : Spins 2) (j : Spins 3) :
    (∫⁻ u : Angle, ∫⁻ q, ENNReal.ofReal
      (‖addedMarkSlot A c (boostedRestPair P u) q a i j‖^2)
      ∂occupationFibreMeasure 1 P ∂phaseTwo) =
      addedMarkComponentSquare A c P i (j ∘ markedOutputPermutation a) := by
  rw [← lintegral_addedMarkSlot_last]
  refine lintegral_congr fun u => ?_
  let σ := markedOutputPermutation a
  let F (q : Shell 3) := ENNReal.ofReal
    (‖addedMarkSlot A c (boostedRestPair P u) q 2 i (j ∘ σ)‖^2)
  have hf : Measurable F := ((measurable_addedMarkSlot A c 2 i (j ∘ σ)).comp
    (measurable_prodMk_left (x := boostedRestPair P u))).norm.pow_const 2 |>.ennreal_ofReal
  calc
    _ = ∫⁻ q, F (q ∘ σ) ∂occupationFibreMeasure 1 P := by
      refine lintegral_congr fun q => ?_
      have he := addedMarkSlot_output_permute A c (boostedRestPair P u) q σ 2 i j
      have hσ : σ 2 = a := markedOutputPermutation_two a
      rw [hσ] at he
      exact congrArg (fun z : ℂ => ENNReal.ofReal (‖z‖^2)) he.symm
    _ = _ := lintegral_occupationFibreMeasure_comp_perm (n := 1) hP σ hf

private theorem ennreal_marked_norm_sq_le (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (i : Spins 2) (j : Spins 3) :
    ENNReal.ofReal (‖marked A c true p q i j - marked A c false p q i j‖^2) ≤
      3 * ∑ a : Fin 3, ENNReal.ofReal (‖addedMarkSlot A c p q a i j‖^2) := by
  rw [marked_true_sub_false_eq_sum_addedMarkSlot]
  let f (a : Fin 3) := addedMarkSlot A c p q a i j
  have h := (sq_le_sq₀ (norm_nonneg (∑ a, f a))
    (Finset.sum_nonneg fun a _ => norm_nonneg (f a))).mpr (norm_sum_le Finset.univ f)
  have hs : ‖∑ a, f a‖^2 ≤ 3 * ∑ a, ‖f a‖^2 := by
    simp only [Fin.sum_univ_three] at h ⊢
    nlinarith only [h, sq_nonneg (‖f 0‖ - ‖f 1‖), sq_nonneg (‖f 0‖ - ‖f 2‖),
      sq_nonneg (‖f 1‖ - ‖f 2‖)]
  simpa only [f, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)] using ENNReal.ofReal_le_ofReal hs

/-- The physical (m^2)-weighted squared norm of each spin entry has the
sharp coarea bound on every small future timelike total. -/
theorem exists_markedRestEntrySquare_bound (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ b : ℕ, ∀ (A : CollisionData) (P : Four),
      A.Rs ≤ 1/2 → P ∈ futureCone → c.vertex * invariantMass P < 1 →
      ∀ (i : Hel) (j : Spins 3), markedRestEntrySquare A c i j P ≤
        9 * addedMarkSquareBound (C * invariantMass P^3 *
          (1 + Real.log (1/(c.vertex * invariantMass P)))^b) (c.vertex * invariantMass P) := by
  obtain ⟨C, hC, b, hb⟩ := exists_addedMarkComponentSquare_bound c
  refine ⟨C, hC, b, ?_⟩
  intro A P hA hP hz i j
  let : IsFiniteMeasure (occupationFibreMeasure 1 P) := ⟨by
    rw [← lintegral_one, lintegral_occupationFibreMeasure_restShape 1 hP
      (measurable_const (a := (1 : ℝ≥0∞))), lintegral_one]
    exact ENNReal.mul_lt_top (restFibreWeight_ne_top 1 P).lt_top (measure_lt_top _ _)⟩
  let f (a : Fin 3) (z : Angle × Shell 3) := ENNReal.ofReal
    (‖addedMarkSlot A c (boostedRestPair P z.1) z.2 a ![sc, Sum.inl i] j‖^2)
  have hf (a : Fin 3) : Measurable (f a) := by
    have hp : Measurable (boostedRestPair P) :=
      (show Measurable (Function.uncurry boostedRestPair) from measurable_boostedRestPair).of_uncurry_left
    exact (((measurable_addedMarkSlot A c a _ _).comp
      ((hp.comp measurable_fst).prodMk measurable_snd)).norm.pow_const 2).ennreal_ofReal
  rw [markedRestEntrySquare_eq A c hP]
  calc
    _ ≤ ∫⁻ u : Angle, ∫⁻ q, 3 * ∑ a, f a (u, q) ∂occupationFibreMeasure 1 P ∂phaseTwo :=
      lintegral_mono fun u => lintegral_mono fun q => ennreal_marked_norm_sq_le A c _ _ _ _
    _ = 3 * ∑ a, ∫⁻ u : Angle, ∫⁻ q, f a (u, q) ∂occupationFibreMeasure 1 P ∂phaseTwo := by
      simp_rw [lintegral_const_mul' 3 _ (by finiteness)]
      have he (u : Angle) : (∫⁻ q, ∑ a, f a (u, q) ∂occupationFibreMeasure 1 P) =
          ∑ a, ∫⁻ q, f a (u, q) ∂occupationFibreMeasure 1 P :=
        lintegral_finsetSum _ (fun a _ => (hf a).comp (measurable_prodMk_left (x := u)))
      simp_rw [he]
      rw [lintegral_finsetSum _ (fun a _ => (hf a).lintegral_prod_right')]
    _ ≤ 3 * ∑ _a : Fin 3, addedMarkSquareBound (C * invariantMass P^3 *
          (1 + Real.log (1/(c.vertex * invariantMass P)))^b) (c.vertex * invariantMass P) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro a _
      rw [show (∫⁻ u : Angle, ∫⁻ q, f a (u, q) ∂occupationFibreMeasure 1 P ∂phaseTwo) =
        addedMarkComponentSquare A c P ![sc, Sum.inl i] (j ∘ markedOutputPermutation a)
        from lintegral_addedMarkSlot_perm A c hP a _ _]
      exact hb A P _ _ hA hP hz
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc]
      norm_num

end QG.Scalar.Scattering
