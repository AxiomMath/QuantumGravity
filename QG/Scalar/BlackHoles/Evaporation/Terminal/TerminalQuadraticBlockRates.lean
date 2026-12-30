import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticBlockDerivatives

/-! A uniform rate for the literal terminal oscillator coefficient. -/

noncomputable section

set_option autoImplicit false

open scoped Classical Matrix.Norms.L2Operator NNReal

namespace QG.Scalar.Evaporation.TerminalQuadraticBlockRates

open ScalarModel hiding axis
open Oscillator Recognition Approximation Witness
open QG.Canonical.CompactModes
open TerminalQuadraticBlockDerivatives TerminalQuadraticDilation TerminalQuadraticGraph
open TerminalQuadraticProduct TerminalSymplecticPath

open private changePath lowerPath from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticFockTransfer
open private clampedMatrix leftBlock rightBlock leftVelocity rightVelocity inverseDilation
  inverseVelocity readBlock_phaseMap matrixMap_eq positionMap phase_norm_le lowerPath_eq
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticBlockDerivatives
open private matrixMap matrixChange_clm from QG.Scalar.Geometry.Normalization.PriorGaussianSqueeze
open private pathTime from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticGraph
open private axis from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticProduct

variable {n : ℕ}

private abbrev PositionMap (n : ℕ) := Coord n →L[ℝ] Coord n
private abbrev PhaseMap (n : ℕ) :=
  TerminalQuadraticGraph.Phase n →L[ℝ] TerminalQuadraticGraph.Phase n

private theorem readBlock_norm_le (row col : Fin n → Fin n ⊕ Fin n)
    (hr : row = Sum.inl ∨ row = Sum.inr) (hc : col = Sum.inl ∨ col = Sum.inr)
    (T : PhaseMap n) : ‖readBlock row col T‖ ≤ ‖T‖ := by
  let M := (phaseMap n).symm T
  have hM : phaseMap n M = T := (phaseMap n).apply_symm_apply T
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
  intro v
  rw [← hM, readBlock_phaseMap]
  obtain ⟨z, hz, hRow⟩ : ∃ z : TerminalQuadraticGraph.Phase n, ‖z‖ = ‖v‖ ∧
      ∀ i : Fin n, (matrixMap (M.submatrix row col) v) i = (phaseMap n M z) (row i) := by
    rcases hc with rfl | rfl
    · let z : TerminalQuadraticGraph.Phase n := WithLp.toLp 2 (Sum.elim (fun i => v i) (fun _ => 0))
      refine ⟨z, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_, fun i => ?_⟩
      · simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, z, Sum.elim_inl,
          Sum.elim_inr, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, add_zero]
      · change Matrix.mulVec (M.submatrix row Sum.inl) v i = Matrix.mulVec M z (row i)
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, z]
    · let z : TerminalQuadraticGraph.Phase n := WithLp.toLp 2 (Sum.elim (fun _ => 0) (fun i => v i))
      refine ⟨z, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_, fun i => ?_⟩
      · simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, z, Sum.elim_inl,
          Sum.elim_inr, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, zero_add]
      · change Matrix.mulVec (M.submatrix row Sum.inr) v i = Matrix.mulVec M z (row i)
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, z]
  calc
    ‖matrixMap (M.submatrix row col) v‖ ≤ ‖phaseMap n M z‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, hRow]
      rcases hr with rfl | rfl
      · exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      · exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ ‖phaseMap n M‖ * ‖v‖ := by
      rw [← hz]
      exact (phaseMap n M).le_opNorm z

private theorem readBlock_diag_one :
    readBlock (n := n) Sum.inl Sum.inl (1 : PhaseMap n) = 1 := by
  rw [← map_one (phaseMap n), readBlock_phaseMap, matrixMap_eq, ← map_one (positionMap n)]
  congr 1
  ext i j
  simp [Matrix.one_apply]

private theorem readBlock_lower_one :
    readBlock (n := n) Sum.inr Sum.inl (1 : PhaseMap n) = 0 := by
  rw [← map_one (phaseMap n), readBlock_phaseMap, matrixMap_eq, ← map_zero (positionMap n)]
  congr 1

private theorem readBlock_upper_one :
    readBlock (n := n) Sum.inl Sum.inr (1 : PhaseMap n) = 0 := by
  rw [← map_one (phaseMap n), readBlock_phaseMap, matrixMap_eq, ← map_zero (positionMap n)]
  congr 1

private theorem inverse_norm_le_two (A : Coord n ≃L[ℝ] Coord n)
    (hA : ‖A.toContinuousLinearMap - 1‖ ≤ (1 / 2 : ℝ)) :
    ‖A.symm.toContinuousLinearMap‖ ≤ 2 := by
  let U := A.toUnit
  have hI : ‖(↑U⁻¹ : PositionMap n) - 1‖ ≤ (1 / 2 : ℝ) * ‖(↑U⁻¹ : PositionMap n)‖ := by
    have heq : ((↑U : PositionMap n) - 1) * (↑U⁻¹ : PositionMap n) =
        1 - (↑U⁻¹ : PositionMap n) := by
      rw [sub_mul, show (↑U : PositionMap n) * (↑U⁻¹ : PositionMap n) = 1 from U.mul_inv, one_mul]
    rw [norm_sub_rev, ← heq]
    exact norm_mul_le_of_le hA le_rfl
  have h := (norm_sub_norm_le (↑U⁻¹ : PositionMap n) 1).trans hI
  have hOne : ‖(1 : PositionMap n)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  change ‖(↑U⁻¹ : PositionMap n)‖ ≤ 2
  linarith only [h, hOne]

private theorem halfTrace_bound (T : PositionMap n) {b : ℝ≥0}
    (hT : ‖T‖ ≤ 3 * (b : ℝ)) : |halfTrace T| ≤ (n : ℝ) * (3 * (b : ℝ)) / 2 :=
  (abs_halfTrace_le T).trans (by gcongr)

private theorem coordinateSum_nonneg (q : Coord n) : 0 ≤ coordinateSum q :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem coordinateSum_le (q : Coord n) : coordinateSum q ≤ Real.sqrt (n : ℝ) * ‖q‖ := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
    (fun _ => (1 : ℝ)) (fun i => |q i|)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq_abs, ← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg q), coordinateSum] using h

private theorem axis_norm (i : Fin n) : ‖axis i‖ = 1 := by
  simp [axis, EuclideanSpace.single, PiLp.norm_single]

private theorem mixedBudget_le (B T : PositionMap n) (hB : ‖B‖ ≤ 1) :
    mixedBudget B T ≤ 2 * (n : ℝ) ^ 2 * ‖T‖ := by
  let N := Real.sqrt (n : ℝ)
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hN2 : N ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hN : N ≤ (n : ℝ) := by
    apply Real.sqrt_le_self_iff.mpr
    cases n with
    | zero => simp
    | succ k => exact Or.inr (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
  have hT (i : Fin n) : coordinateSum (T (axis i)) ≤ N * ‖T‖ := by
    refine (coordinateSum_le _).trans (mul_le_mul_of_nonneg_left ?_ hN0)
    simpa only [axis_norm, mul_one] using T.le_opNorm (axis i)
  have hBi (j : Fin n) : coordinateSum (B (axis j)) ≤ N := by
    have hj : ‖B (axis j)‖ ≤ 1 := by
      exact (by simpa only [axis_norm, mul_one] using B.le_opNorm (axis j) :
        ‖B (axis j)‖ ≤ ‖B‖).trans hB
    exact (coordinateSum_le _).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hj hN0)
  calc
    mixedBudget B T ≤ ∑ i : Fin n, ∑ j : Fin n, |T (axis i) j| * (1 + N) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) (hBi j)) (abs_nonneg _)
    _ = ∑ i : Fin n, coordinateSum (T (axis i)) * (1 + N) := by simp [coordinateSum, Finset.sum_mul]
    _ ≤ ∑ _i : Fin n, (N * ‖T‖) * (1 + N) := by
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hT i) (by positivity)
    _ = (n : ℝ) * (N + N ^ 2) * ‖T‖ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ 2 * (n : ℝ) ^ 2 * ‖T‖ := by
      rw [hN2]
      have h := mul_le_mul_of_nonneg_left (add_le_add_right hN (n : ℝ))
        (by positivity : 0 ≤ (n : ℝ))
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      linarith only [h]

private theorem fourierBudget_le (A : Coord n ≃L[ℝ] Coord n) (B : PositionMap n)
    (hA : ‖A.toContinuousLinearMap‖ ≤ (3 / 2 : ℝ)) (hB : ‖B‖ ≤ 1) :
    fourierBudget A B ≤ 18 * (n : ℝ) ^ 2 := by
  let N := Real.sqrt (n : ℝ)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hN2 : N ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hAi (i : Fin n) : ‖A (axis i)‖ ≤ (3 / 2 : ℝ) := by
    change ‖A.toContinuousLinearMap (axis i)‖ ≤ (3 / 2 : ℝ)
    simpa only [axis_norm, mul_one] using (A.toContinuousLinearMap.le_opNorm (axis i)).trans
      (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have hBi (i : Fin n) : ‖B (A (axis i))‖ ≤ (3 / 2 : ℝ) := by
    refine (B.le_opNorm _).trans ?_
    simpa only [one_mul] using mul_le_mul hB (hAi i) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have h (i : Fin n) :
      (coordinateSum (A (axis i)) + coordinateSum (B (A (axis i)))) ^ 2 ≤ (3 * N) ^ 2 := by
    apply (sq_le_sq₀ (add_nonneg (coordinateSum_nonneg _) (coordinateSum_nonneg _))
      (mul_nonneg (by norm_num) hN)).mpr
    have ha := (coordinateSum_le (A (axis i))).trans (mul_le_mul_of_nonneg_left (hAi i) hN)
    have hb := (coordinateSum_le (B (A (axis i)))).trans (mul_le_mul_of_nonneg_left (hBi i) hN)
    linarith only [ha, hb]
  calc
    fourierBudget A B ≤ 2 * ∑ _i : Fin n, (3 * N) ^ 2 := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by norm_num)
    _ = 18 * (n : ℝ) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, hN2]
      ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {J : (PhaseMap n)ˣ} {J₀ : (E →L[ℝ] E)ˣ}
  {L V : ℝ → E →L[ℝ] TerminalQuadraticGraph.Phase n} {b : ℝ≥0}
  (P : ClassicalPath J J₀ L V b) (hNear : gronwallBound 0 b b 1 < 1)

private theorem clamped_near_half (hSmall : gronwallBound 0 b b 1 ≤ (1 / 2 : ℝ)) (t : ℝ) :
    ‖phaseMap n (clampedMatrix P t) - 1‖ ≤ (1 / 2 : ℝ) := by
  rw [← map_one (phaseMap n), ← map_sub, ← Matrix.cstar_norm_def]
  exact (P.near _ (pathTime t).property).trans
    ((gronwallBound_mono (le_refl 0) (NNReal.coe_nonneg b) (NNReal.coe_nonneg b)
      (pathTime t).property.2).trans hSmall)

private theorem blocks_near_half (hSmall : gronwallBound 0 b b 1 ≤ (1 / 2 : ℝ)) (t : ℝ) :
    ‖(changePath P hNear t).toContinuousLinearMap - 1‖ ≤ (1 / 2 : ℝ) ∧
    ‖leftBlock P t‖ ≤ (1 / 2 : ℝ) ∧ ‖rightBlock P t‖ ≤ (1 / 2 : ℝ) := by
  let F := phaseMap n (clampedMatrix P t)
  have hF := clamped_near_half P hSmall t
  have hA : readBlock Sum.inl Sum.inl F = (changePath P hNear t).toContinuousLinearMap := by
    rw [readBlock_phaseMap, changePath, matrixChange_clm]
    rfl
  have hC : readBlock Sum.inr Sum.inl F = leftBlock P t :=
    readBlock_phaseMap Sum.inr Sum.inl (clampedMatrix P t)
  have hB : readBlock Sum.inl Sum.inr F = rightBlock P t :=
    readBlock_phaseMap Sum.inl Sum.inr (clampedMatrix P t)
  refine ⟨?_, ?_, ?_⟩
  · have h := (readBlock_norm_le Sum.inl Sum.inl (Or.inl rfl) (Or.inl rfl) (F - 1)).trans hF
    rwa [map_sub, readBlock_diag_one, hA] at h
  · have h := (readBlock_norm_le Sum.inr Sum.inl (Or.inr rfl) (Or.inl rfl) (F - 1)).trans hF
    rwa [map_sub, readBlock_lower_one, sub_zero, hC] at h
  · have h := (readBlock_norm_le Sum.inl Sum.inr (Or.inl rfl) (Or.inr rfl) (F - 1)).trans hF
    rwa [map_sub, readBlock_upper_one, sub_zero, hB] at h

/-- An explicit bound for the exact oscillator graph coefficient when the
classical Grönwall majorant is at most one half. -/
def blockRate (n : ℕ) (b : ℝ≥0) : ℝ :=
  (14 * (n : ℝ) + 132 * (n : ℝ) ^ 2) * (b : ℝ)

theorem blockRate_nonneg (n : ℕ) (b : ℝ≥0) : 0 ≤ blockRate n b := by
  unfold blockRate
  positivity

/-- The Grönwall condition can also be expressed directly in terms of the classical bound. -/
theorem gronwallBound_le_half_iff (b : ℝ≥0) :
    gronwallBound 0 b b 1 ≤ (1 / 2 : ℝ) ↔ (b : ℝ) ≤ Real.log (3 / 2) := by
  have hG : gronwallBound 0 b b 1 = Real.exp (b : ℝ) - 1 := by
    by_cases hb : (b : ℝ) = 0
    · simp [hb, gronwallBound_K0]
    · rw [gronwallBound_of_K_ne_0 hb]
      simp [hb]
  rw [hG, Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3 / 2)]
  constructor <;> intro h <;> linarith only [h]

/-- The classical generator bound pays the literal coefficient at every
time of the closed interval, including both endpoint values. -/
theorem pathGeneratorBudget_le_blockRate
    (hSmall : gronwallBound 0 b b 1 ≤ (1 / 2 : ℝ))
    (hGenerator : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖transportGenerator J (L t) (V t) (frameLeftInverse ↑J J₀ (L t))‖ ≤ b)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    pathGeneratorBudget P hNear t ≤ blockRate n b := by
  obtain ⟨hA1, hC, hB⟩ := blocks_near_half P hNear hSmall t
  let A := changePath P hNear t
  have hId : ‖(1 : PositionMap n)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hA : ‖A.toContinuousLinearMap‖ ≤ (3 / 2 : ℝ) := by
    have h := (norm_sub_norm_le A.toContinuousLinearMap 1).trans hA1
    linarith only [h, hId]
  have hI : ‖inverseDilation P hNear t‖ ≤ 2 := inverse_norm_le_two A hA1
  have hK : ‖lowerPath P t‖ ≤ 1 := by
    rw [lowerPath_eq P hNear]
    exact (norm_mul_le_of_le hC hI).trans_eq (by norm_num)
  have hKneg : ‖-lowerPath P t‖ ≤ 1 := by simpa only [norm_neg] using hK
  have hPhase : ‖phaseMap n (P.matrix t)‖ ≤ (3 / 2 : ℝ) :=
    (phase_norm_le P ht).trans (by linarith only [hSmall])
  have hVelocity : ‖phaseVelocity P t‖ ≤ (3 / 2 : ℝ) * (b : ℝ) := by
    simpa only [phaseVelocity, mul_comm (b : ℝ)] using norm_mul_le_of_le (hGenerator t ht) hPhase
  have hDA : ‖dilationVelocity P t‖ ≤ (3 / 2 : ℝ) * (b : ℝ) :=
    (readBlock_norm_le Sum.inl Sum.inl (Or.inl rfl) (Or.inl rfl) (phaseVelocity P t)).trans hVelocity
  have hDC : ‖leftVelocity P t‖ ≤ (3 / 2 : ℝ) * (b : ℝ) :=
    (readBlock_norm_le Sum.inr Sum.inl (Or.inr rfl) (Or.inl rfl) (phaseVelocity P t)).trans hVelocity
  have hDB : ‖rightVelocity P t‖ ≤ (3 / 2 : ℝ) * (b : ℝ) :=
    (readBlock_norm_le Sum.inl Sum.inr (Or.inl rfl) (Or.inr rfl) (phaseVelocity P t)).trans hVelocity
  have hDI : ‖inverseVelocity P hNear t‖ ≤ 6 * (b : ℝ) := by
    rw [inverseVelocity, norm_neg]
    exact (norm_mul_le_of_le (norm_mul_le_of_le hI hDA) hI).trans_eq (by ring)
  have hDK : ‖lowerVelocity P hNear t‖ ≤ 6 * (b : ℝ) := by
    rw [lowerVelocity]
    exact ((norm_add_le _ _).trans
      (add_le_add (norm_mul_le_of_le hDC hI) (norm_mul_le_of_le hC hDI))).trans_eq (by ring)
  have hDM : ‖upperVelocity P hNear t‖ ≤ 6 * (b : ℝ) := by
    rw [upperVelocity]
    exact ((norm_add_le _ _).trans
      (add_le_add (norm_mul_le_of_le hDI hB) (norm_mul_le_of_le hI hDB))).trans_eq (by ring)
  let T := (dilationVelocity P t).comp (inverseDilation P hNear t)
  have hT : ‖T‖ ≤ 3 * (b : ℝ) :=
    (norm_mul_le_of_le hDA hI).trans_eq (by ring)
  have hMixed := (mixedBudget_le (-lowerPath P t) T hKneg).trans
    (mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ 2 * (n : ℝ) ^ 2))
  have hFourier := fourierBudget_le A (-lowerPath P t) hA hKneg
  change (2 * (n : ℝ)) * ‖lowerVelocity P hNear t‖ +
      (|halfTrace T| + 4 * mixedBudget (-lowerPath P t) T) +
      ‖upperVelocity P hNear t‖ * fourierBudget A (-lowerPath P t) ≤ blockRate n b
  calc
    _ ≤ (2 * (n : ℝ)) * (6 * (b : ℝ)) +
        ((n : ℝ) * (3 * (b : ℝ)) / 2 + 4 * (2 * (n : ℝ) ^ 2 * (3 * (b : ℝ)))) +
        (6 * (b : ℝ)) * (18 * (n : ℝ) ^ 2) := by
      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hDK (by positivity))
          (add_le_add (halfTrace_bound T hT) (mul_le_mul_of_nonneg_left hMixed (by norm_num))))
        (mul_le_mul hDM hFourier (by unfold fourierBudget; positivity) (by positivity))
    _ ≤ blockRate n b := by
      unfold blockRate
      nlinarith only [show 0 ≤ (n : ℝ) * (b : ℝ) by positivity]

private theorem near_of_half {b : ℝ≥0} (hSmall : gronwallBound 0 b b 1 ≤ (1 / 2 : ℝ)) :
    gronwallBound 0 b b 1 < 1 := hSmall.trans_lt (by norm_num)

/-- The two original-number-graph endpoint estimates at any target price
paid by the explicit dimension-dependent classical bound. -/
theorem graphComparison_of_blockRate {c : Constants}
    (x : Realized c) (e : Fin n → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (hSmall : gronwallBound 0 b b 1 ≤ (1 / 2 : ℝ))
    (hGenerator : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖transportGenerator J (L t) (V t) (frameLeftInverse ↑J J₀ (L t))‖ ≤ b)
    {δ : ℝ} (hRate : blockRate n b ≤ δ)
    (v : x.H.E) (G : ℝ) (hv : numberGraph x v G) :
    ‖pathLift x e he ho P (near_of_half hSmall) 1 v - v‖ ≤ δ * G ∧
      ‖(pathLift x e he ho P (near_of_half hSmall) 1).symm v - v‖ ≤ δ * G :=
  graphComparison_of_pathGeneratorBudget P (near_of_half hSmall) x e he ho
    ((blockRate_nonneg n b).trans hRate) hGenerator
    (fun _ ht => (pathGeneratorBudget_le_blockRate P (near_of_half hSmall) hSmall hGenerator
      ⟨ht.1, ht.2.le⟩).trans hRate) v G hv

end QG.Scalar.Evaporation.TerminalQuadraticBlockRates
