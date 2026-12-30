import QG.Scalar.BlackHoles.Records.Memory.Entropy
import QG.Scalar.BlackHoles.Records.Memory.Algebra

noncomputable section
open scoped Classical InnerProductSpace ENNReal

namespace QG.Scalar.Records
open QG.ScalarModel QG.Witness QG.Recognition

variable {H K L : Hilbert}

/-- The coefficient vector of a left-leg vector in a joint vector. -/
def schmidtSlice (J : Split H K L) (v : L.E) (x : H.E) : K.E :=
  (pairWith (swapLegs J) x).adjoint v

private theorem schmidt_left_outer (J : Split H K L) (x y : H.E) :
    J.left.pull (outer x y) = (pairWith (swapLegs J) x).comp (pairWith (swapLegs J) y).adjoint :=
  right_outer (swapLegs J) x y

theorem schmidtSlice_inner (J : Split H K L) (v : L.E) (x y : H.E) :
    ⟪schmidtSlice J v x, schmidtSlice J v y⟫_ℂ = ev v (J.left.pull (outer x y)) := by
  rw [ev, schmidt_left_outer, ContinuousLinearMap.comp_apply]
  exact ContinuousLinearMap.adjoint_inner_left (pairWith (swapLegs J) x)
    (schmidtSlice J v y) v

private theorem schmidt_sum_left {ι : Type} [Fintype ι] (J : Split H K L)
    (a : OrthonormalBasis ι ℂ H.E) : (∑ i, J.left.pull (outer (a i) (a i))) = 1 := by
  have he : (∑ i, outer (a i) (a i)) = (1 : Op H) := by
    apply ContinuousLinearMap.ext
    intro x
    simpa only [sum_apply, outer, InnerProductSpace.rankOne_apply, one_apply_eq_self] using
      a.sum_repr' x
  rw [← map_sum, he, J.left.total]

theorem schmidtSlice_reconstruct {ι : Type} [Fintype ι] (J : Split H K L)
    (a : OrthonormalBasis ι ℂ H.E) (v : L.E) :
    v = ∑ i, J.pair (a i) (schmidtSlice J v (a i)) := by
  calc
    _ = (∑ i, J.left.pull (outer (a i) (a i))) v := by
      rw [schmidt_sum_left, one_apply_eq_self]
    _ = _ := by
      simp only [sum_apply, schmidt_left_outer, ContinuousLinearMap.comp_apply]
      rfl

theorem schmidtSlice_read {ι : Type} [Fintype ι] (J : Split H K L)
    (a : OrthonormalBasis ι ℂ H.E) (v : L.E) (T : Op K) :
    ev v (J.right.pull T) = ∑ i, ev (schmidtSlice J v (a i)) T := by
  unfold ev
  calc
    _ = ⟪v, J.right.pull T ((∑ i, J.left.pull (outer (a i) (a i))) v)⟫_ℂ := by
      rw [schmidt_sum_left, one_apply_eq_self]
    _ = _ := by
      rw [sum_apply, map_sum, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [schmidt_left_outer, ContinuousLinearMap.comp_apply]
      change ⟪v, J.right.pull T (J.pair (a i) (schmidtSlice J v (a i)))⟫_ℂ = _
      rw [J.second]
      exact (ContinuousLinearMap.adjoint_inner_left (pairWith (swapLegs J) (a i))
        (T (schmidtSlice J v (a i))) v).symm

/-- A spectral basis of the left marginal gives a finite expansion with orthogonal right slices. -/
theorem pure_schmidt [FiniteDimensional ℂ H.E] (J : Split H K L)
    {ρ : State L} {a : State H} {b : State K} (hρ : Pure ρ)
    (ha : Reduced J.left.pull ρ a) (hb : Reduced J.right.pull ρ b) :
    ∃ (v : L.E) (e : OrthonormalBasis (Fin (Module.finrank ℂ H.E)) ℂ H.E)
      (p : Fin (Module.finrank ℂ H.E) → ℝ),
      ‖v‖ = 1 ∧ (∀ T : Op L, ρ.read T = ev v T) ∧
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      (∀ T : Op H, a.read T = ∑ i, (p i : ℂ) * ⟪e i, T (e i)⟫_ℂ) ∧
      (∀ i j, i ≠ j → ⟪schmidtSlice J v (e i), schmidtSlice J v (e j)⟫_ℂ = 0) ∧
      (∀ i, ‖schmidtSlice J v (e i)‖ ^ 2 = p i) ∧
      (∀ T : Op K, b.read T = ∑ i, ev (schmidtSlice J v (e i)) T) := by
  obtain ⟨v, hv, hvread⟩ := hρ
  obtain ⟨e, p, hp, hpm, hpr⟩ := finiteSpectral a
  refine ⟨v, e, p, hv, hvread, hp, hpm, hpr, ?_, ?_, ?_⟩
  · intro i j hij
    rw [schmidtSlice_inner, ← hvread, ← ha, hpr]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [outer, InnerProductSpace.inner_right_rankOne_apply]
    by_cases hk : k = i
    · subst k
      rw [e.inner_eq_zero (Ne.symm hij), mul_zero, mul_zero]
    · rw [e.inner_eq_zero hk, zero_mul, mul_zero]
  · intro i
    rw [← basisProb_of_read a e p hpr i, basisProb, ha, hvread, ← schmidtSlice_inner,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re]
  · intro T
    rw [hb, hvread, schmidtSlice_read J e v T]

private def orthogonalPadding {n : ℕ} (w : Fin n → K.E) (j : ℕ) : K.E :=
  if h : j < n then w ⟨j, h⟩ else 0

private theorem orthogonalPadding_hasSum {n : ℕ} (w : Fin n → K.E)
    {V : Type} [AddCommMonoid V] [TopologicalSpace V] (f : K.E → V) (hf : f 0 = 0) :
    HasSum (fun j => f (orthogonalPadding w j)) (∑ i, f (w i)) := by
  apply (Fin.val_injective.hasSum_iff (fun j hj => ?_)).mp
  · refine (hasSum_fintype _).congr_fun fun i => ?_
    simp only [Function.comp_apply, orthogonalPadding, dite_eq_left i.isLt, Fin.eta]
  · have hj' : ¬ j < n := fun h => hj ⟨⟨j, h⟩, rfl⟩
    simp only [orthogonalPadding, dite_eq_right hj', hf]

/-- A finite orthogonal square presentation gives a lower bound for the entropy supremum. -/
theorem entropy_lower_of_orthogonal_squares {n : ℕ} (b : State K) (w : Fin n → K.E)
    (hw : ∀ i j, i ≠ j → ⟪w i, w j⟫_ℂ = 0)
    (hm : (∑ i, ‖w i‖ ^ 2) = 1) (hr : ∀ T : Op K, b.read T = ∑ i, ev (w i) T) :
    ENNReal.ofReal (∑ i, entropyWeight (‖w i‖ ^ 2)) ≤ vonNeumann b := by
  let r : State K := ⟨orthogonalPadding w, by
    rw [← hm]
    exact orthogonalPadding_hasSum w (fun x => ‖x‖ ^ 2) (by simp)⟩
  have hd : Diagonalizes b r := by
    refine ⟨fun T => ?_, fun i j hij => ?_⟩
    · rw [hr T]
      exact (orthogonalPadding_hasSum w (fun x => ev x T) (by simp [ev])).tsum_eq.symm
    · change ⟪orthogonalPadding w i, orthogonalPadding w j⟫_ℂ = 0
      by_cases hi : i < n <;> by_cases hj : j < n
      · have hne : (⟨i, hi⟩ : Fin n) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Fin.val h)
        simp only [orthogonalPadding, dite_eq_left hi, dite_eq_left hj, hw _ _ hne]
      · simp [orthogonalPadding, hj]
      · simp [orthogonalPadding, hi]
      · simp [orthogonalPadding, hi]
  have hn (i : Fin n) : 0 ≤ entropyWeight (‖w i‖ ^ 2) := by
    have hle : ‖w i‖ ^ 2 ≤ 1 := by
      rw [← hm]
      exact Finset.single_le_sum (fun j _ => sq_nonneg ‖w j‖) (Finset.mem_univ i)
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (sq_nonneg _))
      (Real.log_nonpos (sq_nonneg _) hle)
  have hsum : (∑' i, ENNReal.ofReal (entropyWeight (wt r i))) =
      ENNReal.ofReal (∑ i, entropyWeight (‖w i‖ ^ 2)) := by
    exact (orthogonalPadding_hasSum w
      (fun x => ENNReal.ofReal (entropyWeight (‖x‖ ^ 2))) (by simp [entropyWeight])).tsum_eq.trans
      (ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i)).symm
  rw [← hsum]
  exact le_iSup (fun s : {s // Diagonalizes b s} =>
    ∑' i, ENNReal.ofReal (entropyWeight (wt s.val i))) ⟨r, hd⟩

theorem pure_vonNeumann_le_right [FiniteDimensional ℂ H.E] (J : Split H K L)
    {ρ : State L} {a : State H} {b : State K} (hρ : Pure ρ)
    (ha : Reduced J.left.pull ρ a) (hb : Reduced J.right.pull ρ b) :
    vonNeumann a ≤ vonNeumann b := by
  obtain ⟨v, e, p, _, _, hp, hpm, hpr, hw, hnorm, hread⟩ := pure_schmidt J hρ ha hb
  rw [(entropy_spectral a e p hp hpm hpr).2.2]
  let w (i : Fin (Module.finrank ℂ H.E)) := schmidtSlice J v (e i)
  have hm : (∑ i, ‖w i‖ ^ 2) = 1 := (Finset.sum_congr rfl fun i _ => hnorm i).trans hpm
  have h := entropy_lower_of_orthogonal_squares b w hw hm hread
  have he : (∑ i, entropyWeight (‖w i‖ ^ 2)) = ∑ i, entropyWeight (p i) :=
    Finset.sum_congr rfl fun i _ => congrArg entropyWeight (hnorm i)
  rwa [he] at h

theorem pure_vonNeumann_eq [FiniteDimensional ℂ H.E] [FiniteDimensional ℂ K.E]
    (J : Split H K L) {ρ : State L} {a : State H} {b : State K} (hρ : Pure ρ)
    (ha : Reduced J.left.pull ρ a) (hb : Reduced J.right.pull ρ b) :
    vonNeumann a = vonNeumann b :=
  le_antisymm (pure_vonNeumann_le_right J hρ ha hb)
    (pure_vonNeumann_le_right (swapLegs J) hρ hb ha)

theorem pure_entropy_eq [FiniteDimensional ℂ H.E] [FiniteDimensional ℂ K.E]
    (J : Split H K L) {ρ : State L} {a : State H} {b : State K} (hρ : Pure ρ)
    (ha : Reduced J.left.pull ρ a) (hb : Reduced J.right.pull ρ b) :
    entropy a = entropy b :=
  congrArg ENNReal.toReal (pure_vonNeumann_eq J hρ ha hb)

end QG.Scalar.Records
