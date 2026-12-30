import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictEffectSlices

/-! Conditional source variance through the operator on the original mixer entries. -/

noncomputable section

open MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Microscopic.PhysicalStrictEffectBudget

open QG.Scalar.Evaporation.ScalarBypass (Body mix)
open QG.Scalar.Evaporation.ScalarBodyEffect (block centered_norm_sq_le test_block)
open QG.Scalar.Evaporation.ScalarBlockVariance (Address atom test test_continuous trace_atom
  centered_test_mean centered_test_sq_le)
open QG.Scalar.Evaporation.ScalarContactMoments (centered entry_centered)
open private mix_eq mix_continuous variance_with_cross single_inner from QG.Scalar.BlackHoles.Evaporation.Observations.ScalarBodyEffect
open private entry_integral from QG.Scalar.BlackHoles.Evaporation.Observations.ScalarBypass

variable {n : ℕ} {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The measured outgoing column produced by a single mixer entry. -/
def coefficient (T : Body n E →L[ℂ] H) (v : Body n E) (p : Address n) : H :=
  T (PiLp.single 2 p.1 (v p.2))

/-- The induced operator from the Euclidean space of mixer entries to the
placed output. Its coefficients contain both the exact prefix and suffix. -/
def synthesis (T : Body n E →L[ℂ] H) (v : Body n E) :
    EuclideanSpace ℂ (Address n) →L[ℂ] H :=
  ∑ p : Address n, (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Address n => ℂ) p).smulRight (coefficient T v p)

private theorem synthesis_apply (T : Body n E →L[ℂ] H) (v : Body n E)
    (x : EuclideanSpace ℂ (Address n)) :
    synthesis T v x = ∑ p : Address n, x p • coefficient T v p := by
  simp only [synthesis, sum_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply]

theorem synthesis_single (T : Body n E →L[ℂ] H) (v : Body n E) (p : Address n) :
    synthesis T v (EuclideanSpace.single p 1) = coefficient T v p := by
  rw [synthesis_apply]
  simp only [PiLp.single_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Reading the actual unitary entries gives the original suffix applied
to the mixed grouped input. -/
theorem synthesis_mixer (T : Body n E →L[ℂ] H) (v : Body n E) (u : LevelMixer n) :
    synthesis T v (WithLp.toLp 2 fun p : Address n => u.val p.1 p.2) = T (mix u v) := by
  rw [synthesis_apply, mix_eq]
  simp only [Fintype.sum_prod_type, map_sum, map_smul, coefficient]

private theorem synthesis_eq_sum (T : Body n E →L[ℂ] H) (v : Body n E)
    (x : EuclideanSpace ℂ (Address n)) :
    synthesis T v x = T (∑ p : Address n, x p • PiLp.single 2 p.1 (v p.2)) := by
  rw [synthesis_apply, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold coefficient
  rw [map_smul]

private theorem mixer_entry_sum_apply (v : Body n E)
    (x : EuclideanSpace ℂ (Address n)) (k : Fin n) :
    (∑ p : Address n, x p • PiLp.single 2 p.1 (v p.2) : Body n E) k =
      ∑ l : Fin n, x (k, l) • v l := by
  let read := PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin n => E) k
  change read _ = _
  rw [map_sum, Fintype.sum_prod_type]
  simp only [read, map_smul, PiLp.proj_apply]
  refine (Finset.sum_eq_single k (fun i _ h => ?_) (fun h => False.elim (h (Finset.mem_univ k)))).trans ?_
  · simp [h]
  · simp

/-- A bound on the operator synthesizing each row of the grouped prefix
gives the corresponding bound on the full entry operator. -/
theorem synthesis_norm_le_of_rows (T : Body n E →L[ℂ] H) (v : Body n E) {K : ℝ} (hK : 0 ≤ K)
    (hrow : ∀ y : EuclideanSpace ℂ (Fin n), ‖∑ l, y l • v l‖ ≤ K * ‖y‖) :
    ‖synthesis T v‖ ≤ ‖T‖ * K := by
  refine ContinuousLinearMap.opNorm_le_bound (synthesis T v) (mul_nonneg (norm_nonneg T) hK) ?_
  intro x
  let w : Body n E := ∑ p : Address n, x p • PiLp.single 2 p.1 (v p.2)
  let y (k : Fin n) : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun l => x (k, l)
  have hrow' (k : Fin n) : ‖w k‖ ≤ K * ‖y k‖ := by
    rw [show w k = ∑ l, x (k, l) • v l from mixer_entry_sum_apply v x k]
    exact hrow (y k)
  have hnorm : ‖w‖ ≤ K * ‖x‖ := by
    have hx : (∑ k, ‖y k‖ ^ 2) = ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2 (fun _ : Address n => ℂ) x, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun k _ => PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => ℂ) (y k)
    have hw : ‖w‖ ^ 2 ≤ (K * ‖x‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => E) w]
      calc
        _ ≤ ∑ k, (K * ‖y k‖) ^ 2 :=
          Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hrow' k) 2
        _ = _ := by simp_rw [mul_pow, ← Finset.mul_sum]; rw [hx]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))
      (by decide : (2 : ℕ) ≠ 0)).mp hw
  rw [synthesis_eq_sum]
  change ‖T w‖ ≤ _
  exact (T.le_opNorm w).trans
    ((mul_le_mul_of_nonneg_left hnorm (norm_nonneg T)).trans_eq (by ring))

private theorem norm_repeat_le {I : Type*} [Fintype I] [Subsingleton I]
    (y : EuclideanSpace ℂ (Fin n)) :
    ‖(WithLp.toLp 2 (fun p : I × Fin n => y p.2) : EuclideanSpace ℂ (I × Fin n))‖ ≤ ‖y‖ := by
  have hcard : (Fintype.card I : ℝ) ≤ 1 := by
    exact_mod_cast Fintype.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton I)
  have hsq :
      ‖(WithLp.toLp 2 (fun p : I × Fin n => y p.2) : EuclideanSpace ℂ (I × Fin n))‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : I × Fin n => ℂ), Fintype.sum_prod_type]
    change (∑ _ : I, ∑ a : Fin n, ‖y a‖ ^ 2) ≤ _
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← PiLp.norm_sq_eq_of_L2]
    exact mul_le_of_le_one_left (sq_nonneg _) hcard
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp hsq

variable [CompleteSpace H]

private theorem sum_inner_sq (S : EuclideanSpace ℂ (Address n) →L[ℂ] H) (w : H) :
    (∑ p : Address n, ‖⟪w, S (EuclideanSpace.single p 1)⟫_ℂ‖ ^ 2) = ‖S.adjoint w‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro p _
  rw [← S.adjoint_inner_left, EuclideanSpace.inner_single_right]
  simp

omit [CompleteSpace H] in
/-- The squared coefficient sum is dimension times the one-copy mean
energy of the mixed active output. -/
theorem integral_active_norm_sq (T : Body n E →L[ℂ] H) (v : Body n E) :
    (∫ u, ‖T (mix u v)‖ ^ 2 ∂levelMixerHaar n) =
      (∑ p : Address n, ‖coefficient T v p‖ ^ 2) / (n : ℝ) := by
  let X (u : LevelMixer n) := T (mix u v)
  have he (u : LevelMixer n) :
      X u = ∑ p : Address n, u.val p.1 p.2 • coefficient T v p := by
    change T (mix u v) = _
    rw [← synthesis_mixer, synthesis_apply]
  have hentry (i j : Fin n) : Continuous (fun u : LevelMixer n => u.val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  let term (p q : Address n) (u : LevelMixer n) :=
    u.val q.1 q.2 * conj (u.val p.1 p.2) *
      ⟪coefficient T v p, coefficient T v q⟫_ℂ
  have hterm (p q : Address n) : Integrable (term p q) (levelMixerHaar n) :=
    (((hentry q.1 q.2).mul (continuous_star.comp (hentry p.1 p.2))).mul
      continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hinner (u : LevelMixer n) : ⟪X u, X u⟫_ℂ = ∑ p, ∑ q, term p q u := by
    rw [he]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      dsimp only [term]
      exact (mul_assoc _ _ _).symm
  have hint : Integrable (fun u => ⟪X u, X u⟫_ℂ) (levelMixerHaar n) :=
    ((T.continuous.comp (mix_continuous v)).inner (T.continuous.comp (mix_continuous v))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hcov := fun p q : Address n => entry_integral (n := n) q.1 q.2 p.1 p.2
  calc
    _ = RCLike.re (∫ u, ⟪X u, X u⟫_ℂ ∂levelMixerHaar n) := by
      rw [← integral_re hint]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun u => ?_
      change ‖X u‖ ^ 2 = (⟪X u, X u⟫_ℂ).re
      rw [inner_self_eq_norm_sq_to_K]
      change ‖X u‖ ^ 2 = ((‖X u‖ : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    _ = _ := by
      simp_rw [hinner]
      rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ (fun q _ => hterm p q))]
      have hmean (p q : Address n) :
          (∫ u, term p q u ∂levelMixerHaar n) =
            if q = p then ((n : ℂ)⁻¹) * ⟪coefficient T v p, coefficient T v p⟫_ℂ else 0 := by
        unfold term
        rw [integral_mul_const, hcov]
        simp only [← Prod.ext_iff]
        split_ifs with h
        · subst q
          rfl
        · rw [zero_mul]
      rw [show (∑ p : Address n, ∫ u, ∑ q : Address n, term p q u ∂levelMixerHaar n) =
        ∑ p : Address n, (n : ℂ)⁻¹ * ⟪coefficient T v p, coefficient T v p⟫_ℂ from by
          apply Finset.sum_congr rfl
          intro p _
          rw [integral_finsetSum _ (fun q _ => hterm p q)]
          simp [hmean]]
      rw [← Finset.mul_sum]
      change ((n : ℂ)⁻¹ * ∑ p : Address n, ⟪coefficient T v p, coefficient T v p⟫_ℂ).re = _
      have hself (p : Address n) : ⟪coefficient T v p, coefficient T v p⟫_ℂ =
          ((‖coefficient T v p‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
        rfl
      simp_rw [hself]
      rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, Complex.ofReal_re, div_eq_mul_inv, mul_comm]

/-- The bypass interference uses the adjoint of the same entry operator.
In particular, the numerator does not use the raw grouped input norm. -/
theorem interference_moment (T : Body n E →L[ℂ] H) (v : Body n E)
    (B : H →L[ℂ] H) (b : H) :
    (∫ u, ⟪b, B (T (mix u v))⟫_ℂ ∂levelMixerHaar n) = 0 ∧
    (∫ u, ‖⟪b, B (T (mix u v))⟫_ℂ‖ ^ 2 ∂levelMixerHaar n) =
      ‖(synthesis T v).adjoint (B.adjoint b)‖ ^ 2 / (n : ℝ) := by
  let C : QG.Scalar.Evaporation.ScalarContactMoments.Mat n := Matrix.of fun i j => ⟪b, B (coefficient T v (i, j))⟫_ℂ
  have he (u : LevelMixer n) : ⟪b, B (T (mix u v))⟫_ℂ = QG.Scalar.Evaporation.ScalarBypass.linear C u := by
    rw [← synthesis_mixer, synthesis_apply]
    simp only [map_sum, map_smul, inner_sum, inner_smul_right, Fintype.sum_prod_type,
      QG.Scalar.Evaporation.ScalarBypass.linear, C, Matrix.of_apply, mul_comm]
  simp_rw [he]
  refine ⟨QG.Scalar.Evaporation.ScalarBypass.integral_linear C, ?_⟩
  rw [QG.Scalar.Evaporation.ScalarBypass.integral_linear_sq]
  congr 1
  simpa only [Fintype.sum_prod_type, C, Matrix.of_apply, ← B.adjoint_inner_left, synthesis_single] using
    sum_inner_sq (synthesis T v) (B.adjoint b)

variable [CompleteSpace E]

omit [CompleteSpace E] in
private theorem quadratic_variance_blocks (hn : 2 ≤ n)
    (D : Body n E →L[ℂ] Body n E) (v : Body n E) :
    let q (u : LevelMixer n) := ⟪mix u v, D (mix u v)⟫_ℂ
    (∫ u, ‖q u - ∫ w, q w ∂levelMixerHaar n‖ ^ 2 ∂levelMixerHaar n) ≤
      (∑ p : Address n, ‖block D v p‖ ^ 2) / ((n : ℝ) ^ 2 - 1) := by
  let F := block D v
  let g := test (fun p => centered (F p))
  let c := ∑ p : Address n, (Matrix.trace (F p) / (n : ℂ)) * Matrix.trace (atom p)
  have hg (u : LevelMixer n) : g u = test F u - c := by
    simp only [g, c, test, entry_centered, Finset.sum_sub_distrib]
  have hmean : (∫ u, test F u ∂levelMixerHaar n) = c := by
    have hzero := centered_test_mean F
    change (∫ u, g u ∂levelMixerHaar n) = 0 at hzero
    simp_rw [hg] at hzero
    rw [integral_sub ((test_continuous F).integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_const _), integral_const] at hzero
    simpa [probReal_univ] using sub_eq_zero.mp hzero
  simp only [← test_block D v]
  change (∫ u, ‖test F u - ∫ w, test F w ∂levelMixerHaar n‖ ^ 2 ∂levelMixerHaar n) ≤ _
  rw [hmean]
  simp_rw [← hg]
  refine (centered_test_sq_le hn F).trans (div_le_div_of_nonneg_right ?_ ?_)
  · exact Finset.sum_le_sum fun p _ => centered_norm_sq_le (by omega) (F p)
  · have htwo : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

private theorem block_cost_le (T : Body n E →L[ℂ] H) (v : Body n E) (B : H →L[ℂ] H) :
    (∑ p : Address n, ‖block (T.adjoint.comp (B.comp T)) v p‖ ^ 2) ≤
      ‖synthesis T v‖ ^ 2 * ‖B‖ ^ 2 * ∑ p : Address n, ‖coefficient T v p‖ ^ 2 := by
  let S := synthesis T v
  let cost (p q : Address n) := ‖⟪coefficient T v p, B (coefficient T v q)⟫_ℂ‖ ^ 2
  have hb (p : Address n) (i j : Fin n) :
      block (T.adjoint.comp (B.comp T)) v p i j =
        ⟪coefficient T v (i, p.1), B (coefficient T v (j, p.2))⟫_ℂ := by
    change ⟪v p.1, (T.adjoint (B (coefficient T v (j, p.2)))) i⟫_ℂ = _
    rw [← single_inner, T.adjoint_inner_right]
    rfl
  have hs (q : Address n) : (∑ p : Address n, cost p q) = ‖S.adjoint (B (coefficient T v q))‖ ^ 2 := by
    rw [← sum_inner_sq]
    apply Finset.sum_congr rfl
    intro p _
    change ‖⟪coefficient T v p, B (coefficient T v q)⟫_ℂ‖ ^ 2 =
      ‖⟪B (coefficient T v q), synthesis T v (EuclideanSpace.single p 1)⟫_ℂ‖ ^ 2
    rw [synthesis_single, ← inner_conj_symm (B (coefficient T v q)) (coefficient T v p),
      RCLike.norm_conj]
  calc
    _ = ∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin n, ∑ j : Fin n, cost (i, a) (j, b) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
      · simp only [Real.rpow_two, hb, cost]
      · exact Finset.sum_nonneg fun i _ =>
          Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _
    _ = ∑ a : Fin n, ∑ i : Fin n, ∑ b : Fin n, ∑ j : Fin n, cost (i, a) (j, b) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ j : Fin n, cost (i, a) (j, b) :=
      Finset.sum_comm
    _ = ∑ p : Address n, ∑ q : Address n, cost p q := by
      simp only [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ q : Address n, ‖S.adjoint (B (coefficient T v q))‖ ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => hs q
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ => ?_
      have hb := (S.adjoint.le_opNorm (B (coefficient T v q))).trans
        (mul_le_mul_of_nonneg_left (B.le_opNorm (coefficient T v q)) (norm_nonneg _))
      rw [LinearIsometryEquiv.norm_map] at hb
      exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by simp only [S]; ring)

/-- The quadratic term pays the energy of the actual mixed column and
the induced operator norm on mixer entries. -/
theorem quadratic_variance (hn : 2 ≤ n) (T : Body n E →L[ℂ] H)
    (v : Body n E) (B : H →L[ℂ] H) :
    let q (u : LevelMixer n) := ⟪T (mix u v), B (T (mix u v))⟫_ℂ
    (∫ u, ‖q u - ∫ w, q w ∂levelMixerHaar n‖ ^ 2 ∂levelMixerHaar n) ≤
      ‖synthesis T v‖ ^ 2 * ‖B‖ ^ 2 * (∑ p : Address n, ‖coefficient T v p‖ ^ 2) /
        ((n : ℝ) ^ 2 - 1) := by
  intro q
  have hq (u : LevelMixer n) : q u =
      ⟪mix u v, (T.adjoint.comp (B.comp T)) (mix u v)⟫_ℂ :=
    (T.adjoint_inner_right _ _).symm
  simp_rw [hq]
  refine (quadratic_variance_blocks hn _ v).trans (div_le_div_of_nonneg_right (block_cost_le T v B) ?_)
  have htwo : (2 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

private theorem adjoint_norm_sq_le (S : EuclideanSpace ℂ (Address n) →L[ℂ] H)
    (B : H →L[ℂ] H) (b : H) :
    ‖S.adjoint (B.adjoint b)‖ ^ 2 ≤ ‖S‖ ^ 2 * ‖B‖ ^ 2 * ‖b‖ ^ 2 := by
  have h := (S.adjoint.le_opNorm (B.adjoint b)).trans
    (mul_le_mul_of_nonneg_left (B.adjoint.le_opNorm b) (norm_nonneg _))
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by ring)

/-- Both interference terms retain the bypass, using the same coefficient
operator as the quadratic term. -/
theorem affine_variance (hn : 2 ≤ n) (T : Body n E →L[ℂ] H) (v : Body n E)
    (B : H →L[ℂ] H) (b : H) :
    let f (u : LevelMixer n) := ⟪b + T (mix u v), B (b + T (mix u v))⟫_ℂ
    (∫ u, ‖f u - ∫ w, f w ∂levelMixerHaar n‖ ^ 2 ∂levelMixerHaar n) ≤
      3 * (‖synthesis T v‖ ^ 2 * ‖B‖ ^ 2 * (∑ p : Address n, ‖coefficient T v p‖ ^ 2) /
        ((n : ℝ) ^ 2 - 1) + 2 * ‖synthesis T v‖ ^ 2 * ‖B‖ ^ 2 * ‖b‖ ^ 2 / (n : ℝ)) := by
  let X (u : LevelMixer n) := T (mix u v)
  let q (u : LevelMixer n) := ⟪X u, B (X u)⟫_ℂ
  let l (u : LevelMixer n) := ⟪b, B (X u)⟫_ℂ
  let r (u : LevelMixer n) := ⟪b, B.adjoint (X u)⟫_ℂ
  let c := ⟪b, B b⟫_ℂ
  intro f
  have hf (u : LevelMixer n) : f u = q u + c + l u + conj (r u) := by
    have hr : ⟪X u, B b⟫_ℂ = conj (r u) := by
      change ⟪X u, B b⟫_ℂ = conj ⟪b, B.adjoint (X u)⟫_ℂ
      rw [B.adjoint_inner_right, inner_conj_symm]
    change ⟪b + X u, B (b + X u)⟫_ℂ = _
    simp only [map_add, inner_add_left, inner_add_right, hr]
    change c + conj (r u) + (l u + q u) = _
    abel
  have hX : Continuous X := T.continuous.comp (mix_continuous v)
  have hqc : Continuous q := hX.inner (B.continuous.comp hX)
  have hlc : Continuous l := continuous_const.inner (B.continuous.comp hX)
  have hrc : Continuous r := continuous_const.inner (B.adjoint.continuous.comp hX)
  have hl := interference_moment T v B b
  have hr := interference_moment T v B.adjoint b
  rw [funext hf]
  refine (variance_with_cross q l r c hqc hlc hrc hl.1 hr.1).trans ?_
  change 3 * ((∫ u, ‖q u - ∫ w, q w ∂levelMixerHaar n‖ ^ 2 ∂levelMixerHaar n) +
    (∫ u, ‖l u‖ ^ 2 ∂levelMixerHaar n) + (∫ u, ‖r u‖ ^ 2 ∂levelMixerHaar n)) ≤ _
  rw [show (∫ u, ‖l u‖ ^ 2 ∂levelMixerHaar n) = _ from hl.2,
    show (∫ u, ‖r u‖ ^ 2 ∂levelMixerHaar n) = _ from hr.2]
  have hL := div_le_div_of_nonneg_right (adjoint_norm_sq_le (synthesis T v) B b) (Nat.cast_nonneg n)
  have hR := div_le_div_of_nonneg_right (adjoint_norm_sq_le (synthesis T v) B.adjoint b)
    (Nat.cast_nonneg n)
  rw [ContinuousLinearMap.adjoint.norm_map] at hR
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (quadratic_variance hn T v B) hL) hR)
    (by norm_num : 0 ≤ (3 : ℝ))).trans_eq (by ring)

section Product

open QG.Scalar.Evaporation.ScalarProductVariance (average slice)
open private average_continuous average_update_self centered_sq_eq eq_const_of_fixed
  slice_average_le variance variance_eq from QG.Scalar.BlackHoles.Evaporation.Observations.ScalarProductVariance

variable {Level : Type*} [Fintype Level] {dim : Level → ℕ}

private theorem slice_continuous {f : MixerTuple dim → ℝ} (hf : Continuous f) (i : Level) :
    Continuous (slice f i) :=
  average_continuous i ((hf.sub (average_continuous i hf)).pow 2)

private theorem variance_le_sum_integral_of_fixed {f : MixerTuple dim → ℝ}
    (S : Finset Level) (hf : Continuous f)
    (hfixed : ∀ i ∉ S, ∀ z u, f (Function.update z i u) = f z) :
    variance f ≤ ∑ i ∈ S, ∫ z, slice f i z ∂mixerTupleHaar dim := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have h : ∀ i z u, f (Function.update z i u) = f z := fun i => hfixed i (by simp)
    let z₀ : MixerTuple dim := fun _ => 1
    rw [show f = fun _ => f z₀ from funext fun z => eq_const_of_fixed h z z₀]
    simp [variance, probReal_univ]
  | @insert j S hj ih =>
    rw [variance_eq j hf, Finset.sum_insert hj, add_comm]
    apply add_le_add_right
    have hfix : ∀ i ∉ S, ∀ z u, QG.Scalar.Evaporation.ScalarProductVariance.average j f (Function.update z i u) = QG.Scalar.Evaporation.ScalarProductVariance.average j f z := by
      intro i hi z u
      by_cases hij : i = j
      · subst i
        exact average_update_self j f z u
      · have hi' : i ∉ insert j S := by simp [hi, hij]
        unfold QG.Scalar.Evaporation.ScalarProductVariance.average
        apply integral_congr_ae
        refine Filter.Eventually.of_forall fun v => ?_
        change f (Function.update (Function.update z i u) j v) = f (Function.update z j v)
        rw [Function.update_comm hij, hfixed i hi' _ _]
    refine (ih (average_continuous j hf) hfix).trans (Finset.sum_le_sum fun i hi => ?_)
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    have hg : Continuous (slice f i) := slice_continuous hf i
    have hi₁ : Integrable (slice (QG.Scalar.Evaporation.ScalarProductVariance.average j f) i) (mixerTupleHaar dim) :=
      (slice_continuous (average_continuous j hf) i).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hi₂ : Integrable (QG.Scalar.Evaporation.ScalarProductVariance.average j (slice f i)) (mixerTupleHaar dim) :=
      (average_continuous j hg).integrable_of_hasCompactSupport (.of_compactSpace _)
    exact (integral_mono hi₁ hi₂ (slice_average_le hij hf)).trans_eq
      (mixerTupleHaar_integral_update hg j).symm

/-- The product Haar variance pays the integrated conditional variances.
This lets the source energies be averaged with their actual path weights. -/
theorem integral_centered_sq_le_integral_slices {f : MixerTuple dim → ℝ} (hf : Continuous f) :
    (∫ z, (f z - ∫ u, f u ∂mixerTupleHaar dim) ^ 2 ∂mixerTupleHaar dim) ≤
      ∑ i, ∫ z, slice f i z ∂mixerTupleHaar dim := by
  rw [centered_sq_eq hf]
  exact variance_le_sum_integral_of_fixed Finset.univ hf (by simp)

end Product

end QG.Scalar.Microscopic.PhysicalStrictEffectBudget

namespace QG.Scalar.Microscopic.PhysicalStrictInstalledMenu.FrontierClock

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH.IdleLaw (terminalMeasure)
open PhysicalStrictOmission (HistoryAt weight)
open QG.Scalar.Evaporation.ClockFiniteColumns (BodyDim)
open QG.Scalar.Evaporation.ClockEntangledMean (GridWord gridContact)
open QG.Scalar.Evaporation.ScalarBlockVariance (Address)
open QG.Scalar.Evaporation.ScalarBypass (Body mix)
open PhysicalStrictEffectBudget (coefficient synthesis)
open StrictMixerPath
open QG.Scalar.Evaporation.ScalarProductVariance (slice average)
open private average_continuous from QG.Scalar.BlackHoles.Evaporation.Observations.ScalarProductVariance
open private mix_continuous from QG.Scalar.BlackHoles.Evaporation.Observations.ScalarBodyEffect

variable {s : IdleLaw.Setting} {d : Mesh s} {D : Allocation d}
  {J : Finset ℕ} {frame : Measure Mat3} {fibre : QG.Scalar.Evaporation.ClockTest → Hilbert}
  (P : FrontierClock D J frame fibre) (F : Barrier) (j : QG.Scalar.Evaporation.ClockTest) (r : J)

local notation "Dim" => BodyDim d (J := J)
local notation "Output" => Lp (Hilbert.E (fibre j)) 2 (terminalMeasure frame)

/-- The exact operator on the redrawn mixer's entries for this routed
source. All other source mixers are frozen. -/
def effectEntryOperator (z : MixerTuple Dim) : EuclideanSpace ℂ (Address (Dim r)) →L[ℂ] Output :=
  synthesis (P.effectSuffix F j r z) (P.effectActive F j r z)

/-- The affine entry representation has the original placed retained read. -/
theorem retained_eq_entryOperator (z : MixerTuple Dim) (u : LevelMixer (Dim r)) :
    P.retained F j (Function.update z r u) =
      P.effectBypass F j r z +
        P.effectEntryOperator F j r z (WithLp.toLp 2 fun p : Address (Dim r) => u.val p.1 p.2) := by
  rw [effectEntryOperator, PhysicalStrictEffectBudget.synthesis_mixer]
  have h := (P.effectSlice F j r z).column_eq u
  rw [show (fun a b : J => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq J)
    from Subsingleton.elim _ _] at h
  exact h

/-- The active Haar energy at fixed complement, in terms of the norm of
each actual outgoing entry column. -/
def effectActiveEnergy (z : MixerTuple Dim) : ℝ :=
  (∑ p : Address (Dim r),
    ‖coefficient (P.effectSuffix F j r z) (P.effectActive F j r z) p‖ ^ 2) / (Dim r : ℝ)

private theorem active_column_eq (z : MixerTuple Dim) (u : LevelMixer (Dim r)) :
    P.effectSuffix F j r z (mix u (P.effectActive F j r z)) =
      P.retained F j (Function.update z r u) - P.effectBypass F j r z := by
  rw [P.retained_eq_entryOperator F j r z u,
    effectEntryOperator, PhysicalStrictEffectBudget.synthesis_mixer]
  abel

/-- Accepted histories using the redrawn source. -/
def effectVisits (q : QG.Scalar.Evaporation.ClockTest) (t : J) (i : HistoryAt P.family t) : Prop :=
  P.accept q i.val.val ∧ r ∈ (P.path q t i).sources

/-- Accepted histories bypassing the redrawn source. -/
def effectBypasses (q : QG.Scalar.Evaporation.ClockTest) (t : J) (i : HistoryAt P.family t) : Prop :=
  P.accept q i.val.val ∧ r ∉ (P.path q t i).sources

private def visitColumn (z : MixerTuple Dim) : Output :=
  P.place j (QG.Scalar.Evaporation.ClockFiniteColumns.column D F P.path
    (QG.Scalar.Evaporation.ClockOmittedHistories.included P.sections (P.effectVisits r)) j z)

private theorem visitColumn_continuous : Continuous (P.visitColumn F j r) :=
  (P.place j).continuous.comp (QG.Scalar.Evaporation.ClockFiniteColumns.column_continuous D F P.path _ j)

private theorem bypass_update (z : MixerTuple Dim) (u : LevelMixer (Dim r)) :
    P.effectBypass F j r (Function.update z r u) = P.effectBypass F j r z := by
  let e := QG.Scalar.Evaporation.ClockOmittedHistories.included P.sections (P.effectBypasses r)
  change P.place j (QG.Scalar.Evaporation.ClockFiniteColumns.column D F P.path e j (Function.update z r u)) =
    P.place j (QG.Scalar.Evaporation.ClockFiniteColumns.column D F P.path e j z)
  congr 1
  apply PiLp.ext
  intro t
  simp only [QG.Scalar.Evaporation.ClockFiniteColumns.column, PiLp.toLp_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : r ∈ (P.path j t i).sources
  · simp [QG.Scalar.Evaporation.ClockEntangledMean.column, e, QG.Scalar.Evaporation.ClockOmittedHistories.included, effectBypasses, h]
  · rw [QG.Scalar.Evaporation.ClockEntangledMean.column, QG.Scalar.Evaporation.ClockEntangledMean.column,
      amplitude_update_of_not_mem_sources _ _ h]

private theorem retained_sub_bypass (z : MixerTuple Dim) :
    P.retained F j z - P.effectBypass F j r z = P.visitColumn F j r z := by
  let e := QG.Scalar.Evaporation.ClockOmittedHistories.included P.sections (P.effectBypasses r)
  change P.place j (QG.Scalar.Evaporation.ClockFiniteColumns.column D F P.path P.retainedSections j z) -
    P.place j (QG.Scalar.Evaporation.ClockFiniteColumns.column D F P.path e j z) = _
  rw [← map_sub, QG.Scalar.Evaporation.ClockFiniteColumns.column_sub]
  have h : (fun q t i a => P.retainedSections q t i a - e q t i a) =
      QG.Scalar.Evaporation.ClockOmittedHistories.included P.sections (P.effectVisits r) := by
    funext q t i a
    change (if P.accept q i.val.val then P.sections q t i a else 0) -
      (if P.effectBypasses r q t i then P.sections q t i a else 0) =
        if P.effectVisits r q t i then P.sections q t i a else 0
    by_cases ha : P.accept q i.val.val <;> by_cases hr : r ∈ (P.path q t i).sources <;>
      simp [ha, hr, effectVisits, effectBypasses]
  rw [h]
  rfl

private theorem active_eq_visiting (z : MixerTuple Dim) (u : LevelMixer (Dim r)) :
    P.effectSuffix F j r z (mix u (P.effectActive F j r z)) =
      P.visitColumn F j r (Function.update z r u) := by
  rw [P.active_column_eq F j r z u, ← P.bypass_update F j r z u, P.retained_sub_bypass F j r]

/-- Averaging the conditional active energy recovers the original routed
numerical weights restricted to retained visitors. -/
theorem integral_effectActiveEnergy :
    (∫ z, P.effectActiveEnergy F j r z ∂mixerTupleHaar Dim) =
      P.sectionCost F j (P.effectVisits r j) := by
  simp_rw [effectActiveEnergy, ← PhysicalStrictEffectBudget.integral_active_norm_sq,
    P.active_eq_visiting F j r]
  have hnorm : Continuous (fun z => ‖P.visitColumn F j r z‖ ^ 2) :=
    (P.visitColumn_continuous F j r).norm.pow 2
  have hredraw := mixerTupleHaar_integral_update hnorm r
  rw [show (fun a b : J => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq J)
    from Subsingleton.elim _ _] at hredraw
  rw [← hredraw]
  change (∫ z, ‖P.place j (QG.Scalar.Evaporation.ClockFiniteColumns.column D F P.path
    (QG.Scalar.Evaporation.ClockOmittedHistories.included P.sections (P.effectVisits r)) j z)‖ ^ 2 ∂mixerTupleHaar Dim) = _
  simp_rw [(P.place j).norm_map]
  rw [QG.Scalar.Evaporation.ClockFiniteColumns.integral_norm_sq D F P.path _ P.path_injective j]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
  have hw : (numericalWeight (gridContact D F) (P.path j t i)).re = weight D F i.val.val :=
    congrArg (weight D F) (PhysicalStrictOmission.pathAt_history i)
  by_cases h : P.effectVisits r j t i <;> simp [QG.Scalar.Evaporation.ClockOmittedHistories.included, hw, h]

private theorem effectActiveEnergy_continuous : Continuous (P.effectActiveEnergy F j r) := by
  have h : P.effectActiveEnergy F j r =
      QG.Scalar.Evaporation.ScalarProductVariance.average r (fun z => ‖P.visitColumn F j r z‖ ^ 2) := by
    funext z
    rw [effectActiveEnergy, ← PhysicalStrictEffectBudget.integral_active_norm_sq]
    unfold QG.Scalar.Evaporation.ScalarProductVariance.average
    rw [show (fun a b : J => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq J)
      from Subsingleton.elim _ _]
    simp_rw [P.active_eq_visiting F j r]
  rw [h]
  exact average_continuous r ((P.visitColumn_continuous F j r).norm.pow 2)

private theorem effectBypass_continuous : Continuous (P.effectBypass F j r) :=
  (P.place j).continuous.comp (QG.Scalar.Evaporation.ClockFiniteColumns.column_continuous D F P.path
    (QG.Scalar.Evaporation.ClockOmittedHistories.included P.sections (P.effectBypasses r)) j)

/-- Conditional real effect variance using the actual coefficient
operator, conditional active energy and the original bypass. -/
theorem retained_effect_slice_le (B : Output →L[ℂ] Output) (hn : 2 ≤ Dim r)
    (z : MixerTuple Dim) :
    slice (fun z => (⟪P.retained F j z, B (P.retained F j z)⟫_ℂ).re) r z ≤
      3 * (‖P.effectEntryOperator F j r z‖ ^ 2 * ‖B‖ ^ 2 *
        ((Dim r : ℝ) * P.effectActiveEnergy F j r z) / ((Dim r : ℝ) ^ 2 - 1) +
        2 * ‖P.effectEntryOperator F j r z‖ ^ 2 * ‖B‖ ^ 2 *
          ‖P.effectBypass F j r z‖ ^ 2 / (Dim r : ℝ)) := by
  let T := P.effectSuffix F j r z
  let v := P.effectActive F j r z
  let b := P.effectBypass F j r z
  let X (u : LevelMixer (Dim r)) := b + T (mix u v)
  let f (u : LevelMixer (Dim r)) := ⟪X u, B (X u)⟫_ℂ
  have hX : Continuous X := continuous_const.add (T.continuous.comp (mix_continuous v))
  have hf : Continuous f := hX.inner (B.continuous.comp hX)
  have hi : Integrable f (levelMixerHaar (Dim r)) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hreal : (∫ u, (f u).re ∂levelMixerHaar (Dim r)) =
      (∫ u, f u ∂levelMixerHaar (Dim r)).re := integral_re hi
  have hs : slice (fun z => (⟪P.retained F j z, B (P.retained F j z)⟫_ℂ).re) r z =
      ∫ u, ((f u).re - (∫ w, f w ∂levelMixerHaar (Dim r)).re) ^ 2 ∂levelMixerHaar (Dim r) := by
    unfold slice QG.Scalar.Evaporation.ScalarProductVariance.average
    simp only [Function.update_idem, (P.effectSlice F j r z).column_eq]
    exact congrArg (fun x : ℝ => ∫ u, ((f u).re - x) ^ 2 ∂levelMixerHaar (Dim r)) hreal
  rw [hs]
  have he : (Dim r : ℝ) * P.effectActiveEnergy F j r z =
      ∑ p : Address (Dim r), ‖coefficient T v p‖ ^ 2 := by
    have hdim : (Dim r : ℝ) ≠ 0 := by exact_mod_cast (show Dim r ≠ 0 by omega)
    change (Dim r : ℝ) * ((∑ p : Address (Dim r), ‖coefficient T v p‖ ^ 2) / (Dim r : ℝ)) = _
    field_simp
  rw [he]
  refine le_trans ?_ (PhysicalStrictEffectBudget.affine_variance hn T v B b)
  apply integral_mono
    ((((Complex.continuous_re.comp hf).sub continuous_const).pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    (((hf.sub continuous_const).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
  intro u
  change ((f u).re - (∫ w, f w ∂levelMixerHaar (Dim r)).re) ^ 2 ≤
    ‖f u - ∫ w, f w ∂levelMixerHaar (Dim r)‖ ^ 2
  rw [← Complex.sub_re, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

private theorem strictPath_finish_le_start {a b : J} (p : StrictMixerPath GridWord a b) :
    b ≤ a := by
  induction p with
  | nil => exact le_rfl
  | snoc _ h _ ih => exact h.le.trans ih

private theorem strictPath_self_eq_nil {a : J} (p : StrictMixerPath GridWord a a) :
    p = .nil := by
  cases p with
  | nil => rfl
  | snoc prior h _ => exact (not_lt_of_ge (strictPath_finish_le_start prior) h).elim

/-- At the entrance the coefficient operator has norm at most the actual
suffix norm. The empty-prefix identity is an isometric inclusion when
that prefix is present. -/
theorem effectEntryOperator_start_norm_le (z : MixerTuple Dim) :
    ‖P.effectEntryOperator F j P.start z‖ ≤ ‖P.effectSuffix F j P.start z‖ := by
  let T := P.effectSuffix F j P.start z
  let I := ↥(P.effectPrefixes j P.start)
  let W := EuclideanSpace ℂ (I × Fin (Dim P.start))
  let v : Body (Dim P.start) W := P.effectActive F j P.start z
  let : Subsingleton I := ⟨fun a b =>
    Subtype.ext ((strictPath_self_eq_nil a.val).trans (strictPath_self_eq_nil b.val).symm)⟩
  have hv (l : Fin (Dim P.start)) (a : I × Fin (Dim P.start)) :
      (v l) a = if l = a.2 then 1 else 0 := by
    change amplitude (gridContact D F) a.1.val z l a.2 = _
    rw [strictPath_self_eq_nil a.1.val]
    simp [StrictMixerPath.amplitude, Matrix.one_apply]
  have hrow (y : EuclideanSpace ℂ (Fin (Dim P.start))) : ‖∑ l, y l • v l‖ ≤ 1 * ‖y‖ := by
    let w : W := ∑ l, y l • v l
    have hw : w = WithLp.toLp 2 (fun a : I × Fin (Dim P.start) => y a.2) := by
      apply PiLp.ext
      intro a
      let read := PiLp.proj (𝕜 := ℂ) 2 (fun _ : I × Fin (Dim P.start) => ℂ) a
      change read (∑ l, y l • v l) = y a.2
      rw [map_sum read]
      simp only [read, map_smul, PiLp.proj_apply, hv, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change ‖w‖ ≤ _
    rw [hw, one_mul]
    exact PhysicalStrictEffectBudget.norm_repeat_le y
  change ‖synthesis T v‖ ≤ ‖T‖
  simpa only [mul_one] using PhysicalStrictEffectBudget.synthesis_norm_le_of_rows T v zero_le_one hrow

private theorem mem_snoc_sources {L : Type*} [Preorder L] {Edge : L → L → Type*}
    {a b c r : L} (p : StrictMixerPath Edge a b) (h : c < b) (edge : Edge b c) :
    r ∈ (p.snoc h edge).sources ↔ r = b ∨ r ∈ p.sources :=
  Finset.mem_insert

private theorem source_mem_of_mem_frontier {a : J} (stop : PhysicalStrictOmission.History a → Prop)
    {p q : PhysicalStrictOmission.History a} {n : ℕ}
    (hq : q ∈ PhysicalStrictOmission.frontier D stop n p) (hr : r ∈ p.2.sources) :
    r ∈ q.2.sources := by
  induction n generalizing p with
  | zero =>
    have h : q = p := Finset.mem_singleton.mp hq
    exact h.symm ▸ hr
  | succ n ih =>
    rcases (PhysicalStrictOmission.mem_frontier_succ D stop n p q).mp hq with
      ⟨_, h⟩ | ⟨_, edge, h⟩
    · exact h.symm ▸ hr
    · exact ih h ((mem_snoc_sources p.2 edge.property.2 _).mpr (Or.inr hr))

private theorem initial_mem_sources_of_mem_histories {a : J}
    (stop : PhysicalStrictOmission.History a → Prop) (n : ℕ)
    (hstop : ¬ PhysicalStrictOmission.stops (d := d) stop ⟨a, .nil⟩)
    {q : PhysicalStrictOmission.History a}
    (hq : q ∈ PhysicalStrictOmission.histories D stop (n + 1)) : a ∈ q.2.sources := by
  rcases (PhysicalStrictOmission.mem_frontier_succ D stop n ⟨a, .nil⟩ q).mp hq with
    ⟨h, _⟩ | ⟨_, edge, h⟩
  · exact (hstop h).elim
  · refine source_mem_of_mem_frontier a stop h ?_
    change a ∈ ((StrictMixerPath.nil : StrictMixerPath GridWord a a).snoc edge.property.2
      (PhysicalStrictOmission.gridWord D edge)).sources
    exact (mem_snoc_sources _ _ _).mpr (Or.inl rfl)

/-- At positive depth, a continuing entrance has no retained bypass.
Every routed history has already used the original departing mixer. -/
theorem effectBypass_start_eq_zero (z : MixerTuple Dim) (hdepth : P.depth ≠ 0)
    (hstop : ¬ PhysicalStrictOmission.stops (d := d) P.stop ⟨P.start, .nil⟩) :
    P.effectBypass F j P.start z = 0 := by
  have hsource (t : J) (i : HistoryAt P.family t) : P.start ∈ (P.path j t i).sources := by
    let q : PhysicalStrictOmission.History P.start := ⟨t, P.path j t i⟩
    have hq : q ∈ P.family := by
      change (⟨t, PhysicalStrictOmission.pathAt i⟩ : PhysicalStrictOmission.History P.start) ∈ P.family
      rw [PhysicalStrictOmission.pathAt_history i]
      exact i.val.property
    cases hn : P.depth with
    | zero => exact (hdepth hn).elim
    | succ n =>
      change q ∈ PhysicalStrictOmission.histories D P.stop P.depth at hq
      rw [hn] at hq
      exact initial_mem_sources_of_mem_histories P.stop n hstop hq
  let e := QG.Scalar.Evaporation.ClockOmittedHistories.included P.sections (P.effectBypasses P.start)
  change P.place j (QG.Scalar.Evaporation.ClockFiniteColumns.column D F P.path e j z) = 0
  rw [← map_zero (P.place j)]
  congr 1
  apply PiLp.ext
  intro t
  simp only [QG.Scalar.Evaporation.ClockFiniteColumns.column, PiLp.toLp_apply, PiLp.zero_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply PiLp.ext
  intro k
  simp [QG.Scalar.Evaporation.ClockEntangledMean.column, e, QG.Scalar.Evaporation.ClockOmittedHistories.included, effectBypasses, hsource]

/-- The source budget in the original numerical path weights. The
coefficient operator's uniform squared norm allowance is `K`. -/
def effectEntryCost (B : Output →L[ℂ] Output) (K : ℝ) : ℝ :=
  3 * (K * ‖B‖ ^ 2 * ((Dim r : ℝ) * P.sectionCost F j (P.effectVisits r j)) /
    ((Dim r : ℝ) ^ 2 - 1) + 2 * K * ‖B‖ ^ 2 *
      P.sectionCost F j (P.effectBypasses r j) / (Dim r : ℝ))

/-- A retained history contributes its original weight once at a fixed
source, either to the active charge or to its bypass. -/
theorem effectVisits_add_effectBypasses_cost :
    P.sectionCost F j (P.effectVisits r j) + P.sectionCost F j (P.effectBypasses r j) =
      P.sectionCost F j (fun _ i => P.accept j i.val.val) := by
  unfold sectionCost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases ha : P.accept j i.val.val <;> by_cases hr : r ∈ (P.path j t i).sources <;>
    simp [effectVisits, effectBypasses, ha, hr]

/-- A dimension-explicit form which pays the complementary active and
bypass sections once. -/
theorem effectEntryCost_le (B : Output →L[ℂ] Output) {K : ℝ} (hK : 0 ≤ K)
    (hn : 2 ≤ Dim r) :
    P.effectEntryCost F j r B K ≤
      6 * K * ‖B‖ ^ 2 * P.sectionCost F j (fun _ i => P.accept j i.val.val) / (Dim r : ℝ) := by
  have htwo : (2 : ℝ) ≤ Dim r := by exact_mod_cast hn
  have hdim : 0 < (Dim r : ℝ) := by linarith
  have hden : 0 < (Dim r : ℝ) ^ 2 - 1 := by nlinarith
  have hratio : (Dim r : ℝ) / ((Dim r : ℝ) ^ 2 - 1) ≤ 2 / (Dim r : ℝ) := by
    apply (div_le_div_iff₀ hden hdim).2
    nlinarith
  have hcost : 0 ≤ P.sectionCost F j (P.effectVisits r j) := by
    unfold sectionCost
    refine Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun i _ => ?_
    exact ite_nonneg (mul_nonneg (PhysicalStrictOmission.weight_nonneg D F _) (by positivity)) le_rfl
  calc
    _ ≤ 3 * (K * ‖B‖ ^ 2 * P.sectionCost F j (P.effectVisits r j) * (2 / (Dim r : ℝ)) +
        2 * K * ‖B‖ ^ 2 * P.sectionCost F j (P.effectBypasses r j) / (Dim r : ℝ)) := by
      unfold effectEntryCost
      refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by norm_num)
      rw [show K * ‖B‖ ^ 2 * ((Dim r : ℝ) * P.sectionCost F j (P.effectVisits r j)) /
          ((Dim r : ℝ) ^ 2 - 1) =
        K * ‖B‖ ^ 2 * P.sectionCost F j (P.effectVisits r j) *
          ((Dim r : ℝ) / ((Dim r : ℝ) ^ 2 - 1)) by ring]
      exact mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := by rw [← P.effectVisits_add_effectBypasses_cost F j r]; ring

private theorem retained_column_continuous : Continuous (P.retained F j) :=
  (P.place j).continuous.comp (QG.Scalar.Evaporation.ClockFiniteColumns.column_continuous D F P.path P.retainedSections j)

/-- Product-Haar variance with the active and bypass path weights
averaged before applying the numerical source budget. -/
theorem retained_effect_variance_le_of_entryOperator (B : Output →L[ℂ] Output)
    (hdim : ∀ r : J, 2 ≤ Dim r) {K : J → ℝ}
    (hK : ∀ r z, ‖P.effectEntryOperator F j r z‖ ^ 2 ≤ K r) :
    (∫ z, ((⟪P.retained F j z, B (P.retained F j z)⟫_ℂ).re - P.effectMean F j B) ^ 2
      ∂mixerTupleHaar Dim) ≤ ∑ r, P.effectEntryCost F j r B (K r) := by
  let f (z : MixerTuple Dim) := (⟪P.retained F j z, B (P.retained F j z)⟫_ℂ).re
  have hkeep := P.retained_column_continuous F j
  have hf : Continuous f := Complex.continuous_re.comp (hkeep.inner (B.continuous.comp hkeep))
  refine (PhysicalStrictEffectBudget.integral_centered_sq_le_integral_slices hf).trans ?_
  refine Finset.sum_le_sum fun r _ => ?_
  let A : ℝ := (3 * K r * ‖B‖ ^ 2 * (Dim r : ℝ)) / ((Dim r : ℝ) ^ 2 - 1)
  let C : ℝ := (6 * K r * ‖B‖ ^ 2) / (Dim r : ℝ)
  have hn : (2 : ℝ) ≤ Dim r := by exact_mod_cast hdim r
  have hpos : 0 < (Dim r : ℝ) ^ 2 - 1 := by nlinarith
  have ha : Integrable (fun z => A * P.effectActiveEnergy F j r z) (mixerTupleHaar Dim) :=
    ((P.effectActiveEnergy_continuous F j r).const_mul A).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hc : Integrable (fun z => C * ‖P.effectBypass F j r z‖ ^ 2) (mixerTupleHaar Dim) :=
    (((P.effectBypass_continuous F j r).norm.pow 2).const_mul C).integrable_of_hasCompactSupport (.of_compactSpace _)
  calc
    _ ≤ ∫ z, A * P.effectActiveEnergy F j r z + C * ‖P.effectBypass F j r z‖ ^ 2
      ∂mixerTupleHaar Dim := by
        refine integral_mono
          ((PhysicalStrictEffectBudget.slice_continuous hf r).integrable_of_hasCompactSupport
            (.of_compactSpace _)) (ha.add hc) ?_
        intro z
        refine (P.retained_effect_slice_le F j r B (hdim r) z).trans ?_
        have he : 0 ≤ P.effectActiveEnergy F j r z := by unfold effectActiveEnergy; positivity
        calc
          _ ≤ 3 * (K r * ‖B‖ ^ 2 * ((Dim r : ℝ) * P.effectActiveEnergy F j r z) /
              ((Dim r : ℝ) ^ 2 - 1) + 2 * K r * ‖B‖ ^ 2 *
                ‖P.effectBypass F j r z‖ ^ 2 / (Dim r : ℝ)) := by
                gcongr
                · exact hK r z
                · exact hK r z
          _ = _ := by unfold A C; ring
    _ = _ := by
      rw [integral_add ha hc, integral_const_mul, integral_const_mul,
        P.integral_effectActiveEnergy F j r, P.bypass_integral_norm_sq F j r]
      unfold effectEntryCost effectBypasses A C
      ring

open private centered_sq_eq from QG.Scalar.BlackHoles.Evaporation.Observations.ScalarProductVariance

/-- The entry-operator variance budget applies to the original scalar
error, with the same omitted histories and reference bias. -/
theorem effectError_integral_le_of_entryOperator (B : Output →L[ℂ] Output) (target : ℝ)
    (omission : P.OmissionAllowance F j) (hdim : ∀ r : J, 2 ≤ Dim r)
    {K : J → ℝ} (hK : ∀ r z, ‖P.effectEntryOperator F j r z‖ ^ 2 ≤ K r)
    {R bias : ℝ} (ha : ∀ z, ‖(P.tests F).actual j z‖ ≤ R)
    (hk : ∀ z, ‖P.retained F j z‖ ≤ R)
    (hbias : (P.effectMean F j B - target) ^ 2 ≤ bias) :
    (∫⁻ z, ENNReal.ofReal ((P.effectError F j B target z) ^ 2) ∂mixerTupleHaar Dim) ≤
      ENNReal.ofReal (2 * ((∑ r, P.effectEntryCost F j r B (K r)) + bias) +
        8 * (‖B‖ * R) ^ 2 * omission.cost) := by
  let actual := (P.tests F).actual j
  let kept := P.retained F j
  let g (z : MixerTuple Dim) := (⟪kept z, B (kept z)⟫_ℂ).re
  let m := P.effectMean F j B
  have hactual : Continuous actual :=
    (P.retained_column_continuous F j).add (P.omitted_continuous F j)
  have hkept : Continuous kept := P.retained_column_continuous F j
  have hg : Continuous g := Complex.continuous_re.comp (hkept.inner (B.continuous.comp hkept))
  have homit :
      (∫ z, ‖actual z - kept z‖ ^ 2 ∂mixerTupleHaar Dim) ≤ omission.cost := by
    have he (z : MixerTuple Dim) : actual z - kept z = P.omitted F j z := by
      change kept z + P.omitted F j z - kept z = _
      abel
    simp_rw [he]
    exact P.omitted_integral_le F j omission
  have hshift := centered_sq_eq
    (ν := mixerTupleHaar Dim) (show Continuous (fun z => g z - target) from hg.sub continuous_const)
  have hm : (∫ z, g z - target ∂mixerTupleHaar Dim) = m - target := by
    rw [integral_sub (hg.integrable_of_hasCompactSupport (.of_compactSpace _)) (integrable_const target)]
    simp [m, effectMean, g, kept, probReal_univ]
  rw [hm] at hshift
  have hcenter : (∫ z, (g z - target - (m - target)) ^ 2 ∂mixerTupleHaar Dim) =
      ∫ z, (g z - m) ^ 2 ∂mixerTupleHaar Dim := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by ring
  rw [hcenter] at hshift
  have hvar := P.retained_effect_variance_le_of_entryOperator F j B hdim hK
  have htarget : (∫ z, (g z - target) ^ 2 ∂mixerTupleHaar Dim) ≤
      (∑ r, P.effectEntryCost F j r B (K r)) + bias := by
    change (∫ z, (g z - m) ^ 2 ∂mixerTupleHaar Dim) ≤ _ at hvar
    change (m - target) ^ 2 ≤ bias at hbias
    change (∫ z, (g z - m) ^ 2 ∂mixerTupleHaar Dim) =
      (∫ z, (g z - target) ^ 2 ∂mixerTupleHaar Dim) - (m - target) ^ 2 at hshift
    linarith
  have hc : Continuous (fun z => ((⟪actual z, B (actual z)⟫_ℂ).re - target) ^ 2) :=
    ((Complex.continuous_re.comp (hactual.inner (B.continuous.comp hactual))).sub continuous_const).pow 2
  simp only [effectError, sq_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal
    (QG.Scalar.Evaporation.ScalarProductVariance.actual_effect_sq_le actual kept B ha hk hactual hkept homit htarget)

end QG.Scalar.Microscopic.PhysicalStrictInstalledMenu.FrontierClock
