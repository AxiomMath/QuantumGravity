import QG.Scalar.BlackHoles.Evaporation.Observations.ScalarContactMoments
import QG.Scalar.BlackHoles.Microscopic.Residence.StrictPathMoments

/-! Conditional Haar interference between histories that use a source
and histories that bypass it. -/

noncomputable section

open MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Evaporation.ScalarBypass

open QG.Scalar.Microscopic ScalarContactMoments

variable {n : ℕ}

private def negativeIdentity (n : ℕ) : LevelMixer n :=
  ⟨-1, by simp [Matrix.mem_unitaryGroup_iff]⟩

private theorem negativeIdentity_mul (u : LevelMixer n) :
    (negativeIdentity n * u).val = -u.val := by
  rw [Matrix.UnitaryGroup.mul_val]
  change -(1 : Mat n) * u.val = _
  rw [Matrix.neg_mul, Matrix.one_mul]

/-- A scalar interference term linear in the active source mixer. -/
def linear (C : Mat n) (u : LevelMixer n) : ℂ :=
  ∑ i, ∑ j, C i j * u.val i j

theorem linear_continuous (C : Mat n) : Continuous (linear C) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))

theorem integral_linear (C : Mat n) : (∫ u, linear C u ∂levelMixerHaar n) = 0 := by
  apply integral_eq_zero_of_mul_left_eq_neg (g := negativeIdentity n)
  intro u
  simp only [linear, negativeIdentity_mul, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]

private theorem entry_integral (i j k l : Fin n) :
    (∫ u : LevelMixer n, u.val i j * conj (u.val k l) ∂levelMixerHaar n) =
      if i = k ∧ j = l then (n : ℂ)⁻¹ else 0 := by
  let A : Mat n := Matrix.single j l 1
  let F : Mat n := Matrix.single k i 1
  have hs (X : Mat n) : Matrix.trace (F * X) = X i k := by
    unfold Matrix.trace
    rw [Finset.sum_eq_single k]
    · simp [F, Matrix.single_mul_apply_same]
    · intro a _ hak
      simp [F, Matrix.single_mul_apply_of_ne, hak]
    · simp
  have he (u : LevelMixer n) : entry F A u = u.val i j * conj (u.val k l) := by
    rw [entry, show u.valᴴ * F * u.val * A = u.valᴴ * (F * (u.val * A)) by simp [mul_assoc],
      Matrix.trace_mul_comm, mul_assoc, hs]
    have h (b : Fin n) : (u.val * A) i b = if b = l then u.val i j else 0 := by
      by_cases hb : b = l
      · subst b
        simp [A, Matrix.mul_single_apply_same]
      · simp [A, Matrix.mul_single_apply_of_ne, hb]
    simp [Matrix.mul_apply, h, Matrix.conjTranspose_apply]
  simp_rw [← he]
  rw [show (∫ u, entry F A u ∂levelMixerHaar n) = _ from mixerHaarTrace_mean F A]
  have htrace (a b : Fin n) : Matrix.trace (Matrix.single a b (1 : ℂ)) = if a = b then 1 else 0 := by
    by_cases hab : a = b
    · subst b
      simp [Matrix.trace, Matrix.diag, Matrix.single]
    · simp [Matrix.trace, hab]
  by_cases hik : i = k <;> by_cases hjl : j = l <;>
    simp [A, F, htrace, hik, hjl, eq_comm]

/-- Exact linear covariance, including interference with a fixed bypass
amplitude. There is one inverse dimension and no count of histories. -/
theorem integral_linear_mul_conj (C D : Mat n) :
    (∫ u, linear C u * conj (linear D u) ∂levelMixerHaar n) =
      (∑ i, ∑ j, C i j * conj (D i j)) * (n : ℂ)⁻¹ := by
  let ν := levelMixerHaar n
  let term (i j k l : Fin n) (u : LevelMixer n) :=
    (C i j * conj (D k l)) * (u.val i j * conj (u.val k l))
  have ht (i j k l : Fin n) : Integrable (term i j k l) ν := by
    have hEntry (a b : Fin n) : Continuous (fun u : LevelMixer n => u.val a b) :=
      (continuous_apply b).comp ((continuous_apply a).comp continuous_subtype_val)
    have hc : Continuous (term i j k l) :=
      continuous_const.mul ((hEntry i j).mul (continuous_star.comp (hEntry k l)))
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (u : LevelMixer n) : linear C u * conj (linear D u) =
      ∑ i, ∑ j, ∑ k, ∑ l, term i j k l u := by
    simp only [linear, map_sum, map_mul]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by unfold term; ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => ht i j k l)]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun l _ => ht i j k l), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun l _ => ht i j k l)]
  have h (k : Fin n) :
      (∫ u, ∑ l, term i j k l u ∂levelMixerHaar n) =
      ∑ l, (C i j * conj (D k l)) * (if i = k ∧ j = l then (n : ℂ)⁻¹ else 0) := by
    rw [integral_finsetSum _ (fun l _ => ht i j k l)]
    exact Finset.sum_congr rfl fun l _ => by
      change (∫ u : LevelMixer n, (C i j * conj (D k l)) *
        (u.val i j * conj (u.val k l)) ∂levelMixerHaar n) = _
      rw [integral_const_mul, entry_integral]
  rw [Finset.sum_eq_single i]
  · rw [h]
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left ⟨rfl, rfl⟩]
    · intro l _ hl
      rw [ite_eq_right (fun h => hl h.2.symm), mul_zero]
    · exact fun hj => (hj (Finset.mem_univ j)).elim
  · intro k _ hk
    rw [h]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [ite_eq_right (fun h => hk h.1.symm), mul_zero]
  · exact fun hi => (hi (Finset.mem_univ i)).elim

theorem integral_linear_sq (C : Mat n) :
    (∫ u, ‖linear C u‖ ^ 2 ∂levelMixerHaar n) =
      (∑ i, ∑ j, ‖C i j‖ ^ 2) / (n : ℝ) := by
  have hcont : Continuous (fun u => linear C u * conj (linear C u)) :=
    (linear_continuous C).mul (continuous_star.comp (linear_continuous C))
  have hc : Integrable (fun u => linear C u * conj (linear C u)) (levelMixerHaar n) :=
    hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (a : ℂ) : a * conj a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [mul_comm, Complex.ofReal_pow] using Complex.conj_mul' a
  calc
    _ = ∫ u, RCLike.re (linear C u * conj (linear C u)) ∂levelMixerHaar n := by
      simp only [he, RCLike.re_to_complex, Complex.ofReal_re]
    _ = (∫ u, linear C u * conj (linear C u) ∂levelMixerHaar n).re := integral_re hc
    _ = _ := by
      rw [integral_linear_mul_conj]
      simp only [he, ← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, Complex.ofReal_re, div_eq_mul_inv]

section Interference

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev Body (n : ℕ) (E : Type*) := PiLp 2 (fun _ : Fin n => E)

/-- Apply the original mixer to the body coordinates, retaining a Hilbert
spectator on every coordinate. -/
def mix (u : LevelMixer n) (v : Body n E) : Body n E :=
  WithLp.toLp 2 fun i => ∑ j, u.val i j • v j

/-- For a fixed suffix and measured effect, the mixed bypass term has
zero expectation and squared mean at most the squared input and bypass
norms times the squared operator costs, divided by the body dimension. -/
theorem interference (T : Body n E →L[ℂ] H) (B : H →L[ℂ] H) (v : Body n E) (b : H) :
    (∫ u, ⟪b, B (T (mix u v))⟫_ℂ ∂levelMixerHaar n) = 0 ∧
    (∫ u, ‖⟪b, B (T (mix u v))⟫_ℂ‖ ^ 2 ∂levelMixerHaar n) ≤
      (‖B‖ ^ 2 * ‖T‖ ^ 2 * ‖b‖ ^ 2 * ‖v‖ ^ 2) / (n : ℝ) := by
  let w := T.adjoint (B.adjoint b)
  let C : Mat n := Matrix.of fun i j => ⟪w i, v j⟫_ℂ
  have he (u : LevelMixer n) : ⟪b, B (T (mix u v))⟫_ℂ = linear C u := by
    rw [← B.adjoint_inner_left, ← T.adjoint_inner_left]
    change ⟪w, mix u v⟫_ℂ = _
    simp only [PiLp.inner_apply, mix, inner_sum, inner_smul_right, linear, C, Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  simp_rw [he]
  refine ⟨integral_linear C, ?_⟩
  rw [integral_linear_sq]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hC : (∑ i, ∑ j, ‖C i j‖ ^ 2) ≤ ‖w‖ ^ 2 * ‖v‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
  have hw : ‖w‖ ≤ ‖T‖ * (‖B‖ * ‖b‖) := by
    calc
      _ ≤ ‖T.adjoint‖ * ‖B.adjoint b‖ := T.adjoint.le_opNorm _
      _ ≤ ‖T.adjoint‖ * (‖B.adjoint‖ * ‖b‖) :=
        mul_le_mul_of_nonneg_left (B.adjoint.le_opNorm b) (norm_nonneg _)
      _ = _ := by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  refine hC.trans ?_
  calc
    _ ≤ (‖T‖ * (‖B‖ * ‖b‖)) ^ 2 * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw 2) (sq_nonneg _)
    _ = _ := by ring

end Interference

section Product

variable {Level E H : Type*} [Fintype Level] {dim : Level → ℕ}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Condition on all other source mixers, including those in the suffix.
The bypass estimate survives averaging over the same product Haar law
as the preselection tests. -/
theorem interference_update (r : Level) (B : H →L[ℂ] H)
    (test : MixerTuple dim → ℂ) (hc : Continuous test)
    (T : MixerTuple dim → Body (dim r) E →L[ℂ] H)
    (v : MixerTuple dim → Body (dim r) E) (b : MixerTuple dim → H)
    (h : ∀ z u, test (Function.update z r u) = ⟪b z, B (T z (mix u (v z)))⟫_ℂ)
    {K : ℝ} (hK : ∀ z, ‖B‖ ^ 2 * ‖T z‖ ^ 2 * ‖b z‖ ^ 2 * ‖v z‖ ^ 2 ≤ K) :
    (∫ z, test z ∂mixerTupleHaar dim) = 0 ∧
    (∫ z, ‖test z‖ ^ 2 ∂mixerTupleHaar dim) ≤ K / (dim r : ℝ) := by
  have hs : Continuous (fun z => ‖test z‖ ^ 2) := hc.norm.pow 2
  rw [mixerTupleHaar_integral_update hc r, mixerTupleHaar_integral_update hs r]
  refine ⟨?_, ?_⟩
  · have hz (z : MixerTuple dim) : (∫ u, test (Function.update z r u) ∂levelMixerHaar (dim r)) = 0 := by
      simp_rw [h]
      exact (interference (T z) B (v z) (b z)).1
    simp only [hz, integral_zero]
  · calc
      _ ≤ ∫ _z : MixerTuple dim, K / (dim r : ℝ) ∂mixerTupleHaar dim := by
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _
        · exact integrable_const _
        · filter_upwards [] with z
          simp_rw [h]
          exact (interference (T z) B (v z) (b z)).2.trans
            (div_le_div_of_nonneg_right (hK z) (Nat.cast_nonneg _))
      _ = _ := by simp [probReal_univ]

end Product

end QG.Scalar.Evaporation.ScalarBypass
