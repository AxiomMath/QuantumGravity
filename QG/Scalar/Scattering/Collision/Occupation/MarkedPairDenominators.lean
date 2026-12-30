import QG.Scalar.Scattering.Collision.Occupation.MarkedRestFrame
import QG.Scalar.Scattering.Trees.Vertices.TreeScale

/-! Quantitative transfer bounds in the common rest frame of the marked row. -/

noncomputable section
open scoped BigOperators Classical InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel

local notation "I₅" => PairIndex 2 3

private theorem rest_inner_factor (k l : Space3) :
    minkowski (nullVec k) (nullVec l) =
      -(‖k‖ * ‖l‖ * (1 - ⟪unitDirection k, unitDirection l⟫_ℝ)) := by
  have hr (v : Space3) : ‖v‖ • unitDirection v = v := by
    by_cases hv : v = 0
    · simp [hv]
    · simp only [unitDirection, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
  have he := congrArg₂ (fun u v : Space3 => ⟪u, v⟫_ℝ) (hr k) (hr l)
  rw [real_inner_smul_left, real_inner_smul_right] at he
  simp only [minkowski, nullVec]
  rw [← he]
  ring

private theorem rest_nullPair_abs (k l : Space3) :
    |minkowski (nullVec k + nullVec l) (nullVec k + nullVec l)| =
      2 * (‖k‖ * ‖l‖) * (1 - ⟪unitDirection k, unitDirection l⟫_ℝ) := by
  have he : minkowski (nullVec k + nullVec l) (nullVec k + nullVec l) =
      2 * minkowski (nullVec k) (nullVec l) := by
    simp only [minkowski, nullVec, Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_comm l k]
    ring
  rw [he, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (minkowski_null_nonpos k l)),
    rest_inner_factor]
  ring

private theorem rest_nullDifference_abs (k l : Space3) :
    |minkowski (nullVec k - nullVec l) (nullVec k - nullVec l)| =
      2 * (‖k‖ * ‖l‖) * (1 - ⟪unitDirection k, unitDirection l⟫_ℝ) := by
  have he : minkowski (nullVec k - nullVec l) (nullVec k - nullVec l) =
      -(2 * minkowski (nullVec k) (nullVec l)) := by
    simp only [minkowski, nullVec, Prod.fst_sub, Prod.snd_sub, inner_sub_left, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_comm l k]
    ring
  rw [he, abs_neg, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (minkowski_null_nonpos k l)),
    rest_inner_factor]
  ring

/-- A nonzero marked window at rest bounds every hard pair denominator by the
logarithmic cut and supplies the extra soft fraction only for pairs
containing the marked label. -/
theorem marked_pair_mass_lower (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) {m : ℝ} (hm : 0 < m)
    (hp : total p = (m, 0)) (hq : total q = (m, 0))
    (hsmall : A.Rs ≤ 1/2) (hn : markedWindow A c p q a ≠ 0) :
    let z := c.vertex * m
    let ℓ := 1 + Real.log (1/z)
    let ρ := markedRho p q a
    1 ≤ ℓ ∧ 0 < ρ ∧ ρ < 1/16 ∧
      ∀ X : Finset I₅, X.card = 2 →
        m^2 * (if Sum.inr a ∈ X then ρ else 1) / (8 * ℓ) ≤ |squareMass (signedLegs p q) X| := by
  intro z ℓ ρ
  have hmass : invariantMass (total p) = m := hp ▸ invariantMass_rest m hm.le
  have hc := markedWindow_cuts A c p q a (hmass.symm ▸ hm) hn
  have hzEq : markedZ c p = z := by rw [markedZ, hmass]
  have hz : 0 < z := mul_pos (vertex_pos c) hm
  have hz₁ : z < 1/2 := by rw [← hzEq]; exact hc.ceiling.trans_le hsmall
  have hℓ : 1 ≤ ℓ := by
    have he : 1 ≤ 1 / z := (le_div_iff₀ hz).mpr (by linarith)
    exact le_add_of_nonneg_right (Real.log_nonneg he)
  have hℓp : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hρ₀ : 0 < ρ := (pow_pos hz 6).trans (hzEq ▸ hc.softLower)
  have hρ₁ : ρ < 1/16 := by
    have h := hzEq ▸ hc.softUpper
    exact h.trans_le (by
      have e := pow_le_pow_left₀ hz.le hz₁.le 4
      norm_num at e
      exact e)
  have he (v : Space3) : rest (total p) (nullVec v) = nullVec v := by
    rw [hp, rest_at_rest m hm]
  have hinEnergy (i : Fin 2) : m / 4 < ‖p i‖ := by
    have h := hc.incomingEnergy i
    rw [hmass, he] at h
    exact h
  have houtEnergy (j : Fin 3) (hj : j ≠ a) : m / 4 < ‖q j‖ := by
    have h := hc.outgoingEnergy j hj
    rw [hmass, he] at h
    exact h
  have hsoftEnergy : ‖q a‖ = m * ρ := by
    change ‖q a‖ = m * markedRho p q a
    rw [markedRho, hmass, hp]
    simp only [minkowski, nullVec, inner_zero_left, add_zero]
    field_simp [hm.ne']
  have hcut (v u : Space3) (h : 1 < ℓ * markedAngle p v u) :
      1 / ℓ ≤ 1 - ⟪unitDirection v, unitDirection u⟫_ℝ := by
    apply (div_le_iff₀ hℓp).mpr
    unfold markedAngle at h
    rw [he, he] at h
    change 1 < ℓ * (1 - ⟪unitDirection v, unitDirection u⟫_ℝ) at h
    exact (mul_comm ℓ _ ▸ h).le
  have hardAngle (i : Fin 2) (j : Fin 3) (hj : j ≠ a) :
      1 / ℓ ≤ 1 - ⟪unitDirection (p i), unitDirection (q j)⟫_ℝ :=
    hcut _ _ (by simpa only [ℓ, ← hzEq] using hc.oppositeAngle i j hj)
  have incomingSoftAngle (i : Fin 2) :
      1 / ℓ ≤ 1 - ⟪unitDirection (p i), unitDirection (q a)⟫_ℝ := by
    rw [real_inner_comm]
    exact hcut _ _ (by simpa only [ℓ, ← hzEq] using hc.incomingSoftAngle i)
  have outgoingSoftAngle (j : Fin 3) (hj : j ≠ a) :
      1 / ℓ ≤ 1 - ⟪unitDirection (q a), unitDirection (q j)⟫_ℝ :=
    hcut _ _ (by simpa only [ℓ, ← hzEq] using hc.outgoingSoftAngle j hj)
  have hhard (e f θ : ℝ) (he' : m / 4 ≤ e) (hf : m / 4 ≤ f) (hθ : 1 / ℓ ≤ θ) :
      m^2 / (8 * ℓ) ≤ 2 * (e * f) * θ := by
    have he₀ : 0 ≤ m / 4 := by positivity
    have hℓ₀ : 0 ≤ 1 / ℓ := by positivity
    calc
      _ = 2 * ((m / 4) * (m / 4)) * (1 / ℓ) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left
        (mul_le_mul he' hf he₀ (he₀.trans he')) (by norm_num)) hθ hℓ₀
        (mul_nonneg (by norm_num) (mul_nonneg (he₀.trans he') (he₀.trans hf)))
  have hsoft (e θ : ℝ) (he' : m / 4 ≤ e) (hθ : 1 / ℓ ≤ θ) :
      m^2 * ρ / (8 * ℓ) ≤ 2 * (m * ρ * e) * θ := by
    have hρm : 0 ≤ m * ρ := mul_nonneg hm.le hρ₀.le
    have he₀ : 0 ≤ m / 4 := by positivity
    have hℓ₀ : 0 ≤ 1 / ℓ := by positivity
    calc
      _ ≤ 4 * (m^2 * ρ / (8 * ℓ)) := by
        have hx : 0 ≤ m^2 * ρ / (8 * ℓ) := by positivity
        linarith only [hx]
      _ = 2 * (m * ρ * (m / 4)) * (1 / ℓ) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left he' hρm) (by norm_num)) hθ hℓ₀
        (mul_nonneg (by norm_num) (mul_nonneg hρm (he₀.trans he')))
  have hin (i j : Fin 2) (hij : i ≠ j) :
      m^2 / (8 * ℓ) ≤ |minkowski (nullVec (p i) + nullVec (p j)) (nullVec (p i) + nullVec (p j))| := by
    have huniv : ({i, j} : Finset (Fin 2)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp [Finset.card_pair hij])
    rw [← Finset.sum_pair (f := fun l => nullVec (p l)) hij, huniv]
    change _ ≤ |minkowski (total p) (total p)|
    rw [hp]
    simp only [minkowski, inner_zero_left, add_zero, neg_mul, abs_neg, ← pow_two,
      abs_of_nonneg (sq_nonneg m)]
    exact (div_le_iff₀ (by positivity : 0 < 8 * ℓ)).mpr
      (le_mul_of_one_le_right (sq_nonneg m) (show 1 ≤ 8 * ℓ by linarith))
  have houtHard (i j : Fin 3) (hi : i ≠ a) (hj : j ≠ a) (hij : i ≠ j) :
      m^2 / (8 * ℓ) ≤ |minkowski (nullVec (q i) + nullVec (q j)) (nullVec (q i) + nullVec (q j))| := by
    have huniv : ({i, j, a} : Finset (Fin 3)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp [Finset.card_insert_of_notMem, hij, hi, hj])
    have he := calc
      nullVec (q i) + nullVec (q j) + nullVec (q a) = ∑ l : Fin 3, nullVec (q l) := by
        rw [add_assoc, ← Finset.sum_pair (f := fun l => nullVec (q l)) hj,
          ← Finset.sum_insert (f := fun l => nullVec (q l))
            (show i ∉ ({j, a} : Finset (Fin 3)) by simp [hij, hi]), huniv]
      _ = (m, 0) := hq
    rw [eq_sub_of_add_eq he]
    have e : minkowski ((m, 0) - nullVec (q a)) ((m, 0) - nullVec (q a)) =
        -(m^2) * (1 - 2 * ρ) := by
      simp only [minkowski, nullVec, Prod.fst_sub, Prod.snd_sub, zero_sub, inner_neg_left,
        inner_neg_right, neg_neg, real_inner_self_eq_norm_sq, hsoftEnergy]
      ring
    rw [e, neg_mul, abs_neg, abs_of_nonneg (mul_nonneg (sq_nonneg _) (by linarith))]
    apply (div_le_iff₀ (by positivity : 0 < 8 * ℓ)).mpr
    have hθ : 1 ≤ (1 - 2 * ρ) * (8 * ℓ) := by
      have he' := mul_le_mul (show (7/8 : ℝ) ≤ 1 - 2 * ρ by linarith)
        (show (8 : ℝ) ≤ 8 * ℓ by linarith) (by norm_num) (by linarith)
      norm_num at he'
      linarith
    rw [mul_assoc]
    exact le_mul_of_one_le_right (sq_nonneg _) hθ
  refine ⟨hℓ, hρ₀, hρ₁, ?_⟩
  intro X hX
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hX
  rw [squareMass, Finset.sum_pair hij]
  rcases i with i | i <;> rcases j with j | j
  · simpa [signedLegs] using hin i j (fun he => hij (congrArg Sum.inl he))
  · by_cases hj : j = a
    · subst j
      simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr_ne_inl, or_true,
        ite_true, signedLegs, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, ← sub_eq_add_neg]
      rw [rest_nullDifference_abs, hsoftEnergy, mul_comm ‖p i‖]
      exact hsoft _ _ (hinEnergy i).le (incomingSoftAngle i)
    · simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr_ne_inl, Sum.inr.injEq,
        false_or, ite_eq_right (Ne.symm hj), signedLegs, Sum.elim_inl, Sum.elim_inr,
        Function.comp_apply, ← sub_eq_add_neg, mul_one]
      rw [rest_nullDifference_abs]
      exact hhard _ _ _ (hinEnergy i).le (houtEnergy j hj).le (hardAngle i j hj)
  · rw [add_comm]
    by_cases hi : i = a
    · subst i
      simp only [Finset.mem_insert, Finset.mem_singleton, true_or, ite_true, signedLegs,
        Sum.elim_inl, Sum.elim_inr, Function.comp_apply, ← sub_eq_add_neg]
      rw [rest_nullDifference_abs, hsoftEnergy, mul_comm ‖p j‖]
      exact hsoft _ _ (hinEnergy j).le (incomingSoftAngle j)
    · simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr_ne_inl, Sum.inr.injEq,
        or_false, ite_eq_right (Ne.symm hi), signedLegs, Sum.elim_inl, Sum.elim_inr,
        Function.comp_apply, ← sub_eq_add_neg, mul_one]
      rw [rest_nullDifference_abs]
      exact hhard _ _ _ (hinEnergy j).le (houtEnergy i hi).le (hardAngle j i hi)
  · have hij' : i ≠ j := fun he => hij (congrArg Sum.inr he)
    simp only [signedLegs, Sum.elim_inr, ← neg_add]
    rw [show minkowski (-(nullVec (q i) + nullVec (q j))) (-(nullVec (q i) + nullVec (q j))) =
      minkowski (nullVec (q i) + nullVec (q j)) (nullVec (q i) + nullVec (q j)) by simp only [minkowski, Prod.fst_neg, Prod.snd_neg, neg_neg, mul_neg,
        inner_neg_left, inner_neg_right, neg_mul]]
    by_cases hi : i = a
    · subst i
      simp only [Finset.mem_insert, true_or, ite_true]
      rw [rest_nullPair_abs, hsoftEnergy]
      exact hsoft _ _ (houtEnergy j (Ne.symm hij')).le (outgoingSoftAngle j (Ne.symm hij'))
    by_cases hj : j = a
    · subst j
      simp only [Finset.mem_insert, Finset.mem_singleton, or_true, ite_true]
      rw [add_comm, rest_nullPair_abs, hsoftEnergy]
      exact hsoft _ _ (houtEnergy i hi).le (outgoingSoftAngle i hi)
    · simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, Ne.symm hi, Ne.symm hj,
        or_self, ite_false, mul_one]
      exact houtHard i j hi hj hij'

end QG.Scalar.Scattering
