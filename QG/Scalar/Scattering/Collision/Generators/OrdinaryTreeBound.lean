import QG.Scalar.Scattering.Collision.Generators.OrdinaryTransfer
import QG.Scalar.Scattering.Collision.Generators.OrdinaryJetBound
import QG.Scalar.Scattering.Collision.Occupation.MarkedLorentz
import QG.Scalar.Scattering.Collision.Occupation.MarkedPointwise
import QG.Scalar.Scattering.Trees.Vertices.TreeCoupling

/-! Mass scaling and boost-uniform ordinary tree bounds at fixed arity. -/

noncomputable section
open Set
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Scattering
open ScalarModel Boson

variable {r s : ℕ}

private theorem derivativeMultiplier_ordinary_unit_norm_le (p : Shell r) (q : Shell s)
    (hp : total p = (1, 0)) (hq : total q = (1, 0)) (B : Finset (PairIndex r s)) (i : Index) :
    ‖derivativeMultiplier (signedLegs p q) B i‖ ≤ (r + s : ℕ) := by
  have hterm (a : PairIndex r s) : |minkowski (signedLegs p q a) (unit4 i)| ≤ 1 := by
    rcases a with a | a
    · exact (minkowski_null_unit4_abs_le (p a) i).trans (ordinary_norm_le_rest_mass p hp a)
    · have he : minkowski (-nullVec (q a)) (unit4 i) = -minkowski (nullVec (q a)) (unit4 i) := by
        simp [minkowski, inner_neg_left]
        ring
      change |minkowski (-nullVec (q a)) (unit4 i)| ≤ 1
      rw [he, abs_neg]
      exact (minkowski_null_unit4_abs_le (q a) i).trans (ordinary_norm_le_rest_mass q hq a)
  rw [derivativeMultiplier, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    minkowski_sum_left]
  calc
    _ ≤ ∑ a ∈ B, |minkowski (signedLegs p q a) (unit4 i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ B, (1 : ℝ) := Finset.sum_le_sum fun a _ => hterm a
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (Finset.card_le_univ B).trans_eq (by simp [PairIndex])

private theorem norm_spinWeight {n : ℕ} (w : Fin n → Component → ℝ)
    (hw : ∀ l t, |w l t| ≤ 972) (i : Spins n) :
    ‖((∏ l, w l (i l) : ℝ) : ℂ)‖ ≤ (972 : ℝ) ^ n := by
  rw [Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
  calc
    (∏ l, |w l (i l)|) ≤ ∏ _ : Fin n, (972 : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun l _ => hw l (i l))
    _ = _ := by simp

/-- The actual rest-frame tree has two powers of the invariant mass,
one coupling power per leg minus two, and a polynomial logarithmic bound. -/
theorem exists_norm_ordinary_rest_tree_bound (r s : ℕ) (hr : 2 ≤ r) (hs : 2 ≤ s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (A : CollisionData) (c : Constants) (p : Shell r) (q : Shell s)
      (i : Spins r) (j : Spins s) (m : ℝ), 0 < m → total p = (m, 0) → total q = (m, 0) →
      ordinaryWindow A c p q ≠ 0 →
      ‖treeEntry c p q i j‖ ≤ K * c.vertex ^ (r+s-2) * m^2 *
        (max 1 (1 + Real.log (1 / (c.vertex * m)))) ^ ((r+s-2)*(r+s)) := by
  obtain ⟨K, hK, h⟩ :=
    exists_norm_tree_le_of_internal_inverse (PairIndex r s) unitVertexConstants (r+s : ℕ) 6
  refine ⟨K, hK, fun A c p q i j m hm hp hq hW => ?_⟩
  let p₀ := m⁻¹ • p
  let q₀ := m⁻¹ • q
  let L := 1 + Real.log (1 / (c.vertex * m))
  let k := signedLegs p₀ q₀
  let u : PairIndex r s → Mode :=
    Sum.elim (fun a => basisMode (p₀ a) (i a)) (fun a => basisMode (q₀ a) (j a))
  have hp₀ : total p₀ = (1, 0) := by
    dsimp only [p₀]
    rw [total_smul _ (inv_nonneg.mpr hm.le), hp, Prod.smul_mk, smul_zero,
      smul_eq_mul, inv_mul_cancel₀ hm.ne']
  have hq₀ : total q₀ = (1, 0) := by
    dsimp only [q₀]
    rw [total_smul _ (inv_nonneg.mpr hm.le), hq, Prod.smul_mk, smul_zero,
      smul_eq_mul, inv_mul_cancel₀ hm.ne']
  have hmass : invariantMass (total p) = m := by rw [hp, invariantMass_rest m hm.le]
  have hI (B : Finset (PairIndex r s)) (hB : B ∈ internal (PairIndex r s)) :
      |(squareMass k B)⁻¹| ≤ max 1 L := by
    have hT := ordinaryWindow_transfer_pos A c p q hW B hB
    dsimp only at hT
    rw [hmass] at hT
    have hL : 0 < L := hT.1
    have hS : 0 < |squareMass (signedLegs p q) B| := hT.2.1
    have hw : m^2 / L < |squareMass (signedLegs p q) B| := hT.2.2
    dsimp only [k, p₀, q₀]
    rw [signedLegs_smul _ (inv_nonneg.mpr hm.le), squareMass_smul, abs_inv,
      abs_mul, abs_of_nonneg (sq_nonneg m⁻¹)]
    apply le_trans _ (le_max_right _ _)
    rw [mul_inv, inv_pow, inv_inv, ← div_eq_mul_inv]
    exact ((div_lt_iff₀ hS).mpr ((div_lt_iff₀ hL).mp hw |>.trans_eq (mul_comm _ _))).le
  have ht (a : PairIndex r s) (b d : Index) : ‖(u a).1 b d‖ ≤ 6 := by
    cases a with
    | inl a => exact basisMode_metric_norm_le (p₀ a) (i a) b d
    | inr a => exact basisMode_metric_norm_le (q₀ a) (j a) b d
  have hφ (a : PairIndex r s) : ‖(u a).2‖ ≤ 6 := by
    cases a with
    | inl a => exact basisMode_scalar_norm_le (p₀ a) (i a)
    | inr a => exact basisMode_scalar_norm_le (q₀ a) (j a)
  have hc : Fintype.card (PairIndex r s) = r+s := by simp [PairIndex]
  have hd : r+s - 3 + 1 = r+s-2 := by omega
  have hn : ‖treeEntry unitVertexConstants p₀ q₀ i j‖ ≤ K * (max 1 L)^((r+s-2)*(r+s)) := by
    change ‖tree unitVertexConstants k u‖ ≤ _
    simpa only [hc, hd] using h k u (max 1 L) (le_max_left _ _)
      (derivativeMultiplier_ordinary_unit_norm_le p₀ q₀ hp₀ hq₀) ht hφ hI
  have hp' : m • p₀ = p := by dsimp only [p₀]; rw [smul_smul, mul_inv_cancel₀ hm.ne', one_smul]
  have hq' : m • q₀ = q := by dsimp only [q₀]; rw [smul_smul, mul_inv_cancel₀ hm.ne', one_smul]
  have hcouple : treeEntry c p₀ q₀ i j =
      c.vertex ^ (r+s-2) • treeEntry unitVertexConstants p₀ q₀ i j := by
    change tree c k u = (c.vertex ^ (r+s-2) : ℝ) • tree unitVertexConstants k u
    rw [tree_unit_vertex c k u (by rw [hc]; omega), hc]
  rw [← hp', ← hq', treeEntry_dilate c m hm, hcouple, norm_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg m), Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (vertex_pos c).le _)]
  calc
    _ ≤ m^2 * c.vertex ^ (r+s-2) * (K * (max 1 L)^((r+s-2)*(r+s))) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hn
        (mul_nonneg (sq_nonneg m) (pow_nonneg (vertex_pos c).le _))
    _ = _ := by dsimp only [L]; ring

/-- At fixed arity the ordinary cutoff gives a lab-frame tree bound with
no boost-dependent constants. -/
theorem exists_norm_ordinary_tree_bound (r s : ℕ) (hr : 2 ≤ r) (hs : 2 ≤ s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (A : CollisionData) (c : Constants) (p : Shell r) (q : Shell s)
      (i : Spins r) (j : Spins s), total p = total q → ordinaryWindow A c p q ≠ 0 →
      let m := invariantMass (total p)
      ‖treeEntry c p q i j‖ ≤ K * c.vertex ^ (r+s-2) * m^2 *
        (max 1 (1 + Real.log (1 / (c.vertex * m)))) ^ ((r+s-2)*(r+s)) := by
  obtain ⟨K, hK, hb⟩ := exists_norm_ordinary_rest_tree_bound r s hr hs
  let C := (Fintype.card (Spins r) : ℝ) * Fintype.card (Spins s) * (972 : ℝ)^(r+s)
  refine ⟨C * K, by unfold C; positivity, ?_⟩
  intro A c p q i j hcon hW m
  have hm : 0 < m := ordinaryWindow_mass_pos A c hr hs p q hW
  have hP := ordinary_total_future_of_mass_pos p hm
  let B := inverseBoost (pairBoost (total p) hP)
  let p₀ := momentumMap B ∘ p
  let q₀ := momentumMap B ∘ q
  have hp₀ : total p₀ = (m, 0) :=
    (ordinary_total_momentumMap B p).trans (rest_totalMomentum _ hP)
  have hq₀ : total q₀ = (m, 0) := by
    change total (momentumMap B ∘ q) = (m, 0)
    rw [ordinary_total_momentumMap, ← hcon]
    exact (ordinary_total_momentumMap B p).symm.trans hp₀
  have hW₀ : ordinaryWindow A c p₀ q₀ ≠ 0 := by
    dsimp only [p₀, q₀]
    rw [ordinaryWindow_momentumMap]
    exact hW
  obtain ⟨hp, hq⟩ := ordinaryWindow_legs_ne_zero A c hr hs p q hW
  obtain ⟨w, v, hw, hv, he⟩ := tree_lorentz_screen_expansion c B
    (by omega) p q i j hp hq hcon fun X hX hX' =>
      ordinaryWindow_internal_ne_zero A c p₀ q₀ hW₀ X hX hX'
  let T := K * c.vertex ^ (r+s-2) * m^2 *
    (max 1 (1 + Real.log (1 / (c.vertex * m)))) ^ ((r+s-2)*(r+s))
  have hT : 0 ≤ T := by
    unfold T
    exact mul_nonneg (mul_nonneg (mul_nonneg hK (pow_nonneg (vertex_pos c).le _)) (sq_nonneg _))
      (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
  rw [he]
  calc
    _ ≤ ∑ _i' : Spins r, ∑ _j' : Spins s, (972 : ℝ)^(r+s) * T := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i' _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j' _ => ?_)
      simp only [norm_mul]
      calc
        _ ≤ (972 : ℝ)^s * T * (972 : ℝ)^r := by
          gcongr
          · exact norm_spinWeight v hv j'
          · exact hb A c p₀ q₀ i' j' m hm hp₀ hq₀ hW₀
          · exact norm_spinWeight w hw i'
        _ = (972 : ℝ)^(r+s) * T := by rw [pow_add]; ring
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; unfold T C; ring

/-- The same envelope bounds the exact normalized ordinary block on the
entire conserving shell, including where the window vanishes. -/
theorem exists_norm_ordinaryBlock_bound (r s : ℕ) (hr : 2 ≤ r) (hs : 2 ≤ s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (A : CollisionData) (c : Constants) (p : Shell r) (q : Shell s)
      (i : Spins r) (j : Spins s), total p = total q →
      let m := invariantMass (total p)
      ‖ordinaryBlock A c p q i j‖ ≤ K * c.vertex ^ (r+s-2) * m^2 *
        (max 1 (1 + Real.log (1 / (c.vertex * m)))) ^ ((r+s-2)*(r+s)) := by
  obtain ⟨K, hK, h⟩ := exists_norm_ordinary_tree_bound r s hr hs
  refine ⟨K, hK, ?_⟩
  intro A c p q i j hcon m
  by_cases hW : ordinaryWindow A c p q = 0
  · simp only [ordinaryBlock, hW, Complex.ofReal_zero, zero_mul, zero_div, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hK (pow_nonneg (vertex_pos c).le _)) (sq_nonneg _))
      (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
  have hfact (n : ℕ) : 1 ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hden : 1 ≤ Real.sqrt ((s.factorial : ℝ) * r.factorial) :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le (hfact s) (hfact r))
  rw [ordinaryBlock, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ ‖treeEntry c p q i j‖ / Real.sqrt ((s.factorial : ℝ) * r.factorial) := by
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (abs_ordinaryWindow_le_one A c p q)
        (norm_nonneg (treeEntry c p q i j))
    _ ≤ ‖treeEntry c p q i j‖ := div_le_self (norm_nonneg _) hden
    _ ≤ _ := h A c p q i j hcon hW

end QG.Scalar.Scattering
