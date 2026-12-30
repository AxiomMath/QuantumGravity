import QG.Scalar.Scattering.PhaseSpace.PairDensityBound
import QG.Scalar.Scattering.Collision.Occupation.MarkedPairDenominators
import QG.Scalar.Scattering.SoftLimits.Packets.HardTest

/-! The exact five-leg rest amplitude with the canonical added-mark cut. -/

noncomputable section
open scoped BigOperators InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Boson

local notation "I₅" => PairIndex 2 3

private theorem abs_project_le (k : Space3) (i j : Axis) : |Project k i j| ≤ 2 := by
  have hcoord (a : Axis) : |k a| ≤ ‖k‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le k a
  have hprod : |k i * k j / ‖k‖ ^ 2| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (sq_nonneg ‖k‖), abs_mul]
    by_cases hk : ‖k‖ = 0
    · simp [hk]
    · apply (div_le_iff₀ (sq_pos_of_ne_zero hk)).mpr
      simpa only [one_mul, pow_two] using
        mul_le_mul (hcoord i) (hcoord j) (abs_nonneg _) (norm_nonneg _)
  have hkr : |kr i j| ≤ 1 := by unfold kr; split <;> norm_num
  unfold Project
  exact (abs_sub _ _).trans (by linarith)

private theorem abs_ttBasisCoeff_le (k : Space3) (a b i j : Axis) : |ttBasisCoeff k a b i j| ≤ 6 := by
  have hp (u v s t : Axis) : |Project k u v * Project k s t| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_mul (abs_project_le k u v) (abs_project_le k s t) (abs_nonneg _) (by norm_num)).trans_eq
      (by norm_num)
  unfold ttBasisCoeff
  rw [abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
  apply (div_le_iff₀ (by norm_num : 0 < (2 : ℝ))).mpr
  calc
    _ ≤ |Project k a i * Project k b j + Project k a j * Project k b i| +
        |Project k a b * Project k i j| := abs_sub _ _
    _ ≤ (|Project k a i * Project k b j| + |Project k a j * Project k b i|) +
        |Project k a b * Project k i j| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := by linarith [hp a i b j, hp a j b i, hp a b i j]

theorem basisMode_metric_norm_le (k : Space3) (t : Component) (i j : Index) :
    ‖(basisMode k t).1 i j‖ ≤ 6 := by
  rcases t with ⟨a, b⟩ | t
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp [basisMode, spatialPolarization]
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp [basisMode, spatialPolarization]
      · change ‖((TTproject k (symmetricBasis a b) i j : ℝ) : ℂ)‖ ≤ 6
        rw [Complex.norm_real, Real.norm_eq_abs, ttBasis_apply]
        exact abs_ttBasisCoeff_le k i j a b
  · simp [basisMode, scalarMode]

theorem basisMode_scalar_norm_le (k : Space3) (t : Component) :
    ‖(basisMode k t).2‖ ≤ 6 := by
  rcases t with ⟨a, b⟩ | t
  · simp [basisMode, spatialPolarization]
  · norm_num [basisMode, scalarMode]

private theorem shell_leg_norm_le_total {n : ℕ} (p : Shell n) (l : Fin n) :
    ‖p l‖ ≤ (total p).1 := by
  simp only [total, Prod.fst_sum, nullVec]
  exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ l)

theorem minkowski_null_unit4_abs_le (v : Space3) (i : Index) :
    |minkowski (nullVec v) (unit4 i)| ≤ ‖v‖ := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [unit4, minkowski, nullVec]
  · have ha : ‖axis j‖ = 1 := by simp [axis, PiLp.norm_single]
    simpa only [unit4, Fin.cases_succ, minkowski, nullVec, mul_zero, neg_zero, zero_add,
      ha, mul_one] using abs_real_inner_le_norm v (axis j)

private theorem derivativeMultiplier_signed_norm_le (p : Shell 2) (q : Shell 3)
    (hp : total p = (1, 0)) (hq : total q = (1, 0)) (B : Finset I₅) (i : Index) :
    ‖derivativeMultiplier (signedLegs p q) B i‖ ≤ 6 := by
  have hsum : minkowski (∑ a ∈ B, signedLegs p q a) (unit4 i) =
      ∑ a ∈ B, minkowski (signedLegs p q a) (unit4 i) := by
    simp only [minkowski, Prod.fst_sum, Prod.snd_sum, sum_inner, neg_mul,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_mul]
  have hterm (a : I₅) : |minkowski (signedLegs p q a) (unit4 i)| ≤ 1 := by
    rcases a with a | a
    · exact (minkowski_null_unit4_abs_le (p a) i).trans (by simpa only [hp, Prod.fst] using shell_leg_norm_le_total p a)
    · have he : minkowski (-nullVec (q a)) (unit4 i) = -minkowski (nullVec (q a)) (unit4 i) := by
        simp [minkowski, inner_neg_left]
        ring
      change |minkowski (-nullVec (q a)) (unit4 i)| ≤ 1
      rw [he, abs_neg]
      exact (minkowski_null_unit4_abs_le (q a) i).trans (by simpa only [hq, Prod.fst] using shell_leg_norm_le_total q a)
  rw [derivativeMultiplier, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, hsum]
  calc
    _ ≤ ∑ a ∈ B, |minkowski (signedLegs p q a) (unit4 i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ B, (1 : ℝ) := Finset.sum_le_sum fun a _ => hterm a
    _ ≤ 6 := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (Finset.card_le_univ B).trans (by decide : Fintype.card I₅ ≤ 6)

private theorem inv_mul_dilate (p : Shell 2) (q : Shell 3) (m : ℝ) (hm : 0 < m)
    (B : Finset I₅) : squareMass (signedLegs (m⁻¹ • p) (m⁻¹ • q)) B =
      (m⁻¹)^2 * squareMass (signedLegs p q) B := by
  rw [signedLegs_smul _ (inv_nonneg.mpr hm.le), squareMass_smul]

/-- On the nonzero rest-frame added mark, there is one inverse soft ratio.
The amplitude before the soft-leg integration has degree two in mass. -/
theorem exists_marked_rest_tree_bound (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ b : ℕ, ∀ (A : CollisionData) (p : Shell 2) (q : Shell 3)
      (a : Fin 3) (i : Spins 2) (j : Spins 3) (m : ℝ),
      0 < m → total p = (m, 0) → total q = (m, 0) → A.Rs ≤ 1/2 →
      markedWindow A c p q a ≠ 0 →
      ‖treeEntry c p q i j‖ ≤
        C * m^2 * (1 + Real.log (1 / (c.vertex * m))) ^ b / markedRho p q a := by
  obtain ⟨C, hC, b, htree⟩ := exists_five_tree_le_one_softPole c 6 (by norm_num)
    (by decide : Fintype.card I₅ = 5)
  refine ⟨C, hC, b, ?_⟩
  intro A p q a i j m hm hp hq hsmall hn
  let ℓ := 1 + Real.log (1 / (c.vertex * m))
  let ρ := markedRho p q a
  let p₁ : Shell 2 := m⁻¹ • p
  let q₁ : Shell 3 := m⁻¹ • q
  let k := signedLegs p₁ q₁
  let u : I₅ → Mode := Sum.elim (fun l => basisMode (p₁ l) (i l))
    (fun l => basisMode (q₁ l) (j l))
  have hpm : 0 < invariantMass (total p) := by
    rw [hp, invariantMass_rest m hm.le]
    exact hm
  have hcon : total p = total q := hp.trans hq.symm
  have hreg := markedWindow_rest_regular A c p q a hcon hpm hn
  dsimp only at hreg
  simp only [hp, rest_at_rest m hm, nullVec] at hreg
  obtain ⟨hpn, hqn, hpair⟩ := hreg
  obtain ⟨hℓ, hρ, hρ₁, hden⟩ := marked_pair_mass_lower A c p q a hm hp hq hsmall hn
  have hp₁ : total p₁ = (1, 0) := by
    dsimp only [p₁]
    rw [total_smul _ (inv_nonneg.mpr hm.le), hp]
    simp [hm.ne']
  have hq₁ : total q₁ = (1, 0) := by
    dsimp only [q₁]
    rw [total_smul _ (inv_nonneg.mpr hm.le), hq]
    simp [hm.ne']
  have hU (l : I₅) : CovariantScreen (k l) (u l).1 :=
    signed_basisMode_covariantScreen p₁ q₁ i j
      (fun l => smul_ne_zero (inv_ne_zero hm.ne') (hpn l))
      (fun l => smul_ne_zero (inv_ne_zero hm.ne') (hqn l)) l
  have hfree (l : I₅) : wardEuler c k (jetSeed u) {l} = 0 :=
    seedEuler_null c k u l (signedLegs_null_on_pairTriple p₁ q₁ l)
      (hU l).1 (hU l).2.1 (hU l).2.2
  have hk : ∑ l, k l = 0 := by
    dsimp only [k]
    rw [signedLegs_sum_eq, hp₁, hq₁, sub_self]
  have hs (B : Finset I₅) : squareMass k B = (m⁻¹)^2 * squareMass (signedLegs p q) B :=
    inv_mul_dilate p q m hm B
  have hpair₁ (B : Finset I₅) (hB : B.card = 2) : squareMass k B ≠ 0 := by
    rw [hs]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hm.ne')) (hpair B hB)
  have hinv (B : PairSlot I₅) : |(squareMass k B.val)⁻¹| ≤
      8 * ℓ * (if Sum.inr a ∈ B.val then ρ⁻¹ else 1) := by
    let f := if Sum.inr a ∈ B.val then ρ else 1
    have hf : 0 < f := by dsimp [f]; split <;> positivity
    have hdenB : m^2 * f / (8 * ℓ) ≤ |squareMass (signedLegs p q) B.val| := hden B.val B.property
    have hscale : 0 ≤ (m⁻¹)^2 := sq_nonneg _
    have hsc := mul_le_mul_of_nonneg_left hdenB hscale
    have hfactor : (m⁻¹)^2 * (m^2 * f / (8 * ℓ)) = f / (8 * ℓ) := by
      field_simp [hm.ne']
    rw [hfactor, ← abs_of_nonneg hscale, ← abs_mul, ← hs] at hsc
    have he : (f / (8 * ℓ))⁻¹ = 8 * ℓ * (if Sum.inr a ∈ B.val then ρ⁻¹ else 1) := by
      rw [inv_div, div_eq_mul_inv]
      dsimp only [f]
      split <;> simp
    rw [abs_inv, ← he]
    exact inv_anti₀ (by positivity) hsc
  have hT (l : I₅) (a' b' : Index) : ‖(u l).1 a' b'‖ ≤ 6 := by
    cases l <;> exact basisMode_metric_norm_le _ _ _ _
  have hS (l : I₅) : ‖(u l).2‖ ≤ 6 := by
    cases l <;> exact basisMode_scalar_norm_le _ _
  have h := htree k u (Sum.inr a) ℓ ρ hℓ hρ (hρ₁.le.trans (by norm_num)) hk
    (fun l => (hU l).1) hfree hpair₁ hT hS (derivativeMultiplier_signed_norm_le p₁ q₁ hp₁ hq₁) hinv
  have he : treeEntry c p₁ q₁ i j = tree c k u := rfl
  have hs₁ : m • p₁ = p := by simp [p₁, smul_smul, hm.ne']
  have hs₂ : m • q₁ = q := by simp [q₁, smul_smul, hm.ne']
  have hd := treeEntry_dilate c m hm p₁ q₁ i j
  rw [hs₁, hs₂, he] at hd
  change ‖treeEntry c p q i j‖ ≤ C * m^2 * ℓ^b / ρ
  rw [hd, norm_smul, Real.norm_of_nonneg (sq_nonneg m)]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg m)).trans_eq (by ring)

end QG.Scalar.Scattering
