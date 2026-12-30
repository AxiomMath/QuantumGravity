import QG.Oscillator.Weights

/-! Normalized multi-index ladders and selected matrix units on the Hermite core. -/

noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace QG.Oscillator
open ScalarModel

variable {n : ℕ} {hbar : ℝ} {H : Hilbert}

private def occupationPowers {M : Type*} [Monoid M] (A : Fin n → M)
    (hc : ∀ i j, Commute (A i) (A j)) (m : Occupation n) : M :=
  Finset.univ.noncommProd (fun i => A i ^ m i) (fun i _ j _ _ => (hc i j).pow_pow _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem occupationPowers_add {M : Type*} [Monoid M] (A : Fin n → M)
    (hc : ∀ i j, Commute (A i) (A j)) (m k : Occupation n) :
    occupationPowers A hc (m + k) = occupationPowers A hc m * occupationPowers A hc k := by
  unfold occupationPowers
  rw [← Finset.noncommProd_mul_distrib (comm_gf := fun i _ j _ _ => (hc i j).pow_pow _ _)]
  exact Finset.noncommProd_congr rfl (fun i _ => pow_add _ _ _) _

set_option backward.isDefEq.respectTransparency false in
private theorem occupationPowers_step {M : Type*} [Monoid M] (A : Fin n → M)
    (hc : ∀ i j, Commute (A i) (A j)) (i : Fin n) :
    occupationPowers A hc (step i) = A i := by
  unfold occupationPowers
  rw [← Finset.mul_noncommProd_erase _ (Finset.mem_univ i)]
  rw [Finset.noncommProd_eq_pow_card _ _ _ 1]
  · simp
  · intro j hj
    simp [(Finset.mem_erase.mp hj).1]

set_option backward.isDefEq.respectTransparency false in
private theorem occupationPowers_zero {M : Type*} [Monoid M] (A : Fin n → M)
    (hc : ∀ i j, Commute (A i) (A j)) :
    occupationPowers A hc 0 = 1 := by
  unfold occupationPowers
  rw [Finset.noncommProd_eq_pow_card _ _ _ 1]
  · simp
  · simp

private def multiFactorial (m : Occupation n) : ℝ := ∏ i, ((m i).factorial : ℝ)

private theorem multiFactorial_pos (m : Occupation n) : 0 < multiFactorial m :=
  Finset.prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos (m i)

private theorem multiFactorial_step (m : Occupation n) (i : Fin n) :
    multiFactorial (m + step i) = (m i + 1 : ℝ) * multiFactorial m := by
  unfold multiFactorial
  rw [← Finset.mul_prod_erase _ (fun j => (((m + step i) j).factorial : ℝ)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => ((m j).factorial : ℝ)) (Finset.mem_univ i)]
  have he : (∏ j ∈ Finset.univ.erase i, (((m + step i) j).factorial : ℝ)) =
      ∏ j ∈ Finset.univ.erase i, ((m j).factorial : ℝ) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [(Finset.mem_erase.mp hj).1]
  rw [he]
  simp [Nat.factorial_succ, mul_assoc]

private def normalizedPowers (A : Fin n → Module.End ℂ (CorePoly n))
    (hc : ∀ i j, Commute (A i) (A j)) (m : Occupation n) : Module.End ℂ (CorePoly n) :=
  (((Real.sqrt (multiFactorial m))⁻¹ : ℝ) : ℂ) • occupationPowers A hc m

private theorem normalizedPowers_zero (A : Fin n → Module.End ℂ (CorePoly n))
    (hc : ∀ i j, Commute (A i) (A j)) : normalizedPowers A hc 0 = 1 := by
  simp [normalizedPowers, occupationPowers_zero, multiFactorial]

private theorem normalizedPowers_scalar_step (m : Occupation n) (i : Fin n) :
    (((Real.sqrt (multiFactorial (m + step i)))⁻¹ : ℝ) : ℂ) =
      (((Real.sqrt (m i + 1))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (multiFactorial m))⁻¹ : ℝ) : ℂ) := by
  rw [multiFactorial_step, Real.sqrt_mul (by positivity), mul_inv, Complex.ofReal_mul]

/-- The product of creator powers divided by the square root of the multi-index factorial. -/
def raiseMulti (hbar : ℝ) (m : Occupation n) : Module.End ℂ (CorePoly n) :=
  normalizedPowers (create hbar) (fun i j => create_commute i j) m

/-- The product of annihilator powers divided by the square root of the multi-index factorial. -/
def lowerMulti (hbar : ℝ) (m : Occupation n) : Module.End ℂ (CorePoly n) :=
  normalizedPowers (annihilate hbar) (fun i j => by
    change annihilate hbar i * annihilate hbar j = annihilate hbar j * annihilate hbar i
    apply LinearMap.ext
    intro p
    exact annihilate_commute (hbar := hbar) i j p) m

@[simp] theorem raiseMulti_zero : raiseMulti hbar (0 : Occupation n) = 1 :=
  normalizedPowers_zero _ _

@[simp] theorem lowerMulti_zero : lowerMulti hbar (0 : Occupation n) = 1 :=
  normalizedPowers_zero _ _

theorem raiseMulti_step (m : Occupation n) (i : Fin n) :
    raiseMulti hbar (m + step i) =
      (((Real.sqrt (m i + 1))⁻¹ : ℝ) : ℂ) • (create hbar i * raiseMulti hbar m) := by
  unfold raiseMulti normalizedPowers
  rw [normalizedPowers_scalar_step, add_comm m (step i), occupationPowers_add,
    occupationPowers_step, mul_smul_comm, smul_smul]

theorem lowerMulti_step (m : Occupation n) (i : Fin n) :
    lowerMulti hbar (m + step i) =
      (((Real.sqrt (m i + 1))⁻¹ : ℝ) : ℂ) • (lowerMulti hbar m * annihilate hbar i) := by
  unfold lowerMulti normalizedPowers
  rw [normalizedPowers_scalar_step, occupationPowers_add, occupationPowers_step,
    smul_mul_assoc, smul_smul]

variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

theorem core_raiseMulti_inner (m : Occupation n) (p q : CorePoly n) :
    ⟪core hh U (raiseMulti hbar m p), core hh U q⟫_ℂ =
      ⟪core hh U p, core hh U (lowerMulti hbar m q)⟫_ℂ := by
  induction m using occupation_induction generalizing p q with
  | zero => simp
  | succ m i ih =>
    simp only [raiseMulti_step, lowerMulti_step, LinearMap.smul_apply, Module.End.mul_apply,
      map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [core_create_inner hh U, ih]

/-- The real coefficient for raising from occupation `k` by `m`. -/
def raiseFactor (k m : Occupation n) : ℝ :=
  Real.sqrt (∏ i, (Nat.choose (k i + m i) (m i) : ℝ))

/-- The real coefficient for lowering occupation `k` by `m`. -/
def lowerFactor (k m : Occupation n) : ℝ :=
  Real.sqrt (∏ i, (Nat.choose (k i) (m i) : ℝ))

@[simp] theorem raiseFactor_zero_right (k : Occupation n) : raiseFactor k 0 = 1 := by
  simp [raiseFactor]

@[simp] theorem raiseFactor_zero_left (m : Occupation n) : raiseFactor 0 m = 1 := by
  simp [raiseFactor]

@[simp] theorem lowerFactor_self (m : Occupation n) : lowerFactor m m = 1 := by
  simp [lowerFactor]

theorem raiseFactor_pos (k m : Occupation n) : 0 < raiseFactor k m :=
  Real.sqrt_pos.mpr (Finset.prod_pos fun i _ => by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left (m i) (k i)))

theorem lowerFactor_eq_raiseFactor {k m : Occupation n} (hm : m ≤ k) :
    lowerFactor k m = raiseFactor (k - m) m := by
  unfold lowerFactor raiseFactor
  simp only [Pi.sub_apply, Nat.sub_add_cancel (hm _)]

theorem lowerFactor_pos {k m : Occupation n} (hm : m ≤ k) : 0 < lowerFactor k m := by
  rw [lowerFactor_eq_raiseFactor hm]
  exact raiseFactor_pos _ _

private theorem raiseFactor_step (k m : Occupation n) (i : Fin n) :
    raiseFactor k (m + step i) =
      ((Real.sqrt (m i + 1))⁻¹ : ℝ) * raiseFactor k m * Real.sqrt ((k + m) i + 1) := by
  have hchoose (a b : ℕ) :
      (Nat.choose (a + (b + 1)) (b + 1) : ℝ) =
        (Nat.choose (a + b) b : ℝ) * ((a + b : ℕ) + 1 : ℝ) / (b + 1 : ℝ) := by
    apply (eq_div_iff (by positivity)).mpr
    have hnat : (a + (b + 1)).choose (b + 1) * (b + 1) =
        (a + b).choose b * (a + b + 1) := by
      have h := Nat.choose_succ_right_eq (a + (b + 1)) b
      rw [show a + (b + 1) - b = a + 1 by omega] at h
      rw [← Nat.add_assoc] at h
      have hh := Nat.choose_mul_succ_eq (a + b) b
      rw [show a + b + 1 - b = a + 1 by omega] at hh
      rw [← Nat.add_assoc]
      exact h.trans hh.symm
    exact_mod_cast hnat
  have hp : (∏ j, (Nat.choose (k j + (m + step i) j) ((m + step i) j) : ℝ)) =
      (∏ j, (Nat.choose (k j + m j) (m j) : ℝ)) * (((k + m) i : ℝ) + 1) /
        ((m i : ℝ) + 1) := by
    rw [← Finset.mul_prod_erase _
      (fun j => (Nat.choose (k j + (m + step i) j) ((m + step i) j) : ℝ)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase _
        (fun j => (Nat.choose (k j + m j) (m j) : ℝ)) (Finset.mem_univ i)]
    have he : (∏ j ∈ Finset.univ.erase i,
        (Nat.choose (k j + (m + step i) j) ((m + step i) j) : ℝ)) =
        ∏ j ∈ Finset.univ.erase i, (Nat.choose (k j + m j) (m j) : ℝ) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [(Finset.mem_erase.mp hj).1]
    rw [he, Pi.add_apply, step_self, hchoose, div_mul_eq_mul_div]
    congr 1
    rw [Pi.add_apply, mul_right_comm]
  unfold raiseFactor
  rw [hp, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
  ring

theorem raiseMulti_unitPoly (k m : Occupation n) :
    raiseMulti hbar m (unitPoly hh U k) = (raiseFactor k m : ℂ) • unitPoly hh U (k + m) := by
  induction m using occupation_induction with
  | zero => simp
  | succ m i ih =>
    rw [raiseMulti_step, LinearMap.smul_apply, Module.End.mul_apply, ih, map_smul,
      unitPoly_create, raiseFactor_step, Complex.ofReal_mul, Complex.ofReal_mul,
      add_assoc, smul_smul, smul_smul, mul_assoc]

theorem lowerMulti_unitPoly {k m : Occupation n} (hm : m ≤ k) :
    lowerMulti hbar m (unitPoly hh U k) = (lowerFactor k m : ℂ) • unitPoly hh U (k - m) := by
  induction m using occupation_induction generalizing k with
  | zero => simp [lowerFactor]
  | succ m i ih =>
    have hm' : m ≤ k - step i := le_tsub_of_add_le_right hm
    have he : k - step i - m = k - (m + step i) := by rw [tsub_tsub, add_comm (step i) m]
    have hk : k i = ((k - (m + step i)) + m) i + 1 := by
      have h := congrFun (tsub_add_cancel_of_le hm) i
      simpa [Pi.add_apply, add_assoc] using h.symm
    rw [lowerMulti_step, LinearMap.smul_apply, Module.End.mul_apply, unitPoly_annihilate,
      map_smul, ih hm', lowerFactor_eq_raiseFactor hm', lowerFactor_eq_raiseFactor hm, he,
      raiseFactor_step, Complex.ofReal_mul, Complex.ofReal_mul, smul_smul, smul_smul]
    congr 1
    rw [hk, Nat.cast_add, Nat.cast_one]
    ring

theorem lowerMulti_unitPoly_of_not_le {k m : Occupation n} (hm : ¬ m ≤ k) :
    lowerMulti hbar m (unitPoly hh U k) = 0 := by
  induction m using occupation_induction generalizing k with
  | zero => exact (hm bot_le).elim
  | succ m i ih =>
    rw [lowerMulti_step, LinearMap.smul_apply, Module.End.mul_apply, unitPoly_annihilate, map_smul]
    by_cases hi : k i = 0
    · simp [hi]
    · have hs : step i ≤ k := step_le (Nat.pos_of_ne_zero hi)
      have hs' : ¬ m ≤ k - step i := fun h => hm ((le_tsub_iff_right hs).mp h)
      rw [ih hs', smul_zero, smul_zero]

theorem level_add (a b : Occupation n) : level (a + b) = level a + level b := by
  simp [level, Finset.sum_add_distrib]

theorem level_sub {k m : Occupation n} (hm : m ≤ k) :
    level (k - m) = level k - level m := by
  have h := congrArg level (tsub_add_cancel_of_le hm)
  rw [level_add] at h
  omega

theorem level_mono {k m : Occupation n} (hm : m ≤ k) : level m ≤ level k :=
  Finset.sum_le_sum fun i _ => hm i

theorem level_eq_zero {k : Occupation n} (h : level k = 0) : k = 0 := by
  funext i
  exact Nat.eq_zero_of_le_zero (h ▸ occupation_le_level k i)

theorem raiseFactor_le_input (k m : Occupation n) :
    raiseFactor k m ≤ (1 + (level k : ℝ)) ^ level m := by
  have hn : (∏ i, Nat.choose (k i + m i) (m i)) ≤ (1 + level k) ^ level m := by
    change _ ≤ (1 + level k) ^ (∑ i, m i)
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod
    intro i _
    exact (Nat.choose_add_le_add_one_pow (k i) (m i)).trans
      (Nat.pow_le_pow_left (by have h := occupation_le_level k i; omega) _)
  have hp : (∏ i, (Nat.choose (k i + m i) (m i) : ℝ)) ≤
      (1 + (level k : ℝ)) ^ level m := by
    exact_mod_cast hn
  have hbase : 1 ≤ 1 + (level k : ℝ) := le_add_of_nonneg_right (by positivity)
  exact (Real.sqrt_le_sqrt hp).trans (Real.sqrt_le_self_iff.mpr (Or.inr (one_le_pow₀ hbase)))

theorem lowerFactor_le_input {k m : Occupation n} (hm : m ≤ k) :
    lowerFactor k m ≤ (1 + (level k : ℝ)) ^ level m := by
  rw [lowerFactor_eq_raiseFactor hm]
  refine (raiseFactor_le_input _ _).trans (pow_le_pow_left₀ (by positivity) ?_ _)
  have hk : (level (k - m) : ℝ) ≤ level k := by
    exact_mod_cast level_mono (tsub_le_self : k - m ≤ k)
  linarith

theorem raiseFactor_le (k m : Occupation n) :
    raiseFactor k m ≤ (1 + (level k : ℝ) + (level m : ℝ)) ^ level m :=
  (raiseFactor_le_input k m).trans (pow_le_pow_left₀ (by positivity)
    (le_add_of_nonneg_right (by positivity)) _)

theorem lowerFactor_le {k m : Occupation n} (hm : m ≤ k) :
    lowerFactor k m ≤ (1 + (level k : ℝ) + (level m : ℝ)) ^ level m :=
  (lowerFactor_le_input hm).trans (pow_le_pow_left₀ (by positivity)
    (le_add_of_nonneg_right (by positivity)) _)

/-- A normalized ladder on each side of the same scalar selector. -/
def selectedUnit (p : ℕ → ℝ) (μ ν : Occupation n) : Module.End ℂ (CorePoly n) :=
  raiseMulti hbar μ * weight hh U (fun m => p (level m)) * lowerMulti hbar ν

/-- The coefficient on input `k` when lowering by `ν` is admissible. -/
def selectedUnitFactor (p : ℕ → ℝ) (μ ν k : Occupation n) : ℝ :=
  lowerFactor k ν * p (level k - level ν) * raiseFactor (k - ν) μ

theorem selectedUnitFactor_abs_le {p : ℕ → ℝ} {μ ν k : Occupation n} (hk : ν ≤ k) :
    |selectedUnitFactor p μ ν k| ≤ |p (level k - level ν)| *
      (1 + (level k : ℝ)) ^ (level μ + level ν) := by
  have hlevel : (level (k - ν) : ℝ) ≤ level k := by
    exact_mod_cast level_mono (tsub_le_self : k - ν ≤ k)
  have hraise : raiseFactor (k - ν) μ ≤ (1 + (level k : ℝ)) ^ level μ :=
    (raiseFactor_le_input _ _).trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  unfold selectedUnitFactor
  rw [abs_mul, abs_mul, abs_of_nonneg (lowerFactor_pos hk).le,
    abs_of_nonneg (raiseFactor_pos _ _).le, pow_add]
  calc
    _ ≤ (1 + (level k : ℝ)) ^ level ν * |p (level k - level ν)| *
        (1 + (level k : ℝ)) ^ level μ :=
      mul_le_mul (mul_le_mul_of_nonneg_right (lowerFactor_le_input hk) (abs_nonneg _))
        hraise (raiseFactor_pos _ _).le (by positivity)
    _ = _ := by ring

theorem selectedUnit_unitPoly {p : ℕ → ℝ} {μ ν k : Occupation n} (hk : ν ≤ k) :
    selectedUnit hh U p μ ν (unitPoly hh U k) =
      (selectedUnitFactor p μ ν k : ℂ) • unitPoly hh U (k - ν + μ) := by
  rw [selectedUnit, Module.End.mul_apply, lowerMulti_unitPoly hh U hk, map_smul,
    Module.End.mul_apply, weight_unitPoly, map_smul, raiseMulti_unitPoly, level_sub hk,
    selectedUnitFactor, Complex.ofReal_mul, Complex.ofReal_mul, smul_smul, smul_smul, mul_assoc]

theorem selectedUnit_unitPoly_of_not_le {p : ℕ → ℝ} {μ ν k : Occupation n} (hk : ¬ ν ≤ k) :
    selectedUnit hh U p μ ν (unitPoly hh U k) = 0 := by
  rw [selectedUnit, Module.End.mul_apply, lowerMulti_unitPoly_of_not_le hh U hk, map_zero]

theorem selectedUnit_unitPoly_le {p : ℕ → ℝ} {μ ν k : Occupation n} {r : ℕ}
    (hp : ∀ j ≤ r, p j = if j = 0 then 1 else 0) (hk : level k ≤ r) :
    selectedUnit hh U p μ ν (unitPoly hh U k) =
      if k = ν then unitPoly hh U μ else 0 := by
  classical
  by_cases h : ν ≤ k
  · rw [selectedUnit_unitPoly hh U h, selectedUnitFactor, ← level_sub h]
    by_cases he : k = ν
    · subst k
      simp [hp 0 (Nat.zero_le r)]
    · have hpos : level (k - ν) ≠ 0 := by
        intro hz
        apply he
        simpa [level_eq_zero hz] using (tsub_add_cancel_of_le h).symm
      have hb := (level_mono (tsub_le_self : k - ν ≤ k)).trans hk
      simp [he, hp _ hb, hpos]
  · have he : k ≠ ν := fun he => h (he ▸ le_rfl)
    rw [selectedUnit_unitPoly_of_not_le hh U h, ite_eq_right he]

theorem selectedUnit_unitPoly_gt {p : ℕ → ℝ} {μ ν k : Occupation n} {r : ℕ}
    (hν : level ν ≤ r) (hp : ∀ j ≤ r, p j = if j = 0 then 1 else 0) (hk : r < level k) :
    selectedUnit hh U p μ ν (unitPoly hh U k) = 0 ∨
      (ν ≤ k ∧ r < level k - level ν ∧ r < level (k - ν + μ) ∧
        selectedUnit hh U p μ ν (unitPoly hh U k) =
          (selectedUnitFactor p μ ν k : ℂ) • unitPoly hh U (k - ν + μ)) := by
  by_cases h : ν ≤ k
  · by_cases hb : level (k - ν) ≤ r
    · left
      have hn : level k - level ν ≠ 0 := by omega
      rw [selectedUnit_unitPoly hh U h, selectedUnitFactor,
        hp _ ((level_sub h) ▸ hb), ite_eq_right hn, mul_zero, zero_mul, Complex.ofReal_zero, zero_smul]
    · exact Or.inr ⟨h, by rw [← level_sub h]; omega, by rw [level_add]; omega,
        selectedUnit_unitPoly hh U h⟩
  · exact Or.inl (selectedUnit_unitPoly_of_not_le hh U h)

end QG.Oscillator
