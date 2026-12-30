import QG.Scalar.Measurements.Area.Exterior.ScreenPairs
import QG.Scalar.Measurements.Area.LowBlock.CartesianSplit
import QG.Scalar.Measurements.Area.LowBlock.HarmonicLift
import QG.Scalar.Measurements.Area.LowBlock.Substitute

/-! A joint Cartesian polynomial for the original marked pair contraction. -/

noncomputable section

open Finset MvPolynomial QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Scalar.Barriers Set
open QG.Scalar.Evaporation.TerminalPhysicalReflection (angularParity)
open scoped ComplexConjugate Polynomial

namespace QG.Scalar.Measurements.Area.LowBlock

def jointDegree (m : ℕ) : ℕ := 4*m^5+2*m+20

def jointValue (j : ModeIndex) (Q : ℝ[X]) (h : Component) (k x : Space3) : ℝ :=
  ‖k‖^(harmonicLiftDegree j) * Q.eval (‖k‖^2) *
    (match h with
      | .inr _ => 4*‖k‖^4*Exterior.tensorQuadratic j k x
      | .inl (i,l) => 2*x i*x l*angularFiber modes j (‖k‖⁻¹ • k) sc)

private def radialQ (Q : ℝ[X]) : PairPolynomial :=
  ∑ n ∈ range (Q.natDegree+1), C (Q.coeff n) * (normPoly closingX)^n

private theorem eval_radialQ (Q : ℝ[X]) (x y : Space3) :
    eval (pairPoint x y) (radialQ Q) = Q.eval (‖-x-y‖^2) := by
  rw [Polynomial.eval_eq_sum_range]
  simp [radialQ, eval_normPoly closingX (pairPoint x y) _ (eval_closingX x y)]

private theorem radialQ_degree (Q : ℝ[X]) : (radialQ Q).totalDegree ≤ 2*Q.natDegree := by
  apply totalDegree_finsetSum_le
  intro n hn
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  exact (totalDegree_pow _ _).trans (by
    have hd := Nat.mul_le_mul_left n (normPoly_degree closingX closingX_degree)
    rw [Nat.mul_comm n 2] at hd
    exact hd.trans (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ (mem_range.mp hn))))

private def liftedPair (P : Component → MvPolynomial Axis ℝ) (i l : Axis) (a : Component) :
    PairPolynomial := leftX i * leftX l * bind₁ closingX (P a)

private theorem liftedPair_degree {P : Component → MvPolynomial Axis ℝ} {d : ℕ}
    (hP : ∀ a, (P a).totalDegree ≤ d) (i l : Axis) (a : Component) :
    (liftedPair P i l a).totalDegree ≤ 2+d := by
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
  · exact (totalDegree_mul _ _).trans (by simp [leftX,totalDegree_X])
  · simpa using (totalDegree_substitute (P a) closingX closingX_degree).trans (by simpa using hP a)

private def jointPoly (P : Component → MvPolynomial Axis ℝ) (Q : ℝ[X]) (h : Component) :
    PairPolynomial := radialQ Q *
      (match h with
        | .inr _ => C 4 * (normPoly closingX)^2 * ∑ i, ∑ l, liftedPair P i l (tt i l)
        | .inl (i,l) => C 2 * liftedPair P i l sc)

private theorem jointPoly_degree {P : Component → MvPolynomial Axis ℝ} {d : ℕ}
    (hP : ∀ a, (P a).totalDegree ≤ d) (Q : ℝ[X]) (h : Component) :
    (jointPoly P Q h).totalDegree ≤ 2*Q.natDegree + (6+d) := by
  refine (totalDegree_mul _ _).trans (Nat.add_le_add (radialQ_degree Q) ?_)
  cases h with
  | inl il =>
    obtain ⟨i,l⟩ := il
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (liftedPair_degree hP i l sc).trans (by omega)
  | inr a =>
    have hrad : (C 4 * (normPoly closingX)^2).totalDegree ≤ 4 := by
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (normPoly_degree _ closingX_degree))
    have hsum : (∑ i : Axis, ∑ l : Axis, liftedPair P i l (tt i l)).totalDegree ≤ 2+d := by
      apply totalDegree_finsetSum_le
      intro i _
      apply totalDegree_finsetSum_le
      exact fun l _ => liftedPair_degree hP i l (tt i l)
    exact (totalDegree_mul _ _).trans ((Nat.add_le_add hrad hsum).trans (by omega))

private theorem eval_liftedPair (P : Component → MvPolynomial Axis ℝ) (x y : Space3)
    (i l : Axis) (a : Component) :
    eval (pairPoint x y) (liftedPair P i l a) =
      x i * x l * polynomialFunction (P a) (-x-y) := by
  rw [liftedPair,map_mul,map_mul,eval_substitute]
  simp_rw [eval_closingX]
  simp only [leftX,eval_X,pairPoint,Sum.elim_inl,polynomialFunction]

private def liftedValue (P : Component → MvPolynomial Axis ℝ) (Q : ℝ[X])
    (h : Component) (k x : Space3) : ℝ := Q.eval (‖k‖^2) *
      (match h with
        | .inr _ => 4*‖k‖^4*∑ i, ∑ l, x i*x l*polynomialFunction (P (tt i l)) k
        | .inl (i,l) => 2*x i*x l*polynomialFunction (P sc) k)

private theorem eval_jointPoly (P : Component → MvPolynomial Axis ℝ) (Q : ℝ[X])
    (h : Component) (x y : Space3) :
    eval (pairPoint x y) (jointPoly P Q h) = liftedValue P Q h (-x-y) x := by
  unfold jointPoly liftedValue
  rw [map_mul,eval_radialQ]
  cases h with
  | inl il =>
    obtain ⟨i,l⟩ := il
    simp only [map_mul,eval_C,eval_liftedPair]
    ring
  | inr a =>
    simp only [map_mul,map_sum,map_pow,eval_C,eval_liftedPair,
      eval_normPoly closingX (pairPoint x y) _ (eval_closingX x y)]
    ring

private theorem liftedValue_eq_jointValue {j : ModeIndex} {P : Component → MvPolynomial Axis ℝ}
    (he : ∀ a k, k ≠ 0 → polynomialFunction (P a) k =
      ‖k‖^(harmonicLiftDegree j)*angularFiber modes j (‖k‖⁻¹ • k) a)
    (Q : ℝ[X]) (h : Component) {k : Space3} (hk : k ≠ 0) (x : Space3) :
    liftedValue P Q h k x = jointValue j Q h k x := by
  unfold liftedValue jointValue
  cases h with
  | inl il =>
    obtain ⟨i,l⟩ := il
    simp only [he _ _ hk]
    ring
  | inr a =>
    have hs : (∑ i : Axis, ∑ l : Axis, x i*x l*polynomialFunction (P (tt i l)) k) =
        ‖k‖^(harmonicLiftDegree j)*Exterior.tensorQuadratic j k x := by
      unfold Exterior.tensorQuadratic
      simp only [he _ _ hk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [hs]
    ring

private theorem jointPoly_parity {j : ModeIndex} {P : Component → MvPolynomial Axis ℝ}
    (hP : ∀ a, (P a).IsHomogeneous (harmonicLiftDegree j))
    (Q : ℝ[X]) (h : Component) (x y : Space3) :
    eval (pairPoint (-x) (-y)) (jointPoly P Q h) =
      angularParity j * eval (pairPoint x y) (jointPoly P Q h) := by
  rw [eval_jointPoly,eval_jointPoly,show -(-x)-(-y) = -(-x-y) by abel]
  have he (k : Space3) (a : Component) :
      polynomialFunction (P a) (-k) = angularParity j * polynomialFunction (P a) k := by
    rw [← neg_one_smul ℝ k,polynomialFunction_homogeneous (hP a),harmonicLiftDegree_parity]
  unfold liftedValue
  rw [norm_neg]
  cases h with
  | inl il =>
    obtain ⟨i,l⟩ := il
    simp only [PiLp.neg_apply,he]
    ring
  | inr a =>
    have hs : (∑ i : Axis, ∑ l : Axis, (-x) i*(-x) l*polynomialFunction (P (tt i l)) (-(-x-y))) =
        angularParity j * ∑ i : Axis, ∑ l : Axis, x i*x l*polynomialFunction (P (tt i l)) (-x-y) := by
      simp only [PiLp.neg_apply,he,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [hs]
    ring

private theorem box_closing {x y : Space3}
    (hx : ∀ i, x i ∈ Icc (1/2 : ℝ) (3/2)) (hy : ∀ i, y i ∈ Icc (1/2 : ℝ) (3/2)) :
    -x-y ≠ 0 ∧ ‖-x-y‖ ≤ 6 := by
  constructor
  · intro h
    have h0 := congrArg (fun k : Space3 => k (0 : Axis)) h
    change -x 0-y 0 = 0 at h0
    linarith [(hx 0).1,(hy 0).1]
  · have hcoord (i : Axis) : ((-x-y) i)^2 ≤ 9 := by
      change (-x i-y i)^2 ≤ 9
      have ha : |-x i-y i| ≤ 3 := abs_le.mpr
        ⟨by linarith [(hx i).2,(hy i).2],by linarith [(hx i).1,(hy i).1]⟩
      have h := pow_le_pow_left₀ (abs_nonneg _) ha 2
      simpa only [sq_abs,show (3 : ℝ)^2 = 9 by norm_num] using h
    have hnorm : ‖-x-y‖^2 ≤ 27 := by
      rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
      linarith only [hcoord 0,hcoord 1,hcoord 2]
    exact (sq_le_sq₀ (norm_nonneg (-x-y : Space3)) (by norm_num : (0 : ℝ) ≤ 6)).mp
      (hnorm.trans (by norm_num))

private theorem evalQ_bound {m : ℕ} {Q : ℝ[X]} (hQ : Q.natDegree ≤ m^5) {B r : ℝ}
    (hB : 0 ≤ B) (hcoeff : ∀ n, |Q.coeff n| ≤ Real.exp ((m : ℝ)^12)*B)
    (hr : 0 ≤ r) (hr₆ : r ≤ 6) :
    |Q.eval (r^2)| ≤ ((m : ℝ)^5+1) * (Real.exp ((m : ℝ)^12)*B * 36^(m^5)) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hpower (n : ℕ) (hn : n ∈ range (m^5+1)) : (r^2)^n ≤ (36 : ℝ)^(m^5) := by
    have hr₂ : r^2 ≤ (36 : ℝ) := by
      simpa only [show (6 : ℝ)^2 = 36 by norm_num] using (sq_le_sq₀ hr (by norm_num : (0 : ℝ) ≤ 6)).mpr hr₆
    refine (pow_le_pow_left₀ (sq_nonneg r) hr₂ n).trans ?_
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ (mem_range.mp hn))
  calc
    _ ≤ ∑ n ∈ range (m^5+1), (Real.exp ((m : ℝ)^12)*B * 36^(m^5)) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [abs_mul,abs_of_nonneg (pow_nonneg (sq_nonneg r) n)]
      exact mul_le_mul (hcoeff n) (hpower n hn) (by positivity) (by positivity)
    _ = _ := by simp

private theorem jointValue_bound {m : ℕ} {j : ModeIndex} (hj : harmonicLiftDegree j ≤ m)
    {Q : ℝ[X]} (hQ : Q.natDegree ≤ m^5) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hcoeff : ∀ n, |Q.coeff n| ≤ Real.exp ((m : ℝ)^12)*B)
    (hAngular : ∀ u : Angle, ∀ a : Component,
      |angularFiber modes j u.val a| ≤ C*((j.degree : ℝ)+3)^2)
    (h : Component) {x y : Space3}
    (hx : ∀ i, x i ∈ Icc (1/2 : ℝ) (3/2)) (hy : ∀ i, y i ∈ Icc (1/2 : ℝ) (3/2)) :
    |jointValue j Q h (-x-y) x| ≤
      (6^m * (((m : ℝ)^5+1) * (Real.exp ((m : ℝ)^12)*B * 36^(m^5)))) *
        (200000*C*((m : ℝ)+3)^2) := by
  obtain ⟨hk,hr⟩ := box_closing hx hy
  let k : Space3 := -x-y
  let r := ‖k‖
  have hr₀ : 0 < r := norm_pos_iff.mpr hk
  let u : Angle := ⟨r⁻¹ • k,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr₀),inv_mul_cancel₀ hr₀.ne'])⟩
  have hjm : (j.degree : ℝ) ≤ m := by
    exact_mod_cast (show j.degree ≤ m from (by unfold harmonicLiftDegree at hj; omega))
  let A := C*((m : ℝ)+3)^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAng (a : Component) : |angularFiber modes j (r⁻¹ • k) a| ≤ A :=
    (hAngular u a).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) _) hC)
  have hx₂ (i : Axis) : |x i| ≤ 2 := abs_le.mpr ⟨by linarith [(hx i).1],by linarith [(hx i).2]⟩
  have hprod (i l : Axis) (a : Component) :
      |x i*x l*angularFiber modes j (r⁻¹ • k) a| ≤ 4*A := by
    rw [abs_mul,abs_mul]
    have hxy : |x i| * |x l| ≤ 4 := by
      simpa only [show (2 : ℝ)*2 = 4 by norm_num] using
        mul_le_mul (hx₂ i) (hx₂ l) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    exact mul_le_mul hxy (hAng a) (abs_nonneg _) (by norm_num)
  have htensor : |Exterior.tensorQuadratic j k x| ≤ 36*A := by
    unfold Exterior.tensorQuadratic
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Axis, ∑ _l : Axis, (4*A) := by
        apply Finset.sum_le_sum
        intro i _
        refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        exact hprod i l (tt i l)
      _ = _ := by simp [Axis]; ring
  have hcore : |(match h with
      | .inr _ => 4*r^4*Exterior.tensorQuadratic j k x
      | .inl (i,l) => 2*x i*x l*angularFiber modes j (r⁻¹ • k) sc)| ≤ 200000*A := by
    cases h with
    | inl il =>
      obtain ⟨i,l⟩ := il
      change |2*x i*x l*angularFiber modes j (r⁻¹ • k) sc| ≤ 200000*A
      rw [show 2*x i*x l*angularFiber modes j (r⁻¹ • k) sc =
        2*(x i*x l*angularFiber modes j (r⁻¹ • k) sc) by ring,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      exact (mul_le_mul_of_nonneg_left (hprod i l sc) (by norm_num)).trans (by linarith only [hA])
    | inr a =>
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*r^4)]
      have hrpow : r^4 ≤ (6 : ℝ)^4 := pow_le_pow_left₀ hr₀.le hr 4
      have habs := mul_le_mul (mul_le_mul_of_nonneg_left hrpow (by norm_num : (0 : ℝ) ≤ 4))
        htensor (abs_nonneg _) (by positivity : 0 ≤ 4*(6 : ℝ)^4)
      refine habs.trans ?_
      norm_num
      linarith only [hA]
  have hrpow : r^(harmonicLiftDegree j) ≤ (6 : ℝ)^m :=
    (pow_le_pow_left₀ hr₀.le hr _).trans (pow_le_pow_right₀ (by norm_num) hj)
  unfold jointValue
  change |r^(harmonicLiftDegree j) * Q.eval (r^2) * _| ≤ _
  rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hr₀.le _)]
  have hq := evalQ_bound hQ hB hcoeff hr₀.le hr
  rw [show 200000*C*((m : ℝ)+3)^2 = 200000*A by unfold A; ring]
  exact mul_le_mul (mul_le_mul hrpow hq (abs_nonneg _) (by positivity)) hcore
    (abs_nonneg _) (by positivity)

private def jointExponent (m : ℕ) (C : ℝ) : ℝ :=
  6*m+((m : ℝ)^5+1)+(m : ℝ)^12+36*(m : ℝ)^5+200000*C+((m : ℝ)+3)^2

private theorem jointEstimate_le_exp (m : ℕ) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) :
    (6^m * (((m : ℝ)^5+1) * (Real.exp ((m : ℝ)^12)*B * 36^(m^5)))) *
        (200000*C*((m : ℝ)+3)^2) ≤ Real.exp (jointExponent m C)*B := by
  have h6 : (6 : ℝ)^m ≤ Real.exp (6*m) := by
    rw [mul_comm (6 : ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 6]) _
  have h36 : (36 : ℝ)^(m^5) ≤ Real.exp (36*(m : ℝ)^5) := by
    rw [mul_comm (36 : ℝ),← Nat.cast_pow,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 36]) _
  have h_exp (a : ℝ) : a ≤ Real.exp a := by linarith only [Real.add_one_le_exp a]
  calc
    _ = ((6 : ℝ)^m * ((m : ℝ)^5+1) * Real.exp ((m : ℝ)^12) * (36 : ℝ)^(m^5) *
        (200000*C) * ((m : ℝ)+3)^2)*B := by ring
    _ ≤ (Real.exp (6*m) * Real.exp ((m : ℝ)^5+1) * Real.exp ((m : ℝ)^12) *
        Real.exp (36*(m : ℝ)^5) * Real.exp (200000*C) * Real.exp (((m : ℝ)+3)^2))*B := by
      gcongr
      all_goals first | exact h6 | exact h36 | exact h_exp _
    _ = _ := by simp only [← Real.exp_add,jointExponent]

private theorem jointExponent_budget {m : ℕ} {C : ℝ} (hm : 8 ≤ m) (hC : 200000*C ≤ m) :
    100*((jointDegree m : ℝ)+1)^2 + jointExponent m C ≤ (m : ℝ)^18 := by
  have ha : (8 : ℝ) ≤ m := by exact_mod_cast hm
  have ha₁ : (1 : ℝ) ≤ m := by linarith only [ha]
  have h1 (n : ℕ) : (1 : ℝ) ≤ (m : ℝ)^n := one_le_pow₀ ha₁
  have hpow (p q : ℕ) (hpq : p ≤ q) : (m : ℝ)^p ≤ (m : ℝ)^q := pow_le_pow_right₀ ha₁ hpq
  have hD : (jointDegree m : ℝ)+1 ≤ 27*(m : ℝ)^5 := by
    unfold jointDegree
    push_cast
    linarith [h1 5, hpow 1 5 (by decide), pow_one (m : ℝ)]
  have hd₂ := pow_le_pow_left₀ (by positivity : 0 ≤ (jointDegree m : ℝ)+1) hD 2
  have ha₂ : ((m : ℝ)+3)^2 ≤ 16*(m : ℝ)^2 := by
    calc
      _ ≤ (4*(m : ℝ))^2 := pow_le_pow_left₀ (by positivity) (by linarith only [ha₁]) _
      _ = _ := by ring
  have hE : jointExponent m C ≤ 100*(m : ℝ)^12 := by
    unfold jointExponent
    linarith only [hC,ha₂,h1 12,hpow 1 12 (by decide),hpow 2 12 (by decide),hpow 5 12 (by decide),pow_one (m : ℝ)]
  have hD' : 100*((jointDegree m : ℝ)+1)^2 ≤ 72900*(m : ℝ)^12 := by
    calc
      _ ≤ 100*(27*(m : ℝ)^5)^2 := mul_le_mul_of_nonneg_left hd₂ (by norm_num)
      _ = 72900*(m : ℝ)^10 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpow 10 12 (by decide)) (by norm_num)
  have hm₆ : (73000 : ℝ) ≤ (m : ℝ)^6 :=
    (by norm_num : (73000 : ℝ) ≤ (8 : ℝ)^6).trans (pow_le_pow_left₀ (by norm_num) ha _)
  calc
    _ ≤ 73000*(m : ℝ)^12 := by linarith only [hD',hE]
    _ ≤ (m : ℝ)^6*(m : ℝ)^12 := mul_le_mul_of_nonneg_right hm₆ (by positivity)
    _ = _ := by rw [← pow_add]

/-- A real separated expansion with the physical white-slot phase for the full
marked polynomial and a common eventual coefficient budget. -/
theorem exists_jointExpansion : ∃ K : ℕ, ∀ m ≥ K, ∀ (j : ModeIndex),
    harmonicLiftDegree j ≤ m → ∀ (Q : ℝ[X]), Q.natDegree ≤ m^5 → ∀ B : ℝ, 0 ≤ B →
    (∀ n, |Q.coeff n| ≤ Real.exp ((m : ℝ)^12)*B) →
    ∃ c : Component → CartIndex (jointDegree m) → CartIndex (jointDegree m) → ℝ,
      (∀ h a b, |c h a b| ≤ Real.exp ((m : ℝ)^18)*B) ∧ ∀ h x y, -x-y ≠ 0 →
        (∑ a, ∑ b, (c h a b : ℂ)*fourierMonomial a x*fourierMonomial b y) =
          conj (Complex.I*Exterior.whiteSlotAxis j) * (jointValue j Q h (-x-y) x : ℂ) := by
  classical
  obtain ⟨C,hC,hAngular⟩ := exists_angularFiber_sphere_bound
  obtain ⟨K,hK⟩ := exists_nat_ge (200000*C)
  refine ⟨max 8 K, fun m hm j hj Q hQ B hB hcoeff => ?_⟩
  have hm₈ := (le_max_left 8 K).trans hm
  have hCm : 200000*C ≤ m := hK.trans (by exact_mod_cast (le_max_right 8 K).trans hm)
  choose P hP he using (fun a => exists_homogeneous_harmonicLift j a)
  have hdeg (h : Component) : (jointPoly P Q h).totalDegree ≤ jointDegree m := by
    refine (jointPoly_degree (fun a => (hP a).totalDegree_le) Q h).trans ?_
    unfold jointDegree
    omega
  have hbox (h : Component) (x y : Space3)
      (hx : ∀ i, x i ∈ Icc (1/2 : ℝ) (3/2)) (hy : ∀ i, y i ∈ Icc (1/2 : ℝ) (3/2)) :
      |eval (pairPoint x y) (jointPoly P Q h)| ≤ Real.exp (jointExponent m C)*B := by
    rw [eval_jointPoly,liftedValue_eq_jointValue he Q h (box_closing hx hy).1]
    exact (jointValue_bound hj hQ hB hC hcoeff (hAngular j) h hx hy).trans (jointEstimate_le_exp m hB hC)
  choose c hc hvalue using (fun h => exists_fourier_cartesian_expansion j (hdeg h)
    (jointPoly_parity hP Q h) (hbox h))
  refine ⟨c,fun h a b => (hc h a b).trans ?_,fun h x y hk => ?_⟩
  · rw [← mul_assoc,← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (jointExponent_budget hm₈ hCm)) hB
  · rw [hvalue h x y]
    rw [show eval (Sum.elim (fun i => x i) (fun i => y i)) (jointPoly P Q h) =
      jointValue j Q h (-x-y) x by exact (eval_jointPoly P Q h x y).trans (liftedValue_eq_jointValue he Q h hk x)]

end QG.Scalar.Measurements.Area.LowBlock
