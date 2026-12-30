import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! Exact node arithmetic and interpolation certificates for the unit recoil calculation. -/

namespace QG.Scalar.Scattering.RecoilArithmetic
open Polynomial
open scoped Polynomial

/-- The `n` rational nodes `1/(n+1), …, n/(n+1)`, including the 29 recoil nodes. -/
def node {n : ℕ} (i : Fin n) : ℚ := ((i.val : ℚ) + 1) / (n + 1 : ℚ)

theorem node_injective (n : ℕ) : Function.Injective (node : Fin n → ℚ) := by
  intro i j hij
  have hd : (n + 1 : ℚ) ≠ 0 := by positivity
  have hcast : (i.val : ℚ) = j.val := by
    have h := (div_left_inj' hd).mp hij
    exact add_right_cancel h
  exact Fin.ext (by exact_mod_cast hcast)

theorem node_mem_Ioo {n : ℕ} (i : Fin n) : node i ∈ Set.Ioo (0 : ℚ) 1 := by
  have hd : (0 : ℚ) < n + 1 := by positivity
  refine ⟨div_pos (by positivity) hd, (div_lt_one hd).2 ?_⟩
  exact add_lt_add_of_lt_of_le (by exact_mod_cast i.isLt) le_rfl

/-- Pointwise exact rational arithmetic in the product ring of node values. -/
abbrev NodeValues (n : ℕ) := Fin n → ℚ

/-- The simultaneous valuation ring homomorphism. A ring kernel can be specialized to all
nodes by using the product ring, with no expansion of intermediate rational functions. -/
def evalNodes (n : ℕ) : ℚ[X] →+* NodeValues n where
  toFun p i := p.eval (node i)
  map_zero' := funext fun _ => eval_zero
  map_one' := funext fun _ => eval_one
  map_add' _ _ := funext fun _ => eval_add
  map_mul' _ _ := funext fun _ => eval_mul

@[simp] theorem evalNodes_apply {n : ℕ} (p : ℚ[X]) (i : Fin n) :
    evalNodes n p i = p.eval (node i) := rfl

/-- List-based finite summation with a computable enumeration. -/
def finSum {R : Type*} [AddMonoid R] {n : ℕ} (f : Fin n → R) : R :=
  (List.ofFn f).sum

/-- List-based finite multiplication with a computable enumeration. -/
def finProd {R : Type*} [Monoid R] {n : ℕ} (f : Fin n → R) : R :=
  (List.ofFn f).prod

theorem finSum_eq_sum {R : Type*} [AddCommMonoid R] {n : ℕ} (f : Fin n → R) :
    finSum f = ∑ i, f i := List.sum_ofFn

theorem finProd_eq_prod {R : Type*} [CommMonoid R] {n : ℕ} (f : Fin n → R) :
    finProd f = ∏ i, f i := List.prod_ofFn

theorem map_finSum {R S : Type*} [AddCommMonoid R] [AddCommMonoid S]
    (φ : R →+ S) {n : ℕ} (f : Fin n → R) : φ (finSum f) = finSum (fun i => φ (f i)) := by
  simp only [finSum_eq_sum, map_sum]

theorem map_finProd {R S : Type*} [CommMonoid R] [CommMonoid S]
    (φ : R →* S) {n : ℕ} (f : Fin n → R) : φ (finProd f) = finProd (fun i => φ (f i)) := by
  simp only [finProd_eq_prod, map_prod]

/-- Interpret dense coefficients in increasing order of exponent. Trailing zeroes are allowed. -/
noncomputable def toPolynomial : List ℚ → ℚ[X]
  | [] => 0
  | a :: as => C a + X * toPolynomial as

/-- Horner evaluation of dense rational coefficients in any commutative semiring. -/
def evalCoeffs {R : Type*} [CommSemiring R] (φ : ℚ →+* R) (x : R) : List ℚ → R
  | [] => 0
  | a :: as => φ a + x * evalCoeffs φ x as

theorem evalCoeffs_eq_eval₂ {R : Type*} [CommSemiring R] (φ : ℚ →+* R) (x : R)
    (as : List ℚ) : evalCoeffs φ x as = (toPolynomial as).eval₂ φ x := by
  induction as with
  | nil => simp [evalCoeffs, toPolynomial]
  | cons a as ih => simp [evalCoeffs, toPolynomial, ih, eval₂_mul]

/-- Add coefficient lists without reducing away zero coefficients. -/
def addCoeffs : List ℚ → List ℚ → List ℚ
  | [], bs => bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: addCoeffs as bs

/-- The ordinary convolution of two coefficient lists. -/
def mulCoeffs : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: as, bs => addCoeffs (bs.map (a * ·)) (0 :: mulCoeffs as bs)

theorem toPolynomial_addCoeffs (as bs : List ℚ) :
    toPolynomial (addCoeffs as bs) = toPolynomial as + toPolynomial bs := by
  induction as generalizing bs with
  | nil => simp [addCoeffs, toPolynomial]
  | cons a as ih =>
    cases bs with
    | nil => simp [addCoeffs, toPolynomial]
    | cons b bs => simp only [addCoeffs, toPolynomial, map_add, ih]; ring

private theorem toPolynomial_map_mul (a : ℚ) (bs : List ℚ) :
    toPolynomial (bs.map (a * ·)) = C a * toPolynomial bs := by
  induction bs with
  | nil => simp [toPolynomial]
  | cons b bs ih => simp only [List.map_cons, toPolynomial, map_mul, ih]; ring

theorem toPolynomial_mulCoeffs (as bs : List ℚ) :
    toPolynomial (mulCoeffs as bs) = toPolynomial as * toPolynomial bs := by
  induction as with
  | nil => simp [mulCoeffs, toPolynomial]
  | cons a as ih =>
    simp only [mulCoeffs, toPolynomial_addCoeffs, toPolynomial_map_mul, toPolynomial, ih,
      map_zero, zero_add]
    ring

theorem toPolynomial_degree (as : List ℚ) : (toPolynomial as).natDegree ≤ as.length - 1 := by
  induction as with
  | nil => simp [toPolynomial]
  | cons a as ih =>
    cases as with
    | nil => simp [toPolynomial]
    | cons b bs =>
      simp only [toPolynomial, List.length_cons, Nat.add_sub_cancel] at ⊢
      apply (natDegree_add_le _ _).trans
      apply max_le
      · simp
      · have h := natDegree_mul_le_of_le (p := (X : ℚ[X])) (by simp : (X : ℚ[X]).natDegree ≤ 1) ih
        simpa [toPolynomial, Nat.add_comm] using h

/-- Remove the zero coefficients above the highest possible nonzero exponent. -/
def trimCoeffs : List ℚ → List ℚ
  | [] => []
  | a :: as =>
    match trimCoeffs as with
    | [] => if a = 0 then [] else [a]
    | b :: bs => a :: b :: bs

theorem toPolynomial_trimCoeffs (as : List ℚ) :
    toPolynomial (trimCoeffs as) = toPolynomial as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [trimCoeffs]
    cases h : trimCoeffs as with
    | nil =>
      rw [h, toPolynomial] at ih
      rw [toPolynomial, ← ih, mul_zero, add_zero]
      by_cases ha : a = 0 <;> simp [ha, toPolynomial]
    | cons b bs =>
      rw [h] at ih
      exact congrArg (fun q : ℚ[X] => C a + X * q) ih

/-- Compute node values by Horner's rule without constructing a Mathlib polynomial. -/
def evalCoeffNodes (n : ℕ) (as : List ℚ) : NodeValues n :=
  fun i => evalCoeffs (RingHom.id ℚ) (node i) as

theorem evalCoeffNodes_eq (n : ℕ) (as : List ℚ) :
    evalCoeffNodes n as = evalNodes n (toPolynomial as) := by
  funext i
  exact evalCoeffs_eq_eval₂ _ _ _

/-- Exact pointwise equality using only rational equality and a finite list traversal. -/
def checkEq {n : ℕ} (a b : NodeValues n) : Bool :=
  (List.finRange n).all fun i => decide (a i = b i)

theorem checkEq_eq_true {n : ℕ} (a b : NodeValues n) : checkEq a b = true ↔ a = b := by
  simp [checkEq, funext_iff]

/-- A nonzero polynomial cannot vanish at more nodes than its degree. -/
theorem polynomial_zero_of_evalNodes {n : ℕ} {p : ℚ[X]} (hdegree : p.natDegree < n)
    (hvalues : evalNodes n p = 0) : p = 0 := by
  by_contra hp
  let s : Finset ℚ := Finset.univ.image (node : Fin n → ℚ)
  have hsubset : s ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    have h := congrFun hvalues i
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr h)
  have hcard : s.card = n := by
    simp [s, Finset.card_image_of_injective _ (node_injective n)]
  have hle := (Finset.card_le_card hsubset).trans (Multiset.toFinset_card_le _)
  have hbound := hle.trans (card_roots' p)
  omega

/-- Two bounded-degree candidate polynomials agree when their exact node tables agree. -/
theorem polynomial_eq_of_node_tables {n : ℕ} {p q : ℚ[X]}
    (hdegree : (p - q).natDegree < n) {a b : NodeValues n}
    (ha : evalNodes n p = a) (hb : evalNodes n q = b) (hcheck : checkEq a b = true) : p = q := by
  apply sub_eq_zero.mp
  apply polynomial_zero_of_evalNodes hdegree
  rw [map_sub, ha, hb, (checkEq_eq_true a b).mp hcheck, sub_self]

/-- Transfer the rational certificate to a real-valued calculation after clearing its
common polynomial denominator at each point of the requested domain. -/
theorem real_eq_of_node_tables {n : ℕ} {p q den : ℚ[X]} {u v : ℝ → ℝ} {S : Set ℝ}
    (hdegree : (p - q).natDegree < n) {a b : NodeValues n}
    (ha : evalNodes n p = a) (hb : evalNodes n q = b) (hcheck : checkEq a b = true)
    (hden : ∀ x ∈ S, den.eval₂ (algebraMap ℚ ℝ) x ≠ 0)
    (hu : ∀ x ∈ S, den.eval₂ (algebraMap ℚ ℝ) x * u x = p.eval₂ (algebraMap ℚ ℝ) x)
    (hv : ∀ x ∈ S, den.eval₂ (algebraMap ℚ ℝ) x * v x = q.eval₂ (algebraMap ℚ ℝ) x) :
    ∀ x ∈ S, u x = v x := by
  intro x hx
  have hpq := polynomial_eq_of_node_tables hdegree ha hb hcheck
  apply mul_left_cancel₀ (hden x hx)
  rw [hu x hx, hv x hx, hpq]

private theorem toPolynomial_cons_injective {a b : ℚ} {as bs : List ℚ}
    (h : toPolynomial (a :: as) = toPolynomial (b :: bs)) :
    a = b ∧ toPolynomial as = toPolynomial bs := by
  have hc := congrArg (fun p : ℚ[X] => p.coeff 0) h
  have hab : a = b := by simpa [toPolynomial] using hc
  subst b
  simp only [toPolynomial] at h
  exact ⟨rfl, mul_left_cancel₀ X_ne_zero (add_left_cancel h)⟩

private theorem trimCoeffs_eq_nil_of_toPolynomial_zero {as : List ℚ}
    (h : toPolynomial as = 0) : trimCoeffs as = [] := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have he : toPolynomial (a :: as) = toPolynomial [0] := h.trans (by simp [toPolynomial])
    obtain ⟨ha, htail⟩ := toPolynomial_cons_injective he
    simp [trimCoeffs, ha, ih htail]

private theorem trimCoeffs_congr {as bs : List ℚ} (h : toPolynomial as = toPolynomial bs) :
    trimCoeffs as = trimCoeffs bs := by
  induction as generalizing bs with
  | nil => exact (trimCoeffs_eq_nil_of_toPolynomial_zero h.symm).symm
  | cons a as ih =>
    cases bs with
    | nil => exact trimCoeffs_eq_nil_of_toPolynomial_zero h
    | cons b bs =>
      obtain ⟨hab, htail⟩ := toPolynomial_cons_injective h
      simp only [trimCoeffs, hab, ih htail]

/-- Dense rational coefficients with trailing zeroes removed. -/
abbrev DensePoly := {cs : List ℚ // trimCoeffs cs = cs}

namespace DensePoly

/-- Normalize a coefficient list for exact executable ring arithmetic. -/
def ofCoeffs (cs : List ℚ) : DensePoly :=
  ⟨trimCoeffs cs, trimCoeffs_congr (toPolynomial_trimCoeffs cs)⟩

/-- Interpretation of a normalized list as a Mathlib polynomial. -/
noncomputable def interpret (p : DensePoly) : ℚ[X] := toPolynomial p.1

theorem interpret_injective : Function.Injective interpret := by
  intro p q h
  apply Subtype.ext
  have ht := trimCoeffs_congr h
  rwa [p.property, q.property] at ht

@[simp] theorem interpret_ofCoeffs (cs : List ℚ) : interpret (ofCoeffs cs) = toPolynomial cs :=
  toPolynomial_trimCoeffs cs

private def mulDenseCoeffs : List ℚ → List ℚ → List ℚ
  | [], _ | _, [] => []
  | [a], bs => bs.map (a * ·)
  | as, [b] => as.map (b * ·)
  | as, bs => mulCoeffs as bs

private theorem toPolynomial_mulDenseCoeffs (as bs : List ℚ) :
    toPolynomial (mulDenseCoeffs as bs) = toPolynomial as * toPolynomial bs := by
  cases as with
  | nil => simp [mulDenseCoeffs, toPolynomial]
  | cons a as =>
    cases bs with
    | nil => simp [mulDenseCoeffs, toPolynomial]
    | cons b bs =>
      cases as <;> cases bs <;>
        simp [mulDenseCoeffs, toPolynomial, toPolynomial_map_mul, toPolynomial_mulCoeffs, mul_comm] <;> ring

instance : Zero DensePoly := ⟨ofCoeffs []⟩
instance : One DensePoly := ⟨ofCoeffs [1]⟩
instance : Add DensePoly := ⟨fun p q => ofCoeffs (addCoeffs p.1 q.1)⟩
instance : Mul DensePoly := ⟨fun p q => ofCoeffs (mulDenseCoeffs p.1 q.1)⟩
instance : Neg DensePoly := ⟨fun p => ofCoeffs (p.1.map fun a => -a)⟩

private theorem toPolynomial_map_neg (as : List ℚ) :
    toPolynomial (as.map fun a => -a) = -toPolynomial as := by
  induction as with
  | nil => simp [toPolynomial]
  | cons a as ih => simp only [List.map_cons, toPolynomial, map_neg, ih]; ring

@[simp] theorem interpret_zero : interpret (0 : DensePoly) = 0 := by
  change interpret (ofCoeffs []) = 0
  rw [interpret_ofCoeffs]
  rfl

@[simp] theorem interpret_one : interpret (1 : DensePoly) = 1 := by
  change interpret (ofCoeffs [1]) = 1
  simp [toPolynomial]

@[simp] theorem interpret_add (p q : DensePoly) : interpret (p + q) = interpret p + interpret q := by
  change interpret (ofCoeffs (addCoeffs p.1 q.1)) = _
  rw [interpret_ofCoeffs, toPolynomial_addCoeffs]
  rfl

@[simp] theorem interpret_mul (p q : DensePoly) : interpret (p * q) = interpret p * interpret q := by
  change interpret (ofCoeffs (mulDenseCoeffs p.1 q.1)) = _
  rw [interpret_ofCoeffs, toPolynomial_mulDenseCoeffs]
  rfl

@[simp] theorem interpret_neg (p : DensePoly) : interpret (-p) = -interpret p := by
  change interpret (ofCoeffs (p.1.map fun a => -a)) = _
  rw [interpret_ofCoeffs, toPolynomial_map_neg]
  rfl

instance : CommRing DensePoly :=
  CommRing.ofMinimalAxioms
    (fun a b c => interpret_injective (by simp [add_assoc]))
    (fun a => interpret_injective (by simp))
    (fun a => interpret_injective (by simp))
    (fun a b c => interpret_injective (by simp [mul_assoc]))
    (fun a b => interpret_injective (by simp [mul_comm]))
    (fun a => interpret_injective (by simp))
    (fun a b c => interpret_injective (by simp [mul_add]))

/-- A ring map from executable dense polynomials to their mathematical interpretation. -/
noncomputable def interpretHom : DensePoly →+* ℚ[X] where
  toFun := interpret
  map_zero' := interpret_zero
  map_one' := interpret_one
  map_add' := interpret_add
  map_mul' := interpret_mul

@[simp] theorem interpretHom_apply (p : DensePoly) : interpretHom p = interpret p := rfl

/-- Embed rational constants directly as singleton coefficient lists. -/
def const : ℚ →+* DensePoly where
  toFun a := ofCoeffs [a]
  map_zero' := interpret_injective (by simp [toPolynomial])
  map_one' := interpret_injective (by simp [toPolynomial])
  map_add' _ _ := interpret_injective (by simp [toPolynomial])
  map_mul' _ _ := interpret_injective (by simp [toPolynomial])

@[simp] theorem interpret_const (a : ℚ) : interpret (const a) = C a := by
  change interpret (ofCoeffs [a]) = _
  simp [toPolynomial]

/-- The indeterminate in dense representation. -/
def variableX : DensePoly := ofCoeffs [0, 1]

@[simp] theorem interpret_variableX : interpret variableX = X := by
  simp [variableX, toPolynomial]

/-- Evaluate a dense polynomial by Horner's rule. -/
def eval {S : Type*} [CommSemiring S] (φ : ℚ →+* S) (x : S) (p : DensePoly) : S :=
  evalCoeffs φ x p.1

theorem eval_eq_eval₂ {S : Type*} [CommSemiring S] (φ : ℚ →+* S) (x : S) (p : DensePoly) :
    eval φ x p = (interpret p).eval₂ φ x := evalCoeffs_eq_eval₂ φ x p.1

/-- The executable Horner valuation as a ring homomorphism. -/
def evalHom {S : Type*} [CommSemiring S] (φ : ℚ →+* S) (x : S) : DensePoly →+* S where
  toFun := eval φ x
  map_zero' := by simp [eval_eq_eval₂]
  map_one' := by simp [eval_eq_eval₂]
  map_add' _ _ := by simp [eval_eq_eval₂]
  map_mul' _ _ := by simp [eval_eq_eval₂, eval₂_mul]

@[simp] theorem evalHom_apply {S : Type*} [CommSemiring S] (φ : ℚ →+* S) (x : S)
    (p : DensePoly) : evalHom φ x p = eval φ x p := rfl

/-- Compare normalized coefficients directly. -/
def checkEq (p q : DensePoly) : Bool := decide (p.1 = q.1)

theorem checkEq_eq_true (p q : DensePoly) : checkEq p q = true ↔ interpret p = interpret q := by
  simp only [checkEq, decide_eq_true_eq]
  exact ⟨fun h => congrArg toPolynomial h, fun h => congrArg Subtype.val (interpret_injective h)⟩

end DensePoly

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Check the explicitly cleared target numerator at the 29 recoil nodes. -/
example : checkEq (fun i : Fin 29 =>
    let x := node i ^ 2
    let w := (9 * (1 - x) ^ 4 + 8 * x * (1 + x ^ 2)) / (4 * (1 - x) * (1 + x) ^ 2)
    (4 * x * (1 - x) * (1 + x) ^ 6) * w)
    (evalCoeffNodes 29 [0, 0, 9, 0, 8, 0, -4, 0, 56, 0, 118, 0, 56, 0, -4, 0, 8, 0, 9]) = true := by with_unfolding_all rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Check the cleared target numerator directly by dense polynomial arithmetic. -/
example : DensePoly.checkEq (let x := DensePoly.variableX ^ 2
    x * (1 + x) ^ 4 * (9 * (1 - x) ^ 4 + 8 * x * (1 + x ^ 2)))
    (DensePoly.ofCoeffs [0, 0, 9, 0, 8, 0, -4, 0, 56, 0, 118, 0, 56, 0, -4, 0, 8, 0, 9]) = true :=
  by with_unfolding_all rfl

end QG.Scalar.Scattering.RecoilArithmetic
