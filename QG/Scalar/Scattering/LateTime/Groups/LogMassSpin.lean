import QG.Scalar.Scattering.PhaseSpace.PairBoostScreen
import QG.Boson.Boost.Fibre
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Spin transport in the canonical log-mass coordinates. -/

noncomputable section
open scoped BigOperators ComplexConjugate Classical
namespace QG.Scalar.Scattering
open ScalarModel QG.Boson QG.Canonical.LogMass

/-- A spin column is screened in each leg, holding every other spin fixed. -/
def SpinScreened {n : ℕ} (p : Shell n) (v : Spins n → ℂ) : Prop :=
  ∀ (l : Fin n) (i : Spins n), Screen (p l) (fun a => v (Function.update i l a))

abbrev SpinMatrix := Component → Component → ℂ

def spinAction (C : SpinMatrix) (v : Fibre) (a : Component) : ℂ :=
  ∑ b, C b a * v b

def spinProduct {n : ℕ} (C : Fin n → SpinMatrix) (v : Spins n → ℂ)
    (i : Spins n) : ℂ :=
  ∑ j : Spins n, (∏ l, C l (j l) (i l)) * v j

private theorem sum_spin_cons {n : ℕ} {R : Type*} [AddCommMonoid R] (f : Spins (n+1) → R) :
    (∑ i, f i) = ∑ a : Component, ∑ i : Spins n, f (Fin.cons a i) := by
  calc
    _ = ∑ z : Component × Spins n, f (Fin.cons z.1 z.2) :=
      (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Component))
        (fun z => f (Fin.cons z.1 z.2)) f (fun _ => rfl)).symm
    _ = _ := Fintype.sum_prod_type (fun z : Component × Spins n => f (Fin.cons z.1 z.2))

private theorem spinProduct_cons {n : ℕ} (C : Fin (n+1) → SpinMatrix)
    (v : Spins (n+1) → ℂ) (a : Component) (i : Spins n) :
    spinProduct C v (Fin.cons a i) =
      spinAction (C 0)
        (fun b => spinProduct (fun l => C l.succ) (fun j => v (Fin.cons b j)) i) a := by
  rw [spinProduct, sum_spin_cons]
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, spinAction, spinProduct,
    Finset.mul_sum, mul_assoc]

private theorem spinScreened_head {n : ℕ} {p : Shell (n+1)} {v : Spins (n+1) → ℂ}
    (h : SpinScreened p v) (i : Spins n) : Screen (p 0) (fun a => v (Fin.cons a i)) := by
  simpa only [Fin.update_cons_zero] using h 0 (Fin.cons sc i)

private theorem spinScreened_tail {n : ℕ} {p : Shell (n+1)} {v : Spins (n+1) → ℂ}
    (h : SpinScreened p v) (a : Component) :
    SpinScreened (fun l => p l.succ) (fun i => v (Fin.cons a i)) := by
  intro l i
  simpa only [← Fin.cons_update] using h l.succ (Fin.cons a i)

private theorem spinScreened_cons {n : ℕ} {p : Shell (n+1)} {v : Spins (n+1) → ℂ}
    (h₀ : ∀ i : Spins n, Screen (p 0) (fun a => v (Fin.cons a i)))
    (h₁ : ∀ a : Component, SpinScreened (fun l => p l.succ) (fun i => v (Fin.cons a i))) :
    SpinScreened p v := by
  intro l i
  rw [← Fin.cons_self_tail i]
  refine Fin.cases ?_ (fun r => ?_) l
  · simpa only [Fin.update_cons_zero] using h₀ (Fin.tail i)
  · simpa only [← Fin.cons_update] using h₁ (i 0) r (Fin.tail i)

private theorem screen_weighted_sum {α : Type*} [Fintype α] {k : Space3} (c : α → ℂ)
    (v : α → Fibre) (h : ∀ j, Screen k (v j)) :
    Screen k (fun a => ∑ j, c j * v j a) := by
  refine ⟨fun a b => ?_, ?_, fun b => ?_⟩
  · exact Finset.sum_congr rfl fun j _ => congrArg (c j * ·) ((h j).1 a b)
  · rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, fun j => (h j).2.1, mul_zero, Finset.sum_const_zero]
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ j, c j * (∑ a, (k a : ℂ) * v j (tt a b)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      _ = 0 := by simp only [fun j => (h j).2.2 b, mul_zero, Finset.sum_const_zero]

set_option maxHeartbeats 600000 in
private theorem spinProduct_head_screen {n : ℕ} {p : Shell (n+1)}
    (C : Fin (n+1) → SpinMatrix) {v : Spins (n+1) → ℂ}
    (hv : SpinScreened p v) (i : Spins n) :
    Screen (p 0) (fun a => spinProduct (fun l => C l.succ) (fun j => v (Fin.cons a j)) i) := by
  change Screen (p 0) (fun a => ∑ j : Spins n, (∏ l, C l.succ (j l) (i l)) * v (Fin.cons a j))
  have hs (j : Spins n) : Screen (p 0) (fun a => v (Fin.cons a j)) :=
    spinScreened_head hv j
  exact screen_weighted_sum (α := Spins n) (k := p 0) (fun j : Spins n => ∏ l, C l.succ (j l) (i l))
    (fun j a => v (Fin.cons a j)) hs

theorem spinProduct_screen {n : ℕ} {p q : Shell n}
    (C : Fin n → SpinMatrix) {v : Spins n → ℂ} (hv : SpinScreened p v)
    (hC : ∀ l (g : Fibre), Screen (p l) g → Screen (q l) (spinAction (C l) g)) :
    SpinScreened q (spinProduct C v) := by
  induction n with
  | zero => intro l; exact Fin.elim0 l
  | succ n ih =>
    apply spinScreened_cons
    · intro i
      have h := hC 0 _ (spinProduct_head_screen C hv i)
      simpa only [spinProduct_cons] using h
    · intro a
      have hs (b : Component) := ih (fun l => C l.succ) (spinScreened_tail hv b)
        (fun l => hC l.succ)
      intro l i
      simp only [spinProduct_cons, spinAction]
      exact screen_weighted_sum (fun b => C 0 b a) _ (fun b => hs b l i)

def spinPair {n : ℕ} (v w : Spins n → ℂ) : ℂ :=
  ∑ i, conj (v i) * w i

theorem spinProduct_pair {n : ℕ} {p : Shell n}
    (C : Fin n → SpinMatrix) (v : Spins n → ℂ) {w : Spins n → ℂ} (hw : SpinScreened p w)
    (hC : ∀ l (g h : Fibre), Screen (p l) h →
      pairFibre (spinAction (C l) g) (spinAction (C l) h) = pairFibre g h) :
    spinPair (spinProduct C v) (spinProduct C w) = spinPair v w := by
  induction n with
  | zero =>
    simp only [spinPair, spinProduct, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
      Fintype.sum_unique]
  | succ n ih =>
    let V (b : Component) := spinProduct (fun l => C l.succ) (fun j => v (Fin.cons b j))
    let W (b : Component) := spinProduct (fun l => C l.succ) (fun j => w (Fin.cons b j))
    have hhead (i : Spins n) := hC 0 (fun b => V b i) (fun b => W b i)
      (spinProduct_head_screen C hw i)
    have htail (b : Component) := ih (fun l => C l.succ) (fun j => v (Fin.cons b j))
      (spinScreened_tail hw b) (fun l => hC l.succ)
    rw [spinPair, spinPair, sum_spin_cons, sum_spin_cons]
    simp only [spinProduct_cons]
    calc
      _ = ∑ i : Spins n, pairFibre (spinAction (C 0) (fun b => V b i))
          (spinAction (C 0) (fun b => W b i)) := by rw [Finset.sum_comm]; rfl
      _ = ∑ i : Spins n, pairFibre (fun b => V b i) (fun b => W b i) :=
        Finset.sum_congr rfl fun i _ => hhead i
      _ = ∑ b : Component, spinPair (V b) (W b) := by
        change (∑ i : Spins n, ∑ b : Component, conj (V b i) * W b i) =
          ∑ b : Component, ∑ i : Spins n, conj (V b i) * W b i
        exact Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun b _ => htail b

/-- Equal fibre actions on the incoming screen give equal tensor products. -/
theorem spinProduct_congr_screen {n : ℕ} {p : Shell n}
    (C D : Fin n → SpinMatrix) {v : Spins n → ℂ} (hv : SpinScreened p v)
    (h : ∀ l (g : Fibre), Screen (p l) g → spinAction (C l) g = spinAction (D l) g) :
    spinProduct C v = spinProduct D v := by
  induction n with
  | zero =>
    funext i
    simp only [spinProduct, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  | succ n ih =>
    funext i
    rw [← Fin.cons_self_tail i, spinProduct_cons, spinProduct_cons]
    simp only [fun b => ih (fun l => C l.succ) (fun l => D l.succ)
      (spinScreened_tail hv b) (fun l => h l.succ)]
    rw [h 0 _ (spinProduct_head_screen D hv (Fin.tail i))]

private def spinMatrixComp (D C : SpinMatrix) : SpinMatrix :=
  fun c a => ∑ b, D b a * C c b

private theorem spinAction_comp (D C : SpinMatrix) (v : Fibre) :
    spinAction D (spinAction C v) = spinAction (spinMatrixComp D C) v := by
  funext a
  simp only [spinAction, spinMatrixComp, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

private theorem spinProduct_comp {n : ℕ} (D C : Fin n → SpinMatrix) (v : Spins n → ℂ) :
    spinProduct D (spinProduct C v) = spinProduct (fun l => spinMatrixComp (D l) (C l)) v := by
  funext i
  simp only [spinProduct, spinMatrixComp, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_mul, Fintype.prod_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => (Finset.prod_mul_distrib).symm

private theorem spinProduct_fix {n : ℕ} {p : Shell n}
    (C : Fin n → SpinMatrix) {v : Spins n → ℂ} (hv : SpinScreened p v)
    (hC : ∀ l (g : Fibre), Screen (p l) g → spinAction (C l) g = g) :
    spinProduct C v = v := by
  induction n with
  | zero =>
    funext i
    simp only [spinProduct, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
      Fintype.sum_unique]
    exact congrArg v (Subsingleton.elim _ _)
  | succ n ih =>
    funext i
    rw [← Fin.cons_self_tail i, spinProduct_cons]
    have ht (b : Component) := ih (fun l => C l.succ) (spinScreened_tail hv b) (fun l => hC l.succ)
    simp only [ht]
    rw [hC 0 _ (spinScreened_head hv (Fin.tail i))]

private theorem spinAction_componentTransport (A : Lorentz) (k : Space3) (v : Fibre) :
    spinAction (componentTransport A.L k) v = transportFibre A k v := by
  funext a
  rcases a with ⟨i, j⟩ | ⟨⟩
  · rw [spinAction, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have h := transportFibre_tt A k v i j
    change _ = transportFibre A k v (tt i j)
    rw [h]
    simp only [componentTransport, zero_mul, Finset.sum_const_zero, add_zero, tt]
    rfl
  · rw [spinAction, Fintype.sum_sum_type]
    change _ = transportFibre A k v sc
    simp only [transportFibre_scalar, componentTransport, zero_mul, Finset.sum_const_zero,
      zero_add, Fintype.sum_unique, one_mul]
    rfl

/-- Canonical spin transport keeps each leg screened at its transported momentum. -/
theorem transport_lorentz_screen (A : Lorentz) {n : ℕ} {p : Shell n} {v : Spins n → ℂ}
    (hp : ∀ l, p l ≠ 0) (hv : SpinScreened p v) :
    SpinScreened (fun l => momentumMap A (p l)) (transport A.L p v) := by
  apply spinProduct_screen (fun l => componentTransport A.L (p l)) hv
  intro l g hg
  rw [spinAction_componentTransport]
  exact transportFibre_screen A (hp l) hg

/-- The spin pairing is invariant under the canonical tensor transport. -/
theorem transport_lorentz_pair (A : Lorentz) {n : ℕ} {p : Shell n}
    (hp : ∀ l, p l ≠ 0) (v : Spins n → ℂ) {w : Spins n → ℂ} (hw : SpinScreened p w) :
    (∑ i, conj (transport A.L p v i) * transport A.L p w i) = ∑ i, conj (v i) * w i := by
  apply spinProduct_pair (fun l => componentTransport A.L (p l)) v hw
  intro l g h hh
  rw [spinAction_componentTransport, spinAction_componentTransport]
  exact transportFibre_pair A (hp l) hh

/-- The sum of squared complex spin norms is invariant under canonical transport. -/
theorem transport_lorentz_norm_sq (A : Lorentz) {n : ℕ} {p : Shell n} {v : Spins n → ℂ}
    (hp : ∀ l, p l ≠ 0) (hv : SpinScreened p v) :
    (∑ i, ‖transport A.L p v i‖ ^ 2) = ∑ i, ‖v i‖ ^ 2 := by
  have h := congrArg Complex.re (transport_lorentz_pair A hp v hv)
  simpa only [Complex.re_sum, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] using h

/-- Transport back using the inverse Lorentz map at the transported legs. -/
theorem transport_lorentz_inverse (A : Lorentz) {n : ℕ} {p : Shell n} {v : Spins n → ℂ}
    (hp : ∀ l, p l ≠ 0) (hv : SpinScreened p v) :
    transport A.L.symm (fun l => momentumMap A (p l)) (transport A.L p v) = v := by
  let C (l : Fin n) := componentTransport A.L (p l)
  let D (l : Fin n) := componentTransport A.L.symm (momentumMap A (p l))
  change spinProduct D (spinProduct C v) = v
  rw [spinProduct_comp]
  apply spinProduct_fix _ hv
  intro l g hg
  rw [← spinAction_comp]
  change spinAction (componentTransport (inverseBoost A).L (momentumMap A (p l)))
    (spinAction (componentTransport A.L (p l)) g) = g
  rw [spinAction_componentTransport, spinAction_componentTransport]
  exact transportFibre_inverse A (hp l) hg

theorem transport_boostTo_screen (P : Four) (hP : ‖P.2‖ < P.1) {n : ℕ}
    {p : Shell n} {v : Spins n → ℂ} (hp : ∀ l, p l ≠ 0) (hv : SpinScreened p v) :
    SpinScreened (fun l => (boostTo P (nullVec (p l))).2) (transport (boostTo P) p v) :=
  transport_lorentz_screen (pairBoost P hP) hp hv

theorem transport_rest_screen (P : Four) (hP : ‖P.2‖ < P.1) {n : ℕ}
    {p : Shell n} {v : Spins n → ℂ} (hp : ∀ l, p l ≠ 0) (hv : SpinScreened p v) :
    SpinScreened (fun l => (rest P (nullVec (p l))).2) (transport (rest P) p v) :=
  transport_lorentz_screen (inverseBoost (pairBoost P hP)) hp hv

theorem transport_boostTo_norm_sq (P : Four) (hP : ‖P.2‖ < P.1) {n : ℕ}
    {p : Shell n} {v : Spins n → ℂ} (hp : ∀ l, p l ≠ 0) (hv : SpinScreened p v) :
    (∑ i, ‖transport (boostTo P) p v i‖ ^ 2) = ∑ i, ‖v i‖ ^ 2 :=
  transport_lorentz_norm_sq (pairBoost P hP) hp hv

theorem transport_rest_norm_sq (P : Four) (hP : ‖P.2‖ < P.1) {n : ℕ}
    {p : Shell n} {v : Spins n → ℂ} (hp : ∀ l, p l ≠ 0) (hv : SpinScreened p v) :
    (∑ i, ‖transport (rest P) p v i‖ ^ 2) = ∑ i, ‖v i‖ ^ 2 :=
  transport_lorentz_norm_sq (inverseBoost (pairBoost P hP)) hp hv

theorem transport_rest_boostTo_inverse (P : Four) (hP : ‖P.2‖ < P.1) {n : ℕ}
    {p : Shell n} {v : Spins n → ℂ} (hp : ∀ l, p l ≠ 0) (hv : SpinScreened p v) :
    transport (rest P) (fun l => (boostTo P (nullVec (p l))).2)
      (transport (boostTo P) p v) = v :=
  transport_lorentz_inverse (pairBoost P hP) hp hv

theorem transport_boostTo_rest_inverse (P : Four) (hP : ‖P.2‖ < P.1) {n : ℕ}
    {p : Shell n} {v : Spins n → ℂ} (hp : ∀ l, p l ≠ 0) (hv : SpinScreened p v) :
    transport (boostTo P) (fun l => (rest P (nullVec (p l))).2)
      (transport (rest P) p v) = v :=
  transport_lorentz_inverse (inverseBoost (pairBoost P hP)) hp hv

end QG.Scalar.Scattering
