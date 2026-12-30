import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.Exponential

/-! Closure of exponentially accurate polynomial approximation on growing domains. -/

noncomputable section

namespace QG.Scalar.Measurements.Area.LowBlock

open Finset

variable {ι A : Type*}

/-- A polynomial value bound uniform over the parameters and the domain. -/
def PowerBound (D : ℕ → A → Set (ι → ℝ)) (f : A → (ι → ℝ) → ℝ) : Prop :=
  ∃ b K : ℕ, ∀ N ≥ K, ∀ a x, x ∈ D N a → |f a x| ≤ (N : ℝ)^b

/-- At each accuracy exponent `k`, a polynomial degree exponent suffices
uniformly over the growing domain, with coefficients allowed to depend on `a`. -/
def BoxApprox (D : ℕ → A → Set (ι → ℝ)) (f : A → (ι → ℝ) → ℝ) : Prop :=
  PowerBound D f ∧ ∀ k : ℕ, ∃ C K : ℕ, ∀ N ≥ K, ∀ a,
    ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ N^C ∧
      ∀ x ∈ D N a, |MvPolynomial.eval x p-f a x| ≤ Real.exp (-((N : ℝ)^k))

theorem exp_budget {N c k : ℕ} (hN : c+2 ≤ N) :
    (N : ℝ)^c * Real.exp (-((N : ℝ)^(k+2))) ≤ Real.exp (-((N : ℝ)^k)) := by
  have hN' : (c : ℝ)+2 ≤ N := by exact_mod_cast hN
  have hN₀ : (0 : ℝ) ≤ N := by positivity
  have hbase : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  have hpow : (1 : ℝ) ≤ (N : ℝ)^k := one_le_pow₀ (by linarith)
  have hscale : (c : ℝ)*(N : ℝ) ≤ (N : ℝ)^2-1 := by
    nlinarith [mul_nonneg hN₀ (sub_nonneg.mpr hN')]
  calc
    _ ≤ (Real.exp N)^c * Real.exp (-((N : ℝ)^(k+2))) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hN₀ hbase _) (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [pow_add]
      nlinarith only [hscale, mul_le_mul_of_nonneg_right hpow
        (show 0 ≤ (N : ℝ)^2-1 by nlinarith only [hscale, mul_nonneg (Nat.cast_nonneg c) hN₀])]

private theorem atMost_exp_neg {N k : ℕ} (hN : 1 ≤ N) :
    Real.exp (-((N : ℝ)^(k+2))) ≤ Real.exp (-(N : ℝ)) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  apply Real.exp_le_exp.mpr
  exact neg_le_neg (by simpa only [pow_one] using pow_le_pow_right₀ hN' (show 1 ≤ k+2 by omega))

private theorem substitute_degree (p : Polynomial ℝ) (q : MvPolynomial ι ℝ) :
    (∑ j ∈ range (p.natDegree+1), MvPolynomial.C (p.coeff j)*q^j).totalDegree ≤
      p.natDegree*q.totalDegree := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j hj
  calc
    _ ≤ (MvPolynomial.C (p.coeff j) : MvPolynomial ι ℝ).totalDegree + (q^j).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ _ := by
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_right _ (by simpa using hj))

private theorem substitute_eval (p : Polynomial ℝ) (q : MvPolynomial ι ℝ) (x : ι → ℝ) :
    MvPolynomial.eval x (∑ j ∈ range (p.natDegree+1), MvPolynomial.C (p.coeff j)*q^j) =
      p.eval (MvPolynomial.eval x q) := by
  rw [Polynomial.eval_eq_sum_range]
  simp only [map_sum, map_mul, MvPolynomial.eval_C, map_pow, mul_comm]

namespace BoxApprox

variable {D : ℕ → A → Set (ι → ℝ)} {f g : A → (ι → ℝ) → ℝ}

theorem of_exact (hB : PowerBound D f)
    (hf : ∃ C K : ℕ, ∀ N ≥ K, ∀ a, ∃ p : MvPolynomial ι ℝ,
      p.totalDegree ≤ N^C ∧ ∀ x ∈ D N a, MvPolynomial.eval x p = f a x) : BoxApprox D f := by
  obtain ⟨C,K,h⟩ := hf
  refine ⟨hB, fun _ => ⟨C,K,fun N hN a => ?_⟩⟩
  obtain ⟨p,hp,hval⟩ := h N hN a
  exact ⟨p,hp,fun x hx => by rw [hval x hx, sub_self, abs_zero]; exact Real.exp_nonneg _⟩

theorem congr (hf : BoxApprox D f)
    (h : ∀ N a x, x ∈ D N a → f a x = g a x) : BoxApprox D g := by
  obtain ⟨⟨b,K,hB⟩,hf⟩ := hf
  refine ⟨⟨b,K,fun N hN a x hx => h N a x hx ▸ hB N hN a x hx⟩, fun k => ?_⟩
  obtain ⟨C,L,hA⟩ := hf k
  refine ⟨C,L,fun N hN a => ?_⟩
  obtain ⟨p,hp,hval⟩ := hA N hN a
  exact ⟨p,hp,fun x hx => h N a x hx ▸ hval x hx⟩

theorem coordinate (i : ι) (h : PowerBound D (fun _ x => x i)) :
    BoxApprox D (fun _ x => x i) := by
  refine of_exact h ⟨0,0,fun N _ _ => ⟨MvPolynomial.X i, ?_, fun _ _ => MvPolynomial.eval_X _⟩⟩
  simp

theorem parameter (f : A → ℝ) (h : PowerBound D (fun a _ => f a)) :
    BoxApprox D (fun a _ => f a) := by
  refine of_exact h ⟨0,0,fun N _ a => ⟨MvPolynomial.C (f a), ?_, fun _ _ => MvPolynomial.eval_C _⟩⟩
  simp

theorem constant (r : ℝ) : BoxApprox D (fun _ _ => r) := by
  obtain ⟨K,hK⟩ := exists_nat_ge |r|
  exact parameter (fun _ => r) ⟨1,K,fun N hN a x hx => by
    rw [pow_one]
    exact hK.trans (by exact_mod_cast hN)⟩

theorem add (hf : BoxApprox D f) (hg : BoxApprox D g) : BoxApprox D (fun a x => f a x+g a x) := by
  obtain ⟨⟨bf,Lf,hbf⟩, hf⟩ := hf
  obtain ⟨⟨bg,Lg,hbg⟩, hg⟩ := hg
  let b := max bf bg
  refine ⟨⟨b+1,Lf+Lg+2,?_⟩, fun k => ?_⟩
  · intro N hN a x hx
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
    have ha : |f a x| ≤ (N : ℝ)^b := (hbf N (by omega) a x hx).trans (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ N) (le_max_left _ _))
    have hb : |g a x| ≤ (N : ℝ)^b := (hbg N (by omega) a x hx).trans (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ N) (le_max_right _ _))
    refine (abs_add_le _ _).trans ((add_le_add (show |f a x| ≤ (N : ℝ)^b from ha)
      (show |g a x| ≤ (N : ℝ)^b from hb)).trans ?_)
    rw [← two_mul, pow_succ, mul_comm ((N : ℝ)^b)]
    exact mul_le_mul_of_nonneg_right hN' (by positivity)
  · obtain ⟨Cf,Kf,hf⟩ := hf (k+2)
    obtain ⟨Cg,Kg,hg⟩ := hg (k+2)
    refine ⟨max Cf Cg,Kf+Kg+3, fun N hN a => ?_⟩
    obtain ⟨p,hp,hpa⟩ := hf N (by omega) a
    obtain ⟨q,hq,hqa⟩ := hg N (by omega) a
    have hN₀ : 0 < N := by omega
    refine ⟨p+q,(MvPolynomial.totalDegree_add _ _).trans (max_le
      (hp.trans (Nat.pow_le_pow_right hN₀ (le_max_left _ _)))
      (hq.trans (Nat.pow_le_pow_right hN₀ (le_max_right _ _)))), fun x hx => ?_⟩
    rw [map_add, show MvPolynomial.eval x p+MvPolynomial.eval x q-(f a x+g a x) =
      (MvPolynomial.eval x p-f a x)+(MvPolynomial.eval x q-g a x) by ring]
    refine (abs_add_le _ _).trans ((add_le_add (hpa x hx) (hqa x hx)).trans ?_)
    rw [← two_mul]
    exact (mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (N : ℝ)^1 by
      rw [pow_one]; exact_mod_cast (show 2 ≤ N by omega)) (Real.exp_nonneg _)).trans
      (exp_budget (c := 1) (by omega))

theorem neg (hf : BoxApprox D f) : BoxApprox D (fun a x => -f a x) := by
  obtain ⟨⟨b,K,hB⟩,hf⟩ := hf
  refine ⟨⟨b,K,fun N hN a x hx => by rw [abs_neg]; exact hB N hN a x hx⟩, fun k => ?_⟩
  obtain ⟨C,L,hA⟩ := hf k
  refine ⟨C,L,fun N hN a => ?_⟩
  obtain ⟨p,hp,hval⟩ := hA N hN a
  refine ⟨-p, by simpa only [MvPolynomial.totalDegree_neg] using hp, fun x hx => ?_⟩
  rw [map_neg]
  change |-MvPolynomial.eval x p - (-f a x)| ≤ _
  rw [show -MvPolynomial.eval x p - (-f a x) = -(MvPolynomial.eval x p - f a x) by ring,
    abs_neg]
  exact hval x hx

theorem sub (hf : BoxApprox D f) (hg : BoxApprox D g) : BoxApprox D (fun a x => f a x-g a x) :=
  (hf.add hg.neg).congr fun _ _ _ _ => (sub_eq_add_neg _ _).symm

theorem mul (hf : BoxApprox D f) (hg : BoxApprox D g) : BoxApprox D (fun a x => f a x*g a x) := by
  obtain ⟨⟨bf,Lf,hbf⟩, hf⟩ := hf
  obtain ⟨⟨bg,Lg,hbg⟩, hg⟩ := hg
  let b := max bf bg
  refine ⟨⟨bf+bg,Lf+Lg,?_⟩, fun k => ?_⟩
  · intro N hN a x hx
    rw [abs_mul, pow_add]
    exact mul_le_mul (hbf N (by omega) a x hx) (hbg N (by omega) a x hx) (abs_nonneg _) (by positivity)
  · obtain ⟨Cf,Kf,hf⟩ := hf (k+2)
    obtain ⟨Cg,Kg,hg⟩ := hg (k+2)
    let C := max Cf Cg
    refine ⟨C+1,Kf+Kg+Lf+Lg+b+4, fun N hN a => ?_⟩
    obtain ⟨p,hp,hpa⟩ := hf N (by omega) a
    obtain ⟨q,hq,hqa⟩ := hg N (by omega) a
    have hN₀ : 0 < N := by omega
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
    refine ⟨p*q, (MvPolynomial.totalDegree_mul _ _).trans ?_, fun x hx => ?_⟩
    · calc
        _ ≤ N^C+N^C := Nat.add_le_add
          (hp.trans (Nat.pow_le_pow_right hN₀ (le_max_left _ _)))
          (hq.trans (Nat.pow_le_pow_right hN₀ (le_max_right _ _)))
        _ ≤ _ := by
          rw [← two_mul, pow_succ N C, Nat.mul_comm (N^C) N]
          exact Nat.mul_le_mul_right _ (by omega)
    · have h₁ : |f a x| ≤ (N : ℝ)^b := (hbf N (by omega) a x hx).trans
        (pow_le_pow_right₀ (by linarith) (le_max_left _ _))
      have h₂ : |g a x| ≤ (N : ℝ)^b := (hbg N (by omega) a x hx).trans
        (pow_le_pow_right₀ (by linarith) (le_max_right _ _))
      have hε : Real.exp (-((N : ℝ)^(k+2))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have hp₀ : |MvPolynomial.eval x p| ≤ (N : ℝ)^b+1 := by
        have hh := abs_add_le (MvPolynomial.eval x p-f a x) (f a x)
        rw [sub_add_cancel] at hh
        linarith only [hh, h₁, (hpa x hx).trans hε]
      rw [map_mul, show MvPolynomial.eval x p*MvPolynomial.eval x q-f a x*g a x =
        MvPolynomial.eval x p*(MvPolynomial.eval x q-g a x)+(MvPolynomial.eval x p-f a x)*g a x by ring]
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul]
      calc
        _ ≤ ((N : ℝ)^b+1)*Real.exp (-((N : ℝ)^(k+2))) +
            Real.exp (-((N : ℝ)^(k+2)))*(N : ℝ)^b := add_le_add
            (mul_le_mul hp₀ (hqa x hx) (abs_nonneg _) (by positivity))
            (mul_le_mul (hpa x hx) h₂ (abs_nonneg _) (Real.exp_nonneg _))
        _ = (2*(N : ℝ)^b+1)*Real.exp (-((N : ℝ)^(k+2))) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)).trans
            (exp_budget (c := b+2) (by omega))
      rw [pow_add]
      have hb₀ : (1 : ℝ) ≤ (N : ℝ)^b := one_le_pow₀ (by linarith)
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ (N : ℝ)^b by positivity)
        (show (0 : ℝ) ≤ (N : ℝ)^2-4 by nlinarith)]

/-- Substitute approximating polynomials using a scalar approximation on
an interval containing both the target and its perturbed argument. -/
theorem comp (hf : BoxApprox D f) (g : ℝ → ℝ) (I : ℕ → Set ℝ)
    (hB : PowerBound D (fun a x => g (f a x)))
    (hg : ∀ k : ℕ, ∃ C K : ℕ, ∀ N ≥ K, ∃ p : Polynomial ℝ,
      p.natDegree ≤ N^C ∧ ∀ t ∈ I N, |p.eval t-g t| ≤ Real.exp (-((N : ℝ)^k)))
    (hlocal : ∃ c K : ℕ, ∀ N ≥ K, ∀ a x, x ∈ D N a → ∀ t : ℝ,
      |t-f a x| ≤ Real.exp (-(N : ℝ)) →
        t ∈ I N ∧ |g t-g (f a x)| ≤ (N : ℝ)^c*|t-f a x|) :
    BoxApprox D (fun a x => g (f a x)) := by
  refine ⟨hB, fun k => ?_⟩
  obtain ⟨cf,Kf,hf⟩ := hf.2 (k+2)
  obtain ⟨cg,Kg,hg⟩ := hg (k+2)
  obtain ⟨c,L,hlocal⟩ := hlocal
  refine ⟨cg+cf,Kf+Kg+L+c+3,fun N hN a => ?_⟩
  obtain ⟨p,hp,hpa⟩ := hg N (by omega)
  obtain ⟨q,hq,hqa⟩ := hf N (by omega) a
  refine ⟨∑ j ∈ range (p.natDegree+1), MvPolynomial.C (p.coeff j)*q^j,
    (substitute_degree p q).trans ((Nat.mul_le_mul hp hq).trans_eq (by rw [← pow_add])), fun x hx => ?_⟩
  have hh := hqa x hx
  have hl := hlocal N (by omega) a x hx (MvPolynomial.eval x q) (hh.trans (atMost_exp_neg (by omega)))
  rw [substitute_eval, show p.eval (MvPolynomial.eval x q)-g (f a x) =
    (p.eval (MvPolynomial.eval x q)-g (MvPolynomial.eval x q))+(g (MvPolynomial.eval x q)-g (f a x)) by ring]
  have hv := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (N : ℝ)^c)
  refine (abs_add_le _ _).trans ((add_le_add (hpa _ hl.1) (hl.2.trans hv)).trans ?_)
  rw [← one_add_mul]
  refine (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)).trans (exp_budget (c := c+1) (by omega))
  rw [pow_succ]
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have hc : (1 : ℝ) ≤ (N : ℝ)^c := one_le_pow₀ (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hN' (by positivity : 0 ≤ (N : ℝ)^c)]

end BoxApprox

end QG.Scalar.Measurements.Area.LowBlock
