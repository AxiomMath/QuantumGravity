import QG.Scalar.Scattering.Collision.Generators.FullDegreeCore
import Mathlib.Algebra.BigOperators.Fin

/-! The Taylor coefficients are sums of time-ordered actual degree products. -/

noncomputable section
open Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

/-- Products apply the steps in chronological order, so the final factor
is written on the left. -/
def orderedEndProduct {J R : Type*} [Monoid R] (T : J → R) :
    {k : ℕ} → (Fin k → J) → R
  | 0, _ => 1
  | k+1, w => T (w (Fin.last k)) * orderedEndProduct T (fun i => w i.castSucc)

private theorem sum_pow_eq_orderedEndProduct {J R : Type*} [Fintype J] [Semiring R]
    (T : J → R) (k : ℕ) :
    (∑ j, T j)^k = ∑ w : Fin k → J, orderedEndProduct T w := by
  induction k with
  | zero => simp [orderedEndProduct]
  | succ k ih =>
    rw [pow_succ', ih, Finset.sum_mul]
    rw [← (Fin.snocEquiv (fun _ : Fin (k+1) => J)).sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    simp [orderedEndProduct, Fin.snocEquiv]

namespace FullCollisionCoreBounds

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  (h : FullCollisionCoreBounds p A) (hreserve : OrdinaryBandReserve p A)

/-- All finite Taylor powers of the retained generator expand on the actual
core into the finite ordered degree products. -/
theorem truncatedCoreStep_pow_ordered (d k : ℕ) (hd : 3 ≤ d) :
    h.truncatedCoreStep hreserve d ^ k =
      ∑ w : Fin k → Fin (d+3),
        orderedEndProduct (fun j : Fin (d+3) => h.fixedDegreeCoreStep hreserve j) w := by
  rw [h.truncatedCoreStep_sum_fixed hreserve d hd]
  exact sum_pow_eq_orderedEndProduct _ k

theorem orderedDegreeCore_energy (D : ℝ) (u : collisionCoreSubmodule x)
    (hu : boundedEnergy x D u) :
    ∀ {k : ℕ} (w : Fin k → ℕ), boundedEnergy x D
      (orderedEndProduct (h.fixedDegreeCoreStep hreserve) w u : x.H.E)
  | 0, _ => by simpa [orderedEndProduct] using hu
  | k+1, w =>
    h.fixedDegreeCoreOperator_energy hreserve (w (Fin.last k)) D _
      (orderedDegreeCore_energy D u hu (fun i : Fin k => w i.castSucc))

theorem orderedDegreeCore_count (N R : ℕ) (u : collisionCoreSubmodule x)
    (hu : finiteCount x N u) :
    ∀ {k : ℕ} (w : Fin k → ℕ), (∀ j, w j ≤ R) →
      finiteCount x (N+k*R) (orderedEndProduct (h.fixedDegreeCoreStep hreserve) w u : x.H.E)
  | 0, _, _ => by simpa [orderedEndProduct] using hu
  | k+1, w, hw => by
    let y := orderedEndProduct (h.fixedDegreeCoreStep hreserve) (fun i : Fin k => w i.castSucc) u
    have hy := orderedDegreeCore_count N R u hu (fun i : Fin k => w i.castSucc) (fun i => hw i.castSucc)
    have he := h.fixedDegreeCoreOperator_count hreserve (w (Fin.last k)) (N+k*R) y hy
    change finiteCount x _ (h.fixedDegreeCoreOperator hreserve _ y)
    apply (finiteCount_iff _ _).mpr
    intro n hn
    refine (finiteCount_iff _ _).mp he n ?_
    rw [Nat.succ_mul] at hn
    have hh := hw (Fin.last k)
    omega

theorem orderedDegreeCore_support (N R : ℕ) (u : collisionCoreSubmodule x)
    {P : ∀ n, Set (Shell n)} (hP : ∀ n, IsCompact (P n)) (hP₀ : ∀ n > N, P n = ∅)
    (hu : CollisionWaveSupported x P u) :
    ∀ {k : ℕ} (w : Fin k → ℕ), (∀ j, w j ≤ R) →
      CollisionWaveSupported x (historyReachable c (fun j => N+j*R) P w)
        (orderedEndProduct (h.fixedDegreeCoreStep hreserve) w u : x.H.E)
  := by
  intro k
  induction k with
  | zero =>
    intro w _
    simpa only [orderedEndProduct, historyReachable, Module.End.one_apply] using hu
  | succ k ih =>
    intro w hw
    let C (j : ℕ) := N+j*R
    let w' (i : Fin k) := w i.castSucc
    have hC (i : Fin k) : C i.val + w' i ≤ C (i.val+1) := by
      unfold C
      rw [Nat.succ_mul]
      have hi := hw i.castSucc
      dsimp only [w']
      omega
    let y := orderedEndProduct (h.fixedDegreeCoreStep hreserve) w' u
    have hy : CollisionWaveSupported x (historyReachable c C P w') y :=
      ih w' (fun i => hw i.castSucc)
    have he (n : ℕ) (hn : n > C 0) : P n = ∅ := hP₀ n (by simpa [C] using hn)
    have hform := h.fixedDegreeCoreStep_inner hreserve (w (Fin.last k)) y
    have hp := collisionCoreElement_degree_support p (fixedDegreeBlock A c (w (Fin.last k)))
      (historyReachable_compact hP w') (historyReachable_empty_above he w' hC)
      (fun r s hh => by
        by_contra hne
        exact hh (fixedDegreeBlock_support hne)) y hy hform
    simpa only [historyReachable, orderedEndProduct, Module.End.mul_apply] using hp

/-- Actual products below the hard power vanish as Hilbert pairings, for
all Hilbert vectors with the declared physical packet supports. -/
theorem hard_orderedDegreeCore_eq_zero {k r s N R : ℕ} (w : Fin k → ℕ)
    (hw : ∀ j, w j ≤ R) (hk : 2 ≤ k) (hr : 2 ≤ r) (hs : 2 ≤ s)
    {P Q : ∀ n, Set (Shell n)} {U : Set (Shell r)} {V : Set (Shell s)}
    (hUV : Hard U V) (hP : ∀ n, IsCompact (P n)) (hP₀ : ∀ n > N, P n = ∅)
    (hP' : ∀ n ≠ r, P n = ∅) (hQ : ∀ n ≠ s, Q n = ∅)
    (hU : ∀ a ∈ P r, c.hbar • a ∈ U) (hV : ∀ b ∈ Q s, c.hbar • b ∈ V)
    (hprice : (∑ t, ((w t : ℤ) - 2)) < (r : ℤ) + s)
    (u : collisionCoreSubmodule x) {v : x.H.E} (hu : CollisionWaveSupported x P u)
    (hv : CollisionWaveSupported x Q v) :
    ⟪v, (orderedEndProduct (h.fixedDegreeCoreStep hreserve) w u : x.H.E)⟫_ℂ = 0 :=
  hard_orderedCollision_coefficient_eq_zero w hk hr hs hUV hP' hQ hU hV hprice
    (h.orderedDegreeCore_support hreserve N R u hP hP₀ hu w hw) hv


end FullCollisionCoreBounds
end QG.Scalar.Scattering
