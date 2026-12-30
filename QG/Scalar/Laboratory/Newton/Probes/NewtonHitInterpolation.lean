import QG.Scalar.Laboratory.Newton.Probes.NewtonHitOccupation
import Mathlib.LinearAlgebra.Lagrange

/-! Polynomial representatives of selected-mode count operators on
finite total-number cuts. -/

noncomputable section

open Filter Polynomial
open scoped Classical

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Oscillator Recognition

open private hitOccColumns hitOccCut hitCreator hit_diagonal_commutes hit_selected_q
  hit_raise_on_q hit_lower_on_q hit_lower_preserves_q from QG.Scalar.Laboratory.Newton.Probes.NewtonHitOccupation
open private hit_middle_adjoint_column hit_previous_add from QG.Scalar.Laboratory.Newton.Probes.NewtonHitWeyl
open private wickOccupation_total from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationCreator
open private countMiddleOccupations mem_countMiddleOccupations countMiddleEmbedding
  countMiddleEmbedding_adjoint from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountMiddle

set_option autoImplicit false

/-- Interpolation at the total selected occupations 0 through n.
The coefficients depend only on the count bound and the profile. -/
def newtonHitOccupationPolynomial (n : ℕ) (F : ℕ → ℝ) : ℂ[X] :=
  Lagrange.interpolate (Finset.range (n+1)) (fun k : ℕ => (k : ℂ)) fun k => (F k : ℂ)

theorem newtonHitOccupationPolynomial_eval (n : ℕ) (F : ℕ → ℝ) {k : ℕ} (hk : k ≤ n) :
    (newtonHitOccupationPolynomial n F).eval (k : ℂ) = (F k : ℂ) :=
  Lagrange.eval_interpolate_at_node _ (fun _ _ _ _ h => Nat.cast_injective h)
    (Finset.mem_range_succ_iff.mpr hk)

variable {d : ℕ} (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)

/-- The sum of the selected mode number operators from the clipped ladders. -/
def newtonHitSelectedCount (m : ℕ) : Op completedHilbert :=
  ∑ i : Fin d, (newtonHitLower m (he i)).adjoint * newtonHitLower m (he i)

private def hit_countMultiplier (n : ℕ) (F : ℕ → ℝ) : Op completedHilbert :=
  let T := hitOccColumns e he ho
  ∑ a ∈ countMiddleOccupations n, (F (level a) : ℂ) •
    ((countMiddleEmbedding T a).comp (countMiddleEmbedding T a).adjoint)

private theorem hit_countMultiplier_apply (n : ℕ) (F : ℕ → ℝ) (a : Occupation d)
    (w : (hitOccColumns e he ho).rem.E) :
    hit_countMultiplier e he ho n F ((hitOccColumns e he ho).V a w) =
      if level a ≤ n then (F (level a) : ℂ) • (hitOccColumns e he ho).V a w else 0 := by
  simp only [hit_countMultiplier, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    countMiddleEmbedding_adjoint, apply_ite (countMiddleEmbedding _ _), map_zero, smul_ite,
    smul_zero, Finset.sum_ite_eq', mem_countMiddleOccupations]
  rfl

private abbrev hit_boundedCount (n : ℕ) := hit_countMultiplier e he ho n (fun k => (k : ℝ))

private theorem hit_boundedCount_commutes (n : ℕ) : Commute (hit_boundedCount e he ho n) (newtonHitQ n) := by
  apply hit_diagonal_commutes e he ho _ (fun a => if level a ≤ n then (level a : ℂ) else 0) _ n
  intro a w
  rw [hit_countMultiplier_apply]
  split <;> simp

private theorem hit_count_middle_diagonal (n : ℕ) (a : Occupation d) (ha : level a ≤ n)
    (i : Fin d) (w : (hitOccColumns e he ho).rem.E) :
    let C := hitCreator e he ho n i
    (C * C.adjoint) ((hitOccColumns e he ho).V a w) = (a i : ℂ) • (hitOccColumns e he ho).V a w := by
  let T := hitOccColumns e he ho
  let C := hitCreator e he ho n i
  change C (C.adjoint (T.V a w)) = (a i : ℂ) • T.V a w
  rw [show C.adjoint (T.V a w) = _ from hit_middle_adjoint_column T i a ha w]
  by_cases hi : 0 < a i
  · let b := faceAuxiliaryPrevious a i
    have hba : b + step i = a := hit_previous_add a i hi
    have hb : level b ≤ n := by
      rw [← hba, level_add_step] at ha
      omega
    have hbi : (b i : ℝ) + 1 = a i := by
      have heq := congrFun hba i
      change b i + step i i = a i at heq
      rw [step_self] at heq
      exact_mod_cast heq
    change C ((Real.sqrt (a i : ℝ) : ℂ) • T.V b w) = _
    rw [map_smul, show C (T.V b w) = _ from relativeEntry_countMiddle_apply T n i _ b w,
      ite_eq_left hb, one_mul, hbi, hba, smul_smul, ← Complex.ofReal_mul, ← pow_two,
      Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  · have hz : a i = 0 := Nat.eq_zero_of_not_pos hi
    simp [hz]

private theorem hit_count_on_q {m n : ℕ} (hm : n+1 ≤ m) :
    newtonHitSelectedCount e he m * newtonHitQ n =
      hit_boundedCount e he ho n * newtonHitQ n := by
  let Q := newtonHitQ n
  let T := hitOccColumns e he ho
  let R := hitOccCut e he ho n
  let C := hitCreator e he ho n
  let D : Op completedHilbert := ∑ i, C i * (C i).adjoint
  have hMatch : newtonHitSelectedCount e he m * Q = D * Q := by
    unfold newtonHitSelectedCount
    simp only [D, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    let L := newtonHitLower m (he i)
    change (L.adjoint * L) * Q = (C i * (C i).adjoint) * Q
    calc
      _ = (L.adjoint * Q) * (L * Q) := by
        rw [mul_assoc L.adjoint L Q, mul_assoc L.adjoint Q (L * Q),
          hit_lower_preserves_q e he hm i]
      _ = (C i * Q) * (L * Q) := by rw [hit_raise_on_q e he ho hm i]
      _ = _ := by
        rw [mul_assoc (C i) Q (L * Q), hit_lower_preserves_q e he hm i,
          hit_lower_on_q e he ho hm i, mul_assoc (C i) (C i).adjoint Q]
  have hDiag : D * R = hit_boundedCount e he ho n := by
    apply onTotal (wickOccupation_total T)
    rintro ⟨a,w⟩
    change D (R (T.V a w)) = hit_boundedCount e he ho n (T.V a w)
    rw [newton_hit_occupation_cut_apply, hit_countMultiplier_apply]
    by_cases ha : level a ≤ n
    · rw [ite_eq_left ha, ite_eq_left ha]
      simp only [D, sum_apply, C, hit_count_middle_diagonal e he ho n a ha, Complex.ofReal_natCast,
        ← Finset.sum_smul, ← Nat.cast_sum, Oscillator.level]
    · rw [ite_eq_right ha, ite_eq_right ha, map_zero]
  rw [hMatch, ← hDiag, mul_assoc, hit_selected_q]

private theorem hit_aeval_smul_sum {R : Type*} [Semiring R] [Algebra ℂ R] (p : ℂ[X]) (x : R) :
    p.aeval x = ∑ k ∈ p.support, p.coeff k • x^k := by
  simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum, Algebra.smul_def]

private theorem hit_aeval_on_q {X D Q : Op completedHilbert}
    (h : X * Q = D * Q) (hD : Commute D Q) (p : ℂ[X]) :
    p.aeval X * Q = p.aeval D * Q := by
  have hPow (k : ℕ) : X^k * Q = D^k * Q := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ X, mul_assoc, h, hD.eq, ← mul_assoc, ih, mul_assoc, ← hD.eq,
        ← mul_assoc, ← pow_succ]
  simp only [hit_aeval_smul_sum, Finset.sum_mul, smul_mul_assoc, hPow]

private theorem hit_aeval_column (D : Op completedHilbert) (x : completedHilbert.E)
    (z : ℂ) (hz : D x = z • x) (p : ℂ[X]) :
    p.aeval D x = p.eval z • x := by
  have hPow (k : ℕ) : (D^k) x = z^k • x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hz, smul_smul, pow_succ]
  rw [hit_aeval_smul_sum, Polynomial.eval_eq_sum, Polynomial.sum]
  simp only [sum_apply, smul_apply, hPow, smul_smul, Finset.sum_smul]

private theorem hit_interpolation_on_q (n m : ℕ) (hm : n+1 ≤ m) (F : ℕ → ℝ) :
    (newtonHitOccupationPolynomial n F).aeval (newtonHitSelectedCount e he m) * newtonHitQ n =
      hit_countMultiplier e he ho n F * newtonHitQ n := by
  let T := hitOccColumns e he ho
  let R := hitOccCut e he ho n
  let D := hit_boundedCount e he ho n
  let p := newtonHitOccupationPolynomial n F
  have hDiag : p.aeval D * R = hit_countMultiplier e he ho n F := by
    apply onTotal (wickOccupation_total T)
    rintro ⟨a,w⟩
    change p.aeval D (R (T.V a w)) = hit_countMultiplier e he ho n F (T.V a w)
    rw [newton_hit_occupation_cut_apply, hit_countMultiplier_apply]
    by_cases ha : level a ≤ n
    · rw [ite_eq_left ha, ite_eq_left ha, hit_aeval_column D _ (level a : ℂ) ?_ p,
        newtonHitOccupationPolynomial_eval n F ha]
      rw [hit_countMultiplier_apply, ite_eq_left ha, Complex.ofReal_natCast]
    · rw [ite_eq_right ha, ite_eq_right ha, map_zero]
  rw [hit_aeval_on_q (hit_count_on_q e he ho hm) (hit_boundedCount_commutes e he ho n),
    ← hDiag, mul_assoc, hit_selected_q]

private theorem hit_interp_mem (M : Subalgebra ℂ (ℕ → Op completedHilbert))
    (hLower : ∀ i, (fun m => newtonHitLower m (he i)) ∈ M)
    (hRaise : ∀ i, (fun m => (newtonHitLower m (he i)).adjoint) ∈ M) (p : ℂ[X]) :
    p.aeval (newtonHitSelectedCount e he) ∈ M := by
  have hCount : newtonHitSelectedCount e he ∈ M := by
    have hEq : newtonHitSelectedCount e he =
        ∑ i : Fin d, (fun m => (newtonHitLower m (he i)).adjoint) *
          (fun m => newtonHitLower m (he i)) := by
      funext m
      simp only [newtonHitSelectedCount, Finset.sum_apply, Pi.mul_apply]
    rw [hEq]
    exact M.sum_mem fun i _ => M.mul_mem (hRaise i) (hLower i)
  rw [hit_aeval_smul_sum]
  exact M.sum_mem fun k _ => M.smul_mem (M.pow_mem hCount k) _

/-- The occupation detector is the indicator interpolant evaluated in the
selected number operator, on every total input cut through n. -/
theorem newton_hit_occupation_cut_polynomial (n cap : ℕ) {m : ℕ} (hm : n+1 ≤ m) :
    (newtonHitOccupationPolynomial n (fun k => if k ≤ cap then 1 else 0)).aeval
        (newtonHitSelectedCount e he m) * newtonHitQ n =
      newton_hit_occupation_cut completedSectors e he ho cap * newtonHitQ n := by
  let F (k : ℕ) : ℝ := if k ≤ cap then 1 else 0
  rw [hit_interpolation_on_q e he ho n m hm F]
  let T := hitOccColumns e he ho
  let R := hitOccCut e he ho n
  have hDiag : hitOccCut e he ho cap * R = hit_countMultiplier e he ho n F := by
    apply onTotal (wickOccupation_total T)
    rintro ⟨a,w⟩
    change hitOccCut e he ho cap (R (T.V a w)) = hit_countMultiplier e he ho n F (T.V a w)
    rw [newton_hit_occupation_cut_apply, hit_countMultiplier_apply]
    by_cases ha : level a ≤ n
    · rw [ite_eq_left ha, ite_eq_left ha, newton_hit_occupation_cut_apply]
      by_cases hc : level a ≤ cap <;> simp [F, hc]
    · rw [ite_eq_right ha, ite_eq_right ha, map_zero]
  rw [← hDiag, mul_assoc, hit_selected_q]

/-- The selected occupation profile and cap are interpolated before applying
the clipped physical creator in the chosen mode. -/
theorem newton_hit_count_middle_polynomial (n cap : ℕ) {m : ℕ} (hm : n+1 ≤ m)
    (i : Fin d) (F : ℕ → ℝ) :
    let T := relativeEntry_wickOccupationColumns completedSectors e he ho
    (newtonHitLower m (he i)).adjoint *
        (newtonHitOccupationPolynomial n (fun k => if k ≤ cap then F k else 0)).aeval
          (newtonHitSelectedCount e he m) * newtonHitQ n =
      relativeEntry_countMiddle T cap i F * newtonHitQ n := by
  let T := hitOccColumns e he ho
  let G (k : ℕ) := if k ≤ cap then F k else 0
  let p := newtonHitOccupationPolynomial n G
  let D := hit_countMultiplier e he ho n G
  let C := hitCreator e he ho n i
  have hD : Commute D (newtonHitQ n) := by
    apply hit_diagonal_commutes e he ho D (fun a => if level a ≤ n then (G (level a) : ℂ) else 0) _ n
    intro a w
    rw [hit_countMultiplier_apply]
    split <;> simp
  have hDiag : relativeEntry_countMiddle T cap i F * hitOccCut e he ho n = C * D := by
    apply onTotal (wickOccupation_total T)
    rintro ⟨a,w⟩
    change relativeEntry_countMiddle T cap i F (hitOccCut e he ho n (T.V a w)) =
      C (D (T.V a w))
    rw [newton_hit_occupation_cut_apply, hit_countMultiplier_apply]
    by_cases ha : level a ≤ n
    · rw [ite_eq_left ha, ite_eq_left ha, map_smul, relativeEntry_countMiddle_apply,
        show C (T.V a w) = _ from relativeEntry_countMiddle_apply T n i _ a w, ite_eq_left ha, one_mul]
      by_cases hc : level a ≤ cap
      · rw [ite_eq_left hc, show G (level a) = _ from ite_eq_left hc, smul_smul, ← Complex.ofReal_mul]
      · rw [ite_eq_right hc, show G (level a) = 0 from ite_eq_right hc, Complex.ofReal_zero, zero_smul]
    · rw [ite_eq_right ha, ite_eq_right ha, map_zero, map_zero]
  change (newtonHitLower m (he i)).adjoint * p.aeval (newtonHitSelectedCount e he m) *
    newtonHitQ n = relativeEntry_countMiddle T cap i F * newtonHitQ n
  rw [mul_assoc, hit_interpolation_on_q e he ho n m hm G]
  change (newtonHitLower m (he i)).adjoint * (D * newtonHitQ n) = _
  rw [hD.eq, ← mul_assoc, hit_raise_on_q e he ho hm i, mul_assoc, ← hD.eq, ← mul_assoc,
    ← hDiag, mul_assoc, hit_selected_q]

/-- On total input count at most n, a polynomial in the clipped
annihilators and their adjoints gives the selected count detector. -/
theorem newton_hit_occupation_cut_interpolation
    (M : Subalgebra ℂ (ℕ → Op completedHilbert))
    (hLower : ∀ i, (fun m => newtonHitLower m (he i)) ∈ M)
    (hRaise : ∀ i, (fun m => (newtonHitLower m (he i)).adjoint) ∈ M) (n cap : ℕ) :
    ∃ A ∈ M, ∀ᶠ m in atTop, A m * newtonHitQ n =
      newton_hit_occupation_cut completedSectors e he ho cap * newtonHitQ n := by
  let p := newtonHitOccupationPolynomial n (fun k => if k ≤ cap then 1 else 0)
  refine ⟨p.aeval (newtonHitSelectedCount e he), hit_interp_mem e he M hLower hRaise p, ?_⟩
  filter_upwards [eventually_ge_atTop (n+1)] with m hm
  rw [Polynomial.aeval_pi_apply₂]
  exact newton_hit_occupation_cut_polynomial e he ho n cap hm

/-- On total input count at most n, a polynomial in the clipped ladders
gives the capped occupation multiplier followed by creation. -/
theorem newton_hit_count_middle_interpolation
    (M : Subalgebra ℂ (ℕ → Op completedHilbert))
    (hLower : ∀ i, (fun m => newtonHitLower m (he i)) ∈ M)
    (hRaise : ∀ i, (fun m => (newtonHitLower m (he i)).adjoint) ∈ M)
    (n cap : ℕ) (i : Fin d) (F : ℕ → ℝ) :
    let T := relativeEntry_wickOccupationColumns completedSectors e he ho
    ∃ A ∈ M, ∀ᶠ m in atTop, A m * newtonHitQ n =
      relativeEntry_countMiddle T cap i F * newtonHitQ n := by
  let p := newtonHitOccupationPolynomial n (fun k => if k ≤ cap then F k else 0)
  refine ⟨(fun m => (newtonHitLower m (he i)).adjoint) * p.aeval (newtonHitSelectedCount e he),
    M.mul_mem (hRaise i) (hit_interp_mem e he M hLower hRaise p), ?_⟩
  filter_upwards [eventually_ge_atTop (n+1)] with m hm
  rw [Pi.mul_apply, Polynomial.aeval_pi_apply₂]
  exact newton_hit_count_middle_polynomial e he ho n cap hm i F

end QG.Scalar.Laboratory
