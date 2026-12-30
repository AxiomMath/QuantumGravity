import QG.Scalar.Laboratory.Newton.Probes.NewtonHitInsert
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitInterpolation

/-! A high selected-occupation vector on a total-number cut is a sum
of creations of selected modes, with one fewer required selected count. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Oscillator Recognition

open private hitOccColumns hitOccCut hit_q_idem hit_adjoint_mul hit_selected_q hit_diagonal_commutes
  hit_lower_preserves_q from QG.Scalar.Laboratory.Newton.Probes.NewtonHitOccupation
open private hit_boundedCount hit_countMultiplier hit_countMultiplier_apply hit_count_on_q
  from QG.Scalar.Laboratory.Newton.Probes.NewtonHitInterpolation
open private hit_insert_generator from QG.Scalar.Laboratory.Newton.Probes.NewtonHitInsert
open private wickOccupation_total wickOccupationCut_adjoint
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationCreator

set_option autoImplicit false

variable {d : ℕ} (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
  (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)

/-- The selected tail above `k` on the total cut `n` is a sum of single
creations. Every input stays on the total cut, and for positive `k` it
lies in the selected tail above `k-1`. -/
theorem newton_hit_peel (n k : ℕ) :
    let R := fun j => 1 - newton_hit_occupation_cut completedSectors e he ho j
    let L := fun i => newtonHitLower (n+1) (he i)
    ∃ X : Fin d → Op completedHilbert,
      R k * newtonHitQ n = ∑ i, (L i).adjoint * X i ∧
        (∀ i, newtonHitQ n * X i = X i) ∧ (0 < k → ∀ i, R (k-1) * X i = X i) := by
  let T := hitOccColumns e he ho
  let P := hitOccCut e he ho
  let Q := newtonHitQ n
  let L := fun i => newtonHitLower (n+1) (he i)
  let F (j : ℕ) : ℝ := if k < j then (j : ℝ)⁻¹ else 0
  let Y₀ := hit_countMultiplier e he ho n F
  let Y := Y₀ * Q
  let D := hit_boundedCount e he ho n
  have hY₀Q : Commute Y₀ Q := by
    apply hit_diagonal_commutes e he ho _ (fun a => if level a ≤ n then (F (level a) : ℂ) else 0) _ n
    intro a w
    rw [hit_countMultiplier_apply]
    split <;> simp
  have hQY : Q * Y = Y := calc
    _ = (Q * Y₀) * Q := (mul_assoc Q Y₀ Q).symm
    _ = _ := by rw [← hY₀Q.eq, mul_assoc, hit_q_idem]
  have hP₀ : P k * Y₀ = 0 := by
    apply onTotal (wickOccupation_total T)
    rintro ⟨a,w⟩
    change P k (Y₀ (T.V a w)) = 0
    rw [hit_countMultiplier_apply]
    by_cases ha : level a ≤ n
    · rw [ite_eq_left ha, map_smul, newton_hit_occupation_cut_apply]
      by_cases hk : level a ≤ k
      · simp [F, hk, Nat.not_lt.mpr hk]
      · simp [hk]
    · rw [ite_eq_right ha, map_zero]
  have hPY : P k * Y = 0 := by
    change P k * (Y₀ * Q) = 0
    rw [← mul_assoc, hP₀, zero_mul]
  have hDiag : D * Y₀ = (1 - P k) * P n := by
    apply onTotal (wickOccupation_total T)
    rintro ⟨a,w⟩
    change D (Y₀ (T.V a w)) = (1 - P k) (P n (T.V a w))
    rw [hit_countMultiplier_apply, newton_hit_occupation_cut_apply]
    by_cases ha : level a ≤ n
    · rw [ite_eq_left ha, ite_eq_left ha, map_smul, hit_countMultiplier_apply, ite_eq_left ha,
        sub_apply, one_apply_eq_self, newton_hit_occupation_cut_apply]
      by_cases hk : level a ≤ k
      · simp [F, hk, Nat.not_lt.mpr hk]
      · have hpos : (level a : ℝ) ≠ 0 := by exact_mod_cast (show level a ≠ 0 by omega)
        rw [ite_eq_right hk, sub_zero,
          show F (level a) = (level a : ℝ)⁻¹ from ite_eq_left (Nat.lt_of_not_ge hk),
          smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos, Complex.ofReal_one, one_smul]
    · rw [ite_eq_right ha, ite_eq_right ha, map_zero, map_zero]
  have hCount : newtonHitSelectedCount e he (n+1) * Y = (1 - P k) * Q := calc
    _ = newtonHitSelectedCount e he (n+1) * (Q * Y) := by rw [hQY]
    _ = D * Y := by rw [← mul_assoc, hit_count_on_q e he ho (le_refl (n+1)), mul_assoc, hQY]
    _ = _ := by
      change D * (Y₀ * Q) = _
      rw [← mul_assoc, hDiag, mul_assoc, hit_selected_q]
  refine ⟨fun i => L i * Y, ?_, ?_, ?_⟩
  · change (1 - P k) * Q = ∑ i, (L i).adjoint * (L i * Y)
    rw [← hCount, newtonHitSelectedCount, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  · intro i
    change Q * (L i * Y) = L i * Y
    calc
      _ = Q * ((L i * Q) * Y) := by rw [mul_assoc (L i), hQY]
      _ = (L i * Q) * Y := by rw [← mul_assoc Q, hit_lower_preserves_q e he (le_refl (n+1)) i]
      _ = _ := by rw [mul_assoc, hQY]
  · intro hk i
    have hNonzero : k ≠ 0 := Nat.ne_of_gt hk
    have hShift : P k * (L i).adjoint = (L i).adjoint * P (k-1) := by
      simpa only [hNonzero, ite_false] using hit_insert_generator e he ho n k i
    have hAdj (j : ℕ) : (P j).adjoint = P j := wickOccupationCut_adjoint T j
    have hLower : L i * P k = P (k-1) * L i := by
      simpa only [hit_adjoint_mul, hAdj, ContinuousLinearMap.adjoint_adjoint] using
        congrArg ContinuousLinearMap.adjoint hShift
    change (1 - P (k-1)) * (L i * Y) = L i * Y
    rw [sub_mul, one_mul, ← mul_assoc (P (k-1)), ← hLower, mul_assoc, hPY, mul_zero, sub_zero]

end QG.Scalar.Laboratory
