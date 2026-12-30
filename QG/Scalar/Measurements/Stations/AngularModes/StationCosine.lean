import QG.Canonical.StationRows
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Exact discrete cosine orthogonality on one complete period. -/

noncomputable section

open scoped BigOperators
open QG.ScalarModel.Shares

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The real carrier sampled at an affine row index. -/
def stationCosine (P : ℕ) (l x : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * l / P * x)

/-- There are twenty samples per selected cosine column in a full period. -/
def stationCosinePeriod {N : ℕ} (k : Scale N) : ℕ := 20 * k.rows

/-- Use the interior band beginning just above one fifth of the period. -/
def stationCosineFrequency {m : ℕ} (i : Fin m) : ℕ := 4 * m + 1 + i.val

theorem stationCosineFrequency_band {N : ℕ} (k : Scale N) (i : Fin k.rows) :
    (stationCosinePeriod k : ℝ) / 5 < stationCosineFrequency i ∧
    (stationCosineFrequency i : ℝ) < 3 * stationCosinePeriod k / 10 := by
  have hm : (0 : ℝ) < k.rows := Nat.cast_pos.mpr k.usable.2.2.1
  have hi₀ : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  have hi₁ : (i.val : ℝ) + 1 ≤ k.rows := by exact_mod_cast (Nat.succ_le_of_lt i.isLt)
  simp only [stationCosineFrequency, stationCosinePeriod, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one]
  constructor <;> linarith only [hm, hi₀, hi₁]

theorem stationCosine_add_period (P : ℕ) (hP : 0 < P) (l : ℤ) (x : ℝ) :
    stationCosine P l (x + P) = stationCosine P l x := by
  have hP₀ : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  have h : 2 * Real.pi * (l : ℝ) / P * (x + P) =
      2 * Real.pi * (l : ℝ) / P * x + (l : ℝ) * (2 * Real.pi) := by
    field_simp
  rw [stationCosine, stationCosine, h]
  exact Real.cos_periodic.int_mul l _

private theorem sum_stationCosine_eq_zero {P : ℕ} (hP : 0 < P) (l : ℤ)
    (hneg : -(P : ℝ) < l) (hpos : (l : ℝ) < P) (hl : l ≠ 0) :
    ∑ r : Fin P, stationCosine P l r.val = 0 := by
  have hP₀ : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have hπ : 0 < 2 * Real.pi := Real.two_pi_pos
  let α : ℝ := 2 * Real.pi * (l : ℝ) / P
  let z := Complex.exp ((α : ℂ) * Complex.I)
  have hαLower : -(2 * Real.pi) < α := by
    apply (lt_div_iff₀ hP₀).mpr
    calc
      -(2 * Real.pi) * P = (2 * Real.pi) * (-(P : ℝ)) := by ring
      _ < _ := mul_lt_mul_of_pos_left hneg hπ
  have hαUpper : α < 2 * Real.pi := by
    apply (div_lt_iff₀ hP₀).mpr
    exact mul_lt_mul_of_pos_left hpos hπ
  have hz : z ≠ 1 := by
    intro hz
    have hc : Real.cos α = 1 := by
      rw [← Complex.exp_ofReal_mul_I_re]
      change z.re = 1
      rw [hz, Complex.one_re]
    have hα₀ := (Real.cos_eq_one_iff_of_lt_of_lt hαLower hαUpper).mp hc
    have hl₀ : (l : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hl
    exact (div_ne_zero (mul_ne_zero hπ.ne' hl₀) hP₀.ne') hα₀
  have hzP : z ^ P = 1 := by
    rw [← Complex.exp_nat_mul]
    refine Complex.exp_eq_one_iff.mpr ⟨l, ?_⟩
    dsimp only [α]
    push_cast
    have hp : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
    field_simp
  have hGeom : (∑ r ∈ Finset.range P, z ^ r) = 0 := by
    have h := geom_sum_mul z P
    rw [hzP, sub_self, mul_eq_zero] at h
    exact h.resolve_right (sub_ne_zero.mpr hz)
  have hRe := congrArg Complex.reAddGroupHom hGeom
  change Complex.reAddGroupHom (∑ r ∈ Finset.range P, z ^ r) =
    Complex.reAddGroupHom 0 at hRe
  rw [map_sum, map_zero, ← Fin.sum_univ_eq_sum_range] at hRe
  convert hRe using 1
  apply Finset.sum_congr rfl
  intro r _
  change stationCosine P l r.val = (z ^ r.val).re
  rw [← Complex.exp_nat_mul]
  rw [stationCosine, ← Complex.exp_ofReal_mul_I_re]
  congr 2
  dsimp only [α]
  push_cast
  ring

/-- Over one full period the unweighted cosine Gram is exactly P/2 times
the identity on the retained frequency band. -/
theorem stationCosine_period_gram {N : ℕ} (k : Scale N) (i j : Fin k.rows) :
    ∑ r : Fin (stationCosinePeriod k),
      stationCosine (stationCosinePeriod k) (stationCosineFrequency i) r.val *
      stationCosine (stationCosinePeriod k) (stationCosineFrequency j) r.val =
      if i = j then (stationCosinePeriod k : ℝ) / 2 else 0 := by
  classical
  let P := stationCosinePeriod k
  let li : ℤ := stationCosineFrequency i
  let lj : ℤ := stationCosineFrequency j
  change ∑ r : Fin P, stationCosine P _ r.val * stationCosine P _ r.val = _
  have hP : 0 < P := Nat.mul_pos (by decide) k.usable.2.2.1
  have hp : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have hi : (P : ℝ) / 5 < (li : ℝ) ∧ (li : ℝ) < 3 * P / 10 := by
    simpa [li] using stationCosineFrequency_band k i
  have hj : (P : ℝ) / 5 < (lj : ℝ) ∧ (lj : ℝ) < 3 * P / 10 := by
    simpa [lj] using stationCosineFrequency_band k j
  have hPlus : ∑ r : Fin P, stationCosine P (li + lj : ℤ) r.val = 0 := by
    apply sum_stationCosine_eq_zero hP
    · push_cast
      linarith only [hi.1, hj.1, hp]
    · push_cast
      linarith only [hi.2, hj.2, hp]
    · have h : (0 : ℝ) < ((li + lj : ℤ) : ℝ) := by
        push_cast
        linarith only [hi.1, hj.1, hp]
      exact_mod_cast h.ne'
  have hMinus : (∑ r : Fin P, stationCosine P (li - lj : ℤ) r.val) =
      if i = j then (P : ℝ) else 0 := by
    split_ifs with hij
    · subst j
      simp [li, lj, stationCosine]
    · apply sum_stationCosine_eq_zero hP
      · push_cast
        linarith only [hi.1, hj.2, hp]
      · push_cast
        linarith only [hi.2, hj.1, hp]
      · intro h
        apply hij
        apply Fin.ext
        have hFreq : stationCosineFrequency i = stationCosineFrequency j := by
          have hCast : (stationCosineFrequency i : ℤ) = stationCosineFrequency j :=
            sub_eq_zero.mp h
          exact_mod_cast hCast
        simpa only [stationCosineFrequency, Nat.add_left_cancel_iff] using hFreq
  have hTerm (r : Fin P) :
      2 * (stationCosine P (stationCosineFrequency i) r.val *
           stationCosine P (stationCosineFrequency j) r.val) =
        stationCosine P (li - lj : ℤ) r.val + stationCosine P (li + lj : ℤ) r.val := by
    dsimp only [stationCosine, li, lj]
    push_cast
    rw [← mul_assoc, Real.two_mul_cos_mul_cos]
    congr 2 <;> ring
  have hSum := Finset.sum_congr rfl (fun r (_ : r ∈ Finset.univ) => hTerm r)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hPlus, add_zero, hMinus] at hSum
  split_ifs at hSum ⊢ <;> linarith

end QG.Scalar.Measurements.Stations
