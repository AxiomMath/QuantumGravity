import QG.Scalar.BlackHoles.Records.Memory.JoinCappedNumberPrice

/-! The literal one-particle removal array in normalized occupation coordinates. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate Nat

namespace QG.Scalar.Records

open ScalarModel ScalarModel.RecordTape Witness Recognition

variable {I : Type} [Fintype I]

/-- The occupation with the removed particle restored at the specified mode. -/
def restoreOne {n : ℕ} (a : FixedNumberString I n) (i : I) : FixedNumberString I (n + 1) :=
  ⟨fun j => a.val j + if i = j then 1 else 0,
    Finset.mem_piAntidiag.mpr ⟨by
      simp [Finset.sum_add_distrib, (Finset.mem_piAntidiag.mp a.property).1],
      fun _ _ => Finset.mem_univ _⟩⟩

private theorem restoreOne_factorial {n : ℕ} (a : FixedNumberString I n) (i : I) :
    (∏ j, ((restoreOne a i).val j)!) = (a.val i + 1) * ∏ j, (a.val j)! := by
  have hp : (∏ j ∈ Finset.univ.erase i, ((restoreOne a i).val j)!) =
      ∏ j ∈ Finset.univ.erase i, (a.val j)! := by
    apply Finset.prod_congr rfl
    intro j hj
    have hij := (Finset.mem_erase.mp hj).1.symm
    simp only [restoreOne, ite_eq_right hij, add_zero]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hp]
  conv_rhs => rw [← Finset.mul_prod_erase Finset.univ (fun j => (a.val j)!) (Finset.mem_univ i)]
  simp only [restoreOne, ite_true, Nat.factorial_succ, mul_assoc]

private theorem restoreOne_multinomial {n : ℕ} (a : FixedNumberString I n) (i : I) :
    (a.val i + 1) * Nat.multinomial Finset.univ (restoreOne a i).val =
      (n + 1) * Nat.multinomial Finset.univ a.val := by
  have ha := Nat.multinomial_spec Finset.univ a.val
  have hrestored := Nat.multinomial_spec Finset.univ (restoreOne a i).val
  rw [(Finset.mem_piAntidiag.mp a.property).1] at ha
  rw [(Finset.mem_piAntidiag.mp (restoreOne a i).property).1, restoreOne_factorial] at hrestored
  let p := ∏ j, (a.val j)!
  have hp : 0 < p := Finset.prod_pos fun j _ => Nat.factorial_pos (a.val j)
  apply Nat.eq_of_mul_eq_mul_left hp
  calc
    _ = ((a.val i + 1) * p) * Nat.multinomial Finset.univ (restoreOne a i).val := by ac_rfl
    _ = (n + 1)! := hrestored
    _ = (n + 1) * n ! := Nat.factorial_succ n
    _ = (n + 1) * (p * Nat.multinomial Finset.univ a.val) := by rw [ha]
    _ = _ := by ac_rfl

private theorem restoreOne_power {n : ℕ} (a : FixedNumberString I n) (i : I)
    (z : I → ℂ) : (∏ j, z j ^ (restoreOne a i).val j) = (∏ j, z j ^ a.val j) * z i := by
  simp only [restoreOne, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    rw [ite_eq_right hj.symm, pow_zero]
  · simp

private theorem restoreOne_sqrt {n : ℕ} (a : FixedNumberString I n) (i : I) :
    Real.sqrt ((a.val i : ℝ) + 1) * Real.sqrt (Nat.multinomial Finset.univ (restoreOne a i).val) =
      Real.sqrt ((n : ℝ) + 1) * Real.sqrt (Nat.multinomial Finset.univ a.val) := by
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (show 0 ≤ (n : ℝ) + 1 by positivity)]
  exact congrArg Real.sqrt (by exact_mod_cast restoreOne_multinomial a i)

/-- At residual occupation (a), the one-particle coordinate in mode (i)
is the amplitude at (a+e_i) with its individual square-root multiplicity. -/
def fixedNumberRemoval {n : ℕ} (a : FixedNumberString I n) :
    Between (Register (FixedNumberString I (n + 1))) (Register I) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun i =>
        (Real.sqrt ((a.val i : ℝ) + 1) : ℂ) * v.ofLp (restoreOne a i)
      map_add' := by
        intro v w
        apply PiLp.ext
        intro i
        change _ * (v.ofLp (restoreOne a i) + w.ofLp (restoreOne a i)) = _
        rw [mul_add]
        rfl
      map_smul' := by
        intro α v
        apply PiLp.ext
        intro i
        change _ * (α * v.ofLp (restoreOne a i)) = α * (_ * v.ofLp (restoreOne a i))
        ring }

private theorem fixedNumberRemoval_power {n : ℕ} (a : FixedNumberString I n) (z : (Register I).E) :
    fixedNumberRemoval a (fixedNumberPower (n + 1) z) =
      ((Real.sqrt ((n : ℝ) + 1) : ℂ) * (fixedNumberPower n z).ofLp a) • z := by
  apply PiLp.ext
  intro i
  change (Real.sqrt ((a.val i : ℝ) + 1) : ℂ) *
    ((Real.sqrt (Nat.multinomial Finset.univ (restoreOne a i).val) : ℂ) *
      ∏ j, z.ofLp j ^ (restoreOne a i).val j) =
      ((Real.sqrt ((n : ℝ) + 1) : ℂ) * ((Real.sqrt (Nat.multinomial Finset.univ a.val) : ℂ) *
        ∏ j, z.ofLp j ^ a.val j)) * z.ofLp i
  rw [restoreOne_power, ← mul_assoc, ← Complex.ofReal_mul, restoreOne_sqrt, Complex.ofReal_mul]
  ring

/-- The fixed-number price is the sum of the one-particle test over the
literal residual occupations. Its form retains every cross-mode product. -/
theorem fixedNumberPrice_eq_removal (n : ℕ) (T : Op (Register I)) :
    fixedNumberPrice n T = ∑ a : FixedNumberString I n, sandwich (fixedNumberRemoval a) T := by
  apply onTotal (fixedNumberPower_total (ι := I) (n + 1))
  intro w
  apply eqByTotal (fixedNumberPower_total (ι := I) (n + 1))
  intro z
  rw [fixedNumberPrice_kernel, sum_apply, inner_sum]
  have hweights : (∑ a : FixedNumberString I n,
      conj ((fixedNumberPower n z).ofLp a) * (fixedNumberPower n w).ofLp a) = ⟪z, w⟫_ℂ ^ n := by
    rw [← fixedNumberPower_inner n]
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, mul_comm]
  rw [← hweights, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sandwichEntry, fixedNumberRemoval_power, fixedNumberRemoval_power, map_smul,
    inner_smul_right, inner_smul_left, map_mul, Complex.conj_ofReal]
  have hn : (Real.sqrt ((n : ℝ) + 1) : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ) = (n + 1 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_one]
  let s := (Real.sqrt ((n : ℝ) + 1) : ℂ)
  change (n + 1 : ℂ) * (⟪z, T w⟫_ℂ *
    (conj ((fixedNumberPower n z).ofLp a) * (fixedNumberPower n w).ofLp a)) =
    (s * (fixedNumberPower n w).ofLp a) *
      ((s * conj ((fixedNumberPower n z).ofLp a)) * ⟪z, T w⟫_ℂ)
  rw [← hn]
  change (s * s) * _ = _
  ring

end QG.Scalar.Records
