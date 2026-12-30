import QG.Cutoffs.RadialStep

/-! At low occupation relative to the degree use both coefficients
of the pair. The factorial budget absorbs the ladder growth, even
after multiplication by one further square root. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Oscillator

variable {hbar M η : ℝ} {H : Hilbert} {n : ℕ} {hh : 0 < hbar}
  {U : H.E ≃ₗᵢ[ℂ] Osc n} {P : Expansion n}

private def allowance (hbar M : ℝ) (P : Expansion n) (d : ℕ) :=
  coeffNorm (P.layer d) * (2 * scale hbar * M^2 * (8 : ℝ)^d)^d

private theorem allowanceSummable (hh : 0 < hbar) (M : ℝ) (P : Expansion n) :
    Summable (allowance hbar M P) := by
  let C := 2 * scale hbar * M^2
  have hs := scale_pos hh
  have ht := (Real.summable_pow_div_factorial 8).tendsto_atTop_zero.const_mul C
  rw [mul_zero] at ht
  apply Summable.of_norm_bounded_eventually P.costs
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with d hd
  rw [← mul_div_assoc, div_le_one (by positivity)] at hd
  have hq := coeffNorm_nonneg (P.layer d)
  rw [allowance, Real.norm_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (by unfold C; positivity) hd d).trans
      (le_add_of_nonneg_left zero_le_one)) hq

private theorem allowanceBound (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)
    (P : Expansion n) {d : ℕ} (hd : 0 < d) (m : Occupation n)
    (hm : Real.sqrt (1 + level m) ≤ M * (2 : ℝ)^d) :
    Real.sqrt (1 + level m) * ‖core hh U (polyQuant hbar (P.layer d) (unitPoly hh U m))‖ ≤
      allowance hbar M P d := by
  let r := Real.sqrt (1 + level m)
  have hr : 1 ≤ r := Real.sqrt_one.ge.trans (Real.sqrt_le_sqrt (by linarith))
  have h₀ : 0 ≤ r := zero_le_one.trans hr
  have hs := scale_pos hh
  have hq := coeffNorm_nonneg (P.layer d)
  have hb : r * (2 * scale hbar * r * 2^d) ≤ 2 * scale hbar * M^2 * 8^d := by
    calc
      _ = (2 * scale hbar * 2^d) * r^2 := by ring
      _ ≤ (2 * scale hbar * 2^d) * (M * 2^d)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ hm 2) (by positivity)
      _ = _ := by
        rw [mul_pow, ← pow_mul, pow_mul' (2 : ℝ) d 2]
        rw [show (8 : ℝ) = 2 * 2^2 by norm_num, mul_pow (2 : ℝ) (2^2)]
        ring
  apply (mul_le_mul le_rfl (layerOnOccupation hh U m (P.layer d) (P.degree d))
    (norm_nonneg _) h₀).trans
  rw [mul_left_comm, allowance]
  apply mul_le_mul_of_nonneg_left _ hq
  refine (mul_le_mul_of_nonneg_right (le_self_pow₀ hr hd.ne') (by positivity)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hb d

theorem lowLevel {j l : ℕ} (hj : 0 < j) (hη : 0 < η)
    (hl : η * Real.sqrt (1 + (l : ℝ)) ≤ 4 * j) :
    Real.sqrt (1 + ((l+1 : ℕ) : ℝ)) ≤ (4/η + 1) * j := by
  have hr : Real.sqrt (1 + (l : ℝ)) ≤ (4/η) * j := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hη,mul_comm]
    exact hl
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  refine le_trans (b := Real.sqrt (1 + (l : ℝ)) + 1) ?_ (by linarith)
  apply Real.sqrt_le_iff.mpr
  push_cast
  refine ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt (show 0 ≤ 1 + (l : ℝ) by positivity), Real.sqrt_nonneg (1 + (l : ℝ))]

private theorem unitAtLevel (hn : 0 < n) (l : ℕ) : ∃ m : Occupation n, level m = l :=
  ⟨Pi.single ⟨0, hn⟩ l, by simp [level, Pi.single_apply]⟩

namespace RadialTests

variable (R : RadialTests hh U P)

def term (i l : ℕ) := R.μ i * radialEigen hbar n (R.K+i+1) l

theorem termNonneg (i l : ℕ) : 0 ≤ R.term i l :=
  mul_nonneg (R.positive _).le (radialEigen_nonneg hh _ _ _)

private theorem entryCost (i : ℕ) (m : Occupation n) :
    R.term i (level m) ≤ 2 * (‖core hh U
      (polyQuant hbar (P.layer (2*(R.K+i)+1)) (unitPoly hh U m))‖ + ‖core hh U
      (polyQuant hbar (P.layer (2*(R.K+i)+2)) (unitPoly hh U m))‖) := by
  let p := unitPoly hh U m
  let y := core hh U (weight hh U (R.part i) p)
  let t := P.evenSum hh U (R.K+i+1) p - P.evenSum hh U (R.K+i) p
  have hy : ‖y‖ = R.term i (level m) := by
    dsimp only [y,p]
    rw [weight_unitPoly, map_smul, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg (R.partNonneg i m), unitPoly_norm, mul_one]
    rfl
  have he : ‖t - y‖ ≤ dyadic (R.K+i+1+4) * ‖y‖ := R.error i p
  have hq : dyadic (R.K+i+1+4) ≤ 1/2 :=
    pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  have ht := norm_sub_le t (t-y)
  rw [sub_sub_cancel] at ht
  refine le_trans (b := 2 * ‖t‖) (by
    linarith [mul_le_mul_of_nonneg_right hq (norm_nonneg y)]) ?_
  simp only [t, Expansion.evenSum, Expansion.jet, P.termsAction hh U]
  rw [show 2*(R.K+i+1)+1 = 2*(R.K+i)+1+1+1 by omega, Finset.sum_range_succ,
    Finset.sum_range_succ, add_assoc, add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)

theorem lowAllowance (hn : 0 < n) (hη : 0 < η) :
    ∃ f : ℕ → ℝ, Summable f ∧ (∀ i, 0 ≤ f i) ∧ ∀ i l : ℕ,
      η * Real.sqrt (1 + (l : ℝ)) ≤ 4 * (R.K + i + 1 : ℕ) →
        Real.sqrt (1 + (l : ℝ)) * R.term i (l+1) ≤ f i := by
  let M := 4/η + 1
  let a := allowance hbar M P
  have hs := allowanceSummable hh M P
  have ho := hs.comp_injective (i := fun i => 2*(R.K+i)+1) (by intro x y h; dsimp only at h; omega)
  have he := hs.comp_injective (i := fun i => 2*(R.K+i)+2) (by intro x y h; dsimp only at h; omega)
  have ha (d) : 0 ≤ a d := by
    have := scale_pos hh
    have := coeffNorm_nonneg (P.layer d)
    unfold a allowance
    positivity
  refine ⟨_,(ho.add he).mul_left 2,fun i => mul_nonneg (by norm_num) (add_nonneg (ha _) (ha _)),
    fun i l hl => ?_⟩
  obtain ⟨m,hm⟩ := unitAtLevel hn (l+1)
  have haux (d : ℕ) (hd : R.K+i+1 ≤ d) :
      Real.sqrt (1 + (l : ℝ)) * ‖core hh U (polyQuant hbar (P.layer d) (unitPoly hh U m))‖ ≤ a d := by
    have hc : (R.K+i+1 : ℕ) ≤ 2^d := hd.trans Nat.lt_two_pow_self.le
    have hr : Real.sqrt (1 + level m) ≤ M * 2^d := by
      rw [hm]
      exact (lowLevel (by omega) hη hl).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity))
    apply le_trans _ (allowanceBound hh U P (by omega) m hr)
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by rw [hm]; push_cast; linarith))
      (norm_nonneg _)
  have hb := R.entryCost i m
  rw [hm] at hb
  apply (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)).trans
  rw [mul_left_comm, mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add (haux _ (by omega)) (haux _ (by omega))) (by norm_num)

end RadialTests
end QG.Cutoffs
