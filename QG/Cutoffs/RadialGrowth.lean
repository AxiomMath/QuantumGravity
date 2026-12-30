import QG.Cutoffs.RadialScale

/-! Any prescribed positive amount of square-root damping dominates
every fixed power of every late diagonal. The power, then the damping,
are fixed before the degree threshold and the wall varies freely. -/

noncomputable section
open Filter
namespace QG.Cutoffs
open ScalarModel Oscillator

variable {hbar β : ℝ} {H : Hilbert} {n : ℕ} {hh : 0 < hbar}
  {U : H.E ≃ₗᵢ[ℂ] Osc n} {P : Expansion n}

namespace RadialTests
variable (R : RadialTests hh U P)

theorem sublinear (hn : 0 < n) (b : Series) (hβ : 0 < β) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ k in atTop, ∀ (w : Wall) (l : ℕ),
      Real.log (R.scaled b k w l) ≤ A + β * rootLevel l := by
  let η := min 1 (β/6)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨C,hC,hs⟩ := R.scaledStep hn hη (min_le_left _ _)
  obtain ⟨L,hL,ht⟩ := R.logarithms hn b
  obtain ⟨m,hm⟩ := exists_nat_gt (C/η)
  have h₀ : 3 * (η+η) ≤ β := by linarith [show η ≤ β/6 from min_le_right _ _]
  have hr := zero_le_one.trans (rootLevelOne m)
  refine ⟨3 * L * rootLevel m,by positivity,?_⟩
  filter_upwards [hs,ht] with k hk hl w l
  have hlim := (hl w).upper m
  have hpos := zero_le_one.trans (rootLevelOne l)
  rcases le_total l m with h | h
  · exact ((hl w).upper l).trans
      ((mul_le_mul_of_nonneg_left (rootLevelMono h) (by positivity)).trans
        (le_add_of_nonneg_right (by positivity)))
  have hsmall (i) (hi : m ≤ i) :
      |Real.log (R.scaled b k w (i+1)) - Real.log (R.scaled b k w i)| * rootLevel i ≤ η+η := by
    apply (hk b w i).trans
    apply add_le_add le_rfl
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hη] at hm
    nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hi) hη.le]
  have hu := (le_abs_self _).trans (logTelescope
    (f := fun i => Real.log (R.scaled b k w i)) (by positivity) hsmall h)
  have hcost := mul_le_mul_of_nonneg_right h₀ hpos
  linarith [mul_nonneg (show 0 ≤ 3*(η+η) by positivity) hr]

theorem rootGrowth (hn : 0 < n) (b : Series) (hβ : 0 < β) (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, ∀ (w : Wall) (m : Occupation n),
      R.axis b k w m ^ p * Real.exp (-β * Real.sqrt (level m)) ≤ C := by
  let a := β / (p + 1 : ℝ)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨A,hA,ht⟩ := R.sublinear hn b ha
  refine ⟨Real.exp (p * A + β),Real.exp_pos _,?_⟩
  filter_upwards [ht] with k hk w m
  have h₀ := zero_lt_one.trans_le (R.scaledOne b k w (level m))
  have hs : rootLevel (level m) ≤ 1 + Real.sqrt (level m) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by
      nlinarith [Real.sqrt_nonneg (level m), Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (level m))]⟩
  have hc : (p : ℝ) * a ≤ β := by
    rw [show a = β / (p + 1 : ℝ) by rfl, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  rw [axis,← Real.exp_log h₀,← Real.exp_nat_mul,← Real.exp_add, Real.exp_le_exp]
  have hu := mul_le_mul_of_nonneg_left (hk w (level m)) (Nat.cast_nonneg (α := ℝ) p)
  nlinarith only [hu,mul_le_mul hc hs (zero_le_one.trans (rootLevelOne _)) hβ.le]

end RadialTests
end QG.Cutoffs
