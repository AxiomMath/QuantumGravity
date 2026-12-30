import QG.Cutoffs.RadialLow
import QG.Cutoffs.Temporary

/-! The wall is small throughout the region where its relative
increment could be large. The bound is uniform in the strength. -/

noncomputable section
open Filter
namespace QG.Cutoffs
open ScalarModel Oscillator

variable {hbar η : ℝ} {n : ℕ}

def wallTerm (hbar : ℝ) (n : ℕ) (b : Series) (w : Wall) (k l : ℕ) :=
  w.val * b.wall (2*k) * radialEigen hbar n (k+1) l

theorem wallTermNonneg (hh : 0 < hbar) (n : ℕ) (b : Series) (w : Wall) (k l : ℕ) :
    0 ≤ wallTerm hbar n b w k l :=
  mul_nonneg (mul_nonneg (zero_le_one.trans w.property.1) (b.confine _).1.le)
    (radialEigen_nonneg hh _ _ _)

private theorem lowWall (hh : 0 < hbar) (n : ℕ) (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∀ (b : Series) (w : Wall) (l : ℕ),
      η * Real.sqrt (1 + (l : ℝ)) ≤ 4 * (k+1 : ℕ) →
      Real.sqrt (1 + (l : ℝ)) * wallTerm hbar n b w k (l+1) ≤ 2 * (4/η + 1) := by
  let M := 4/η + 1
  let A := hbar * (2 * (M^2 + 1) + n)
  have ht : Tendsto (fun k : ℕ => ((k+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  filter_upwards [ht.eventually_ge_atTop (6*A)] with k hk b w l hl
  let j : ℝ := (k+1 : ℕ)
  have hj : 1 ≤ j := by unfold j; push_cast; linarith
  have hpos := zero_lt_one.trans_le hj
  have hj' : j ≤ j^2 := le_self_pow₀ hj (by decide)
  have hp := lowLevel (by omega) hη hl
  have hl' : ((l+1 : ℕ) : ℝ) ≤ M^2 * j^2 := by
    have hu := (Real.sqrt_le_iff.mp hp).2
    rw [mul_pow] at hu
    dsimp only [M,j]
    linarith
  have hA : hbar * (2 * (((l+1 : ℕ) : ℝ) + j) + n) ≤ Real.exp j := by
    have he := Real.pow_div_factorial_le_exp j hpos.le 3
    norm_num at he
    calc
      _ ≤ A * j^2 := by
        unfold A
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hh.le
        nlinarith [le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) n) (hj.trans hj')]
      _ ≤ j^3 / 6 := by
        have hx : 6*A ≤ j := hk
        nlinarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg j)]
      _ ≤ _ := he
  have hu : radialEigen hbar n (k+1) (l+1) ≤ Real.exp (j*j) := by
    apply (radialGrowing hh _ _ _).trans
    apply (pow_le_pow_left₀ (by positivity) hA (k+1)).trans
    rw [← Real.exp_nat_mul]
  have hw := b.confine (2*k)
  have hb : wallTerm hbar n b w k (l+1) ≤ 2 * Real.exp (-(2*j)^2) * Real.exp (j*j) := by
    have hi : (↑(2*k) : ℝ) + 2 = 2*j := by unfold j; push_cast; ring
    rw [← hi]
    exact mul_le_mul (mul_le_mul w.property.2 hw.2 hw.1.le (by norm_num)) hu
      (radialEigen_nonneg hh _ _ _) (by positivity)
  have hs : Real.sqrt (1 + (l : ℝ)) ≤ M * Real.exp j :=
    (Real.sqrt_le_sqrt (by push_cast; linarith :
      1 + (l : ℝ) ≤ 1 + ((l+1 : ℕ) : ℝ))).trans (hp.trans
        (mul_le_mul_of_nonneg_left (le_trans (by linarith) (Real.add_one_le_exp j))
          (by positivity)))
  apply (mul_le_mul hs hb (wallTermNonneg hh _ _ _ _ _) (by unfold M; positivity)).trans
  calc
    _ = 2 * M * (Real.exp j * Real.exp (-(2*j)^2) * Real.exp (j*j)) := by ring
    _ ≤ 2 * M := by
      apply mul_le_of_le_one_right (by unfold M; positivity)
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
      nlinarith

theorem wallIncrement (hh : 0 < hbar) (hn : 0 < n) (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ᶠ k : ℕ in atTop, ∀ (b : Series) (w : Wall) (l : ℕ),
      let f := wallTerm hbar n b w k
      0 ≤ f (l+1) - f l ∧
        Real.sqrt (1 + (l : ℝ)) * (f (l+1) - f l) ≤ η * f l + 2 * (4/η + 1) := by
  filter_upwards [lowWall hh n hη] with k hk b w l
  have hc := mul_nonneg (zero_le_one.trans w.property.1) (b.confine (2*k)).1.le
  dsimp only
  constructor
  · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (radialIncreasing hh n (k+1) l) hc)
  rcases le_total (η * Real.sqrt (1 + (l : ℝ))) (4 * (k+1 : ℕ)) with hl | hl
  · exact (mul_le_mul_of_nonneg_left (sub_le_self _ (wallTermNonneg hh _ _ _ _ _))
      (Real.sqrt_nonneg _)).trans ((hk b w l hl).trans
        (le_add_of_nonneg_left (mul_nonneg hη.le (wallTermNonneg hh _ _ _ _ _))))
  · apply le_trans _ (le_add_of_nonneg_right (by positivity))
    unfold wallTerm
    rw [← mul_sub, mul_left_comm, mul_left_comm η]
    exact mul_le_mul_of_nonneg_left (radialHigh hh hn hη hη' _ _ hl) hc

end QG.Cutoffs
