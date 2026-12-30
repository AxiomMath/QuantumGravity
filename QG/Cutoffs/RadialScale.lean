import QG.Cutoffs.LogProfile
import QG.Oscillator.Filters

/-! A single rescaling puts the entire family of finite diagonals
above 1+N. Rescaling does not change differences of logarithms. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Oscillator

variable {hbar η : ℝ} {H : Hilbert} {n : ℕ} {hh : 0 < hbar}
  {U : H.E ≃ₗᵢ[ℂ] Osc n} {P : Expansion n}

namespace RadialTests

variable (R : RadialTests hh U P)

def factor := max 1 (R.μ 0 * (hbar / 2)^(R.K+1))⁻¹
def scaled (b : Series) (k : ℕ) (w : Wall) (l : ℕ) := R.factor * R.profile b k w l
def axis (b : Series) (k : ℕ) (w : Wall) (m : Occupation n) := R.scaled b k w (level m)

theorem factorOne : 1 ≤ R.factor := le_max_left _ _

theorem factorPos : 0 < R.factor := zero_lt_one.trans_le R.factorOne

theorem scaledOne (b : Series) (k : ℕ) (w : Wall) (l : ℕ) : 1 ≤ R.scaled b k w l :=
  one_le_mul_of_one_le_of_one_le R.factorOne (R.profileOne _ _ _ _)

theorem axisAbove (b : Series) {k : ℕ} (w : Wall) (m : Occupation n) :
    R.truncation k m + wallWeight hbar b (2*(R.K+k)) w m ≤ R.axis b k w m := by
  rw [← profileLevel]
  exact le_mul_of_one_le_left (zero_le_one.trans (R.profileOne _ _ _ _)) R.factorOne

theorem scaledLower (hn : 0 < n) (b : Series) {k : ℕ} (hk : 0 < k) (w : Wall) (l : ℕ) :
    1 + (l : ℝ) ≤ R.scaled b k w l := by
  let A := R.μ 0 * (hbar / 2)^(R.K+1)
  have hA : 0 < A := mul_pos (R.positive _) (by positivity)
  have ht : A * (1 + (l : ℝ)) ≤ R.term 0 l := by
    rw [term,Nat.add_zero]
    unfold A
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (le_self_pow₀
        (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by omega)) (by positivity)).trans
          (radialEigen_lower hh hn _ _)) (R.positive _).le
  have hf : R.term 0 l ≤ R.profile b k w l :=
    ((Finset.single_le_sum (f := fun i => R.term i l) (fun i _ => R.termNonneg i l)
      (Finset.mem_range.mpr hk)).trans (le_add_of_nonneg_right zero_le_one)).trans
        (le_add_of_nonneg_right (wallTermNonneg hh _ _ _ _ _))
  apply le_trans _ (mul_le_mul_of_nonneg_left (ht.trans hf) R.factorPos.le)
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (by positivity)
    ((inv_mul_cancel₀ hA.ne').ge.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hA.le))

theorem scaledStep (hn : 0 < n) (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ (b : Series) (w : Wall) (l : ℕ),
      let d := R.scaled b k w
      |Real.log (d (l+1)) - Real.log (d l)| * rootLevel l ≤ η + C/(1+l) := by
  obtain ⟨C,hC,ht⟩ := R.profileStep hn hη hη'
  have ha := R.factorPos
  refine ⟨R.factor * C,mul_nonneg ha.le hC,?_⟩
  filter_upwards [ht,eventually_gt_atTop 0] with k hk hk' b w l
  obtain ⟨h₀,h₁⟩ := hk b w l
  have hx := zero_lt_one.trans_le (R.scaledOne b k w l)
  have he : 0 ≤ R.scaled b k w (l+1) - R.scaled b k w l := by
    rw [scaled,scaled,← mul_sub]
    exact mul_nonneg ha.le h₀
  have hu : rootLevel l * (R.scaled b k w (l+1) - R.scaled b k w l) ≤
      η * R.scaled b k w l + R.factor * C := by
    unfold scaled rootLevel
    rw [← mul_sub,mul_left_comm,mul_left_comm η,← mul_add]
    exact mul_le_mul_of_nonneg_left h₁ ha.le
  apply (logStepOfIncrement hx he (Real.sqrt_nonneg _) hu).trans
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (mul_nonneg ha.le hC)
    (by positivity) (R.scaledLower hn b hk' w l))

theorem logarithms (hn : 0 < n) (b : Series) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ k in atTop, ∀ w, LogProfile (R.scaled b k w) L := by
  obtain ⟨C,hC,ht⟩ := R.scaledStep hn zero_lt_one le_rfl
  obtain ⟨A,hA,ha⟩ := R.profileBase b
  let L := max (1+C) (Real.log (R.factor*A))
  have hL : 0 < L := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨L,hL,?_⟩
  filter_upwards [ht,ha] with k hk hbase w
  refine ⟨hL.le,R.scaledOne _ _ _,?_,fun i => ?_⟩
  · exact (Real.log_le_log (zero_lt_one.trans_le (R.scaledOne _ _ _ _))
      (mul_le_mul_of_nonneg_left (hbase w) R.factorPos.le)).trans (le_max_right _ _)
  · exact (hk b w i).trans ((add_le_add le_rfl (div_le_self hC
      (le_add_of_nonneg_right (Nat.cast_nonneg _)))).trans (le_max_left _ _))

end RadialTests
end QG.Cutoffs
