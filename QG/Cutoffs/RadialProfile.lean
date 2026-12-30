import QG.Cutoffs.RadialWall
import QG.Cutoffs.Coercive

/-! One logarithmic estimate for every late truncation, including
its wall. The small coefficient of the main term is free. -/

noncomputable section
open Filter
namespace QG.Cutoffs
open ScalarModel Oscillator

variable {hbar η : ℝ} {H : Hilbert} {n : ℕ} {hh : 0 < hbar}
  {U : H.E ≃ₗᵢ[ℂ] Osc n} {P : Expansion n}

namespace RadialTests

variable (R : RadialTests hh U P)

def profile (b : Series) (k : ℕ) (w : Wall) (l : ℕ) : ℝ :=
  ((∑ i ∈ Finset.range k, R.term i l) + 1) + wallTerm hbar n b w (R.K+k) l

theorem profileOne (b : Series) (k : ℕ) (w : Wall) (l : ℕ) : 1 ≤ R.profile b k w l :=
  (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => R.termNonneg _ _)).trans
    (le_add_of_nonneg_right (wallTermNonneg hh _ _ _ _ _))

theorem profileLevel (b : Series) (k : ℕ) (w : Wall) (m : Occupation n) :
    R.profile b k w (level m) =
      R.truncation k m + wallWeight hbar b (2*(R.K+k)) w m := by
  rw [profile, wallWeight, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rfl

theorem profileRetains (b : Series) {k i : ℕ} (w : Wall) (hi : i < k) (m : Occupation n) :
    R.part i m ≤ R.profile b k w (level m) := by
  rw [profileLevel]
  exact R.present hi b _ w m

theorem profileBase (b : Series) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ k in atTop, ∀ w : Wall, R.profile b k w 0 ≤ A := by
  have ht : Tendsto (fun k => 2*(R.K+k)) atTop atTop :=
    tendsto_atTop_mono (fun i => show id i ≤ 2*(R.K+i) by dsimp; omega) tendsto_id
  refine ⟨R.diagonal 0 + 2,add_pos (R.diagonalPos _) (by norm_num),?_⟩
  filter_upwards [ht.eventually (radialWallBound hh n 0 b)] with k hk w
  have h := hk w
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at h
  have hw : wallTerm hbar n b w (R.K+k) 0 ≤ 2 :=
    h.trans (mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))))
  have hf : Summable fun i => R.term i 0 := by
    have hs := R.summable 0
    simp only [part, radialPart, level_zero] at hs
    exact hs
  have h₀ : R.diagonal 0 = (∑' i, R.term i 0) + 1 := by
    simp only [diagonal, part, radialPart, level_zero, term]
  rw [profile,h₀]
  exact add_le_add (add_le_add_left (hf.sum_le_tsum _ (fun i _ => R.termNonneg i 0)) _) hw

private theorem termStep (hη : 0 < η) (hη' : η ≤ 1) (hn : 0 < n) {f : ℕ → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hlow : ∀ i l : ℕ, η * Real.sqrt (1 + (l : ℝ)) ≤ 4 * (R.K+i+1 : ℕ) →
      Real.sqrt (1 + (l : ℝ)) * R.term i (l+1) ≤ f i) (i l : ℕ) :
    Real.sqrt (1 + (l : ℝ)) * (R.term i (l+1) - R.term i l) ≤ η * R.term i l + f i := by
  rcases le_total (η * Real.sqrt (1 + (l : ℝ))) (4 * (R.K+i+1 : ℕ)) with hl | hl
  · exact (mul_le_mul_of_nonneg_left (sub_le_self _ (R.termNonneg _ _))
      (Real.sqrt_nonneg _)).trans ((hlow _ _ hl).trans
        (le_add_of_nonneg_left (mul_nonneg hη.le (R.termNonneg _ _))))
  · apply le_trans _ (le_add_of_nonneg_right (hf _))
    unfold term
    rw [← mul_sub, mul_left_comm, mul_left_comm η]
    exact mul_le_mul_of_nonneg_left (radialHigh hh hn hη hη' _ _ hl) (R.positive i).le

theorem profileStep (hn : 0 < n) (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ (b : Series) (w : Wall) (l : ℕ),
      let d := R.profile b k w
      0 ≤ d (l+1) - d l ∧
        Real.sqrt (1 + (l : ℝ)) * (d (l+1) - d l) ≤ η * d l + C := by
  obtain ⟨f,hs,hf,hlow⟩ := R.lowAllowance hn hη
  have ht : Tendsto (fun k => R.K+k) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_left i R.K) tendsto_id
  refine ⟨(∑' i, f i) + 2 * (4/η + 1),add_nonneg (tsum_nonneg hf) (by positivity),?_⟩
  filter_upwards [ht.eventually (wallIncrement hh hn hη hη')] with k hk b w l
  obtain ⟨hwn,hw⟩ := hk b w l
  dsimp only [profile]
  rw [add_sub_add_comm, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  constructor
  · exact add_nonneg (Finset.sum_nonneg fun i _ => sub_nonneg.mpr
      (mul_le_mul_of_nonneg_left (radialIncreasing hh _ _ _) (R.positive i).le)) hwn
  · have hu := Finset.sum_le_sum (s := Finset.range k)
      (fun i _ => R.termStep hη hη' hn hf hlow i l)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hu
    rw [mul_add]
    linarith [hs.sum_le_tsum (Finset.range k) (fun i _ => hf i)]

end RadialTests

theorem logStepOfIncrement {r x y C : ℝ} (hx : 0 < x) (hxy : 0 ≤ y-x) (hr : 0 ≤ r)
    (h : r * (y-x) ≤ η*x + C) :
    |Real.log y - Real.log x| * r ≤ η + C/x := by
  have hl := sub_nonneg.mpr (Real.log_le_log hx (sub_nonneg.mp hxy))
  have hy : 0 < y := hx.trans_le (sub_nonneg.mp hxy)
  rw [abs_of_nonneg hl, ← Real.log_div hy.ne' hx.ne']
  apply (mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (div_pos hy hx)) hr).trans
  apply le_of_mul_le_mul_right _ hx
  field_simp
  linarith

end QG.Cutoffs
