import QG.Cutoffs.Relative

/-! A common bound on the finite prefix allows the same shift in the
relative bound for every member of a family. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Oscillator

variable {H : Hilbert} {hbar : ℝ} {n : ℕ} {hh : 0 < hbar} {U : H.E ≃ₗᵢ[ℂ] Osc n}
    {P : Expansion n}

namespace RadialTests

variable (R : RadialTests hh U P)

/-- Bound on the action of the beginning of the series. Presentations
can be changed without selecting new Taylor coefficients. -/
def Prefix (C : ℝ) : Prop :=
  ∀ p, ‖P.evenSum hh U R.K p‖ ≤ C * ‖core hh U (weight hh U (powerWeight R.K) p)‖

theorem prefixBound : ∃ C : ℝ, 0 ≤ C ∧ R.Prefix C := by
  obtain ⟨C,hC,hp⟩ := polyQuant_norm_bound hh U R.K
  exact ⟨C * coeffNorm (P.jet (2*R.K)),mul_nonneg hC.le (coeffNorm_nonneg _),
    hp _ (P.jetDegree _)⟩

theorem initialOf {C a c : ℝ} (hC : 0 ≤ C) (hp : R.Prefix C)
    (hD : ∀ m, a * powerWeight (R.K+0+1) m ≤ R.part 0 m)
    (hx : ∀ x : ℝ, 0 ≤ x → (C+1) * x^R.K ≤ 1/4 * (a * x^(R.K+1) + c))
    (f : Occupation n → ℝ) (hf : ∀ m, R.part 0 m + c ≤ f m) (p : CorePoly n) :
    ‖R.correction 0 p‖ ≤ 1/4 * ‖core hh U (weight hh U f p)‖ := by
  let M := C + 1
  have hM : 0 ≤ M := add_nonneg hC zero_le_one
  have h₁ := weight_norm_le hh U (a := fun _ => 1) (b := powerWeight R.K) (fun m => by
    rw [abs_one,powerWeight]
    exact one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg (level m)))) p
  rw [weight_one, Module.End.one_apply] at h₁
  have h₂ := weight_norm_scaled_le hh U (a := powerWeight R.K)
    (b := f) (s := M) (t := 1/4) (by norm_num) (fun m => by
      rw [abs_of_nonneg (mul_nonneg hM (powerWeight_pos _ _).le)]
      exact (hx (1+level m) (by positivity)).trans
        (mul_le_mul_of_nonneg_left ((add_le_add_left (hD m) c).trans (hf m)) (by norm_num))) p
  rw [abs_of_nonneg hM] at h₂
  rw [correctionZero]
  refine (norm_sub_le _ _).trans (le_trans ?_ h₂)
  dsimp only [M]
  rw [add_mul, one_mul]
  exact add_le_add (hp p) h₁

theorem throughOf {c : ℝ} (hc : 0 < c)
    (hi : ∀ a : Occupation n → ℝ, (∀ m, R.part 0 m + c ≤ a m) →
      ∀ p, ‖R.correction 0 p‖ ≤ 1/4 * ‖core hh U (weight hh U a p)‖)
    (k : ℕ) (hk : 0 < k) (a : Occupation n → ℝ) (ha : ∀ i < k, R.part i ≤ a)
    (p : CorePoly n) :
    ‖R.correction k p‖ ≤ 1/2 * ‖core hh U (weight hh U a p) + (c : ℂ) • core hh U p‖ := by
  let f := fun m => a m + c
  have h := hi f (fun m => add_le_add_left (ha 0 hk m) _) p
  have he := R.tailBound p k (a := f) (fun i hl m =>
    (ha i hl m).trans (le_add_of_nonneg_right hc.le))
  rw [dist_comm,dist_eq_norm] at he
  rw [← weight_shift]
  apply (norm_le_norm_sub_add _ (R.correction 0 p)).trans
  change _ ≤ 1/2 * ‖core hh U (weight hh U f p)‖
  linarith [norm_nonneg (core hh U (weight hh U f p))]

end RadialTests
end QG.Cutoffs
