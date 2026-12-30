import QG.Cutoffs.BandCore

/-! Uniform first-order equivalence. The finite prefix has already
been absorbed into the comparison by a fixed scalar shift. -/

noncomputable section
namespace QG.Cutoffs
open ScalarModel Oscillator Spectral

variable {n g s : ℕ} {hbar c M : ℝ} {H : Hilbert} {hh : 0 < hbar}
    {U : H.E ≃ₗᵢ[ℂ] Osc n} {P : Expansion n}

private theorem compareNorms {v y z a : H.E} {e : ℝ} (hc : 0 ≤ c) (hM : |e| ≤ M)
    (hy : ‖v‖ ≤ ‖y‖) (hz : ‖v‖ ≤ ‖z‖)
    (he : y-z = a + e • v) (ha : ‖a‖ ≤ 1/2 * ‖z + (c : ℂ) • v‖) :
    ‖z‖ ≤ (2+c+2*M) * ‖y‖ ∧ ‖y‖ ≤ (2+c+2*M) * ‖z‖ := by
  have h₀ := norm_add_le z ((c : ℂ) • v)
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hc] at h₀
  have h₁ := norm_add_le a (e • v)
  rw [← he,norm_smul,Real.norm_eq_abs] at h₁
  have hb : ‖y-z‖ ≤ 1/2 * ‖z‖ + (c/2+M) * ‖v‖ := by
    nlinarith only [h₀,h₁,ha,mul_le_mul_of_nonneg_right hM (norm_nonneg v)]
  have hs : 0 ≤ c/2+M := add_nonneg (by positivity) ((abs_nonneg _).trans hM)
  constructor
  · have ht := norm_le_norm_sub_add z y
    rw [norm_sub_rev] at ht
    linarith [mul_le_mul_of_nonneg_left hy hs]
  · linarith [norm_le_norm_sub_add y z,mul_le_mul_of_nonneg_left hz hs,
      mul_nonneg hs (norm_nonneg z),norm_nonneg z]

namespace RadialTests

variable (R : RadialTests hh U P)

def comparisonCost (c M : ℝ) :=
  let B := R.factor * (2+c+2*M)
  max 1 (max B B)

theorem orderOneOf {c : ℝ} (hc : 0 < c)
    (ht : ∀ k, 0 < k → ∀ a : Occupation n → ℝ, (∀ i < k, R.part i ≤ a) →
      ∀ p, ‖R.correction k p‖ ≤
        1/2 * ‖core hh U (weight hh U a p) + (c : ℂ) • core hh U p‖)
    (M : ℝ) (hM : 0 ≤ M) (b : Series) (k : ℕ) (hk : 0 < k) (w : Wall)
    (A : ScalarModel.Oscillator H hbar g s) (h : R.Matches b k w A) (he : |1-A.bottom| ≤ M) :
    DiagonalComparison (A.dyn.energy.power 1) (occupationBasis hh U) (R.axis b k w)
      (R.comparisonCost c M) := by
  let B := 2+c+2*M
  have hB : 0 ≤ B := by unfold B; positivity
  have hs := R.factorPos
  apply h.compare (mul_nonneg hs.le hB)
  intro p
  let d := fun m : Occupation n => R.profile b k w (level m)
  let v := core hh U p
  let y := core hh U (R.extended b k w A.bottom p)
  let z := core hh U (weight hh U d p)
  have hv : ‖v‖ ≤ ‖y‖ := powerExpansive A.dyn.positive zero_le_one (h.graph p)
  have hz : ‖v‖ ≤ ‖z‖ := powerExpansive
    (weightNonnegative (occupationBasis hh U) d (fun _ => R.profileOne _ _ _ _))
    zero_le_one (weightOneGraph d p)
  have ha : ‖R.correction k p‖ ≤ 1/2 * ‖z + (c : ℂ) • v‖ :=
    ht k hk d (fun _ hi m => R.profileRetains b w hi m) p
  have hi : y-z = R.correction k p + (1-A.bottom) • v := by
    have hd : d = fun m => R.truncation k m + wallWeight hbar b (2*(R.K+k)) w m :=
      funext (R.profileLevel b k w)
    dsimp only [y,z,correction,extended,Expansion.evenSum,v]
    rw [hd, weight_add, LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,
      Module.End.one_apply,map_add,map_add,map_smul,Complex.coe_smul,wall_quant_core]
    abel
  obtain ⟨h₁,h₂⟩ := compareNorms hc.le he hv hz hi ha
  have hnorm : ‖core hh U (weight hh U (R.axis b k w) p)‖ = R.factor * ‖z‖ := by
    rw [show R.axis b k w = fun m => R.factor * d m from rfl,weight_scale,
      LinearMap.smul_apply,map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hs.le]
  dsimp only
  rw [hnorm]
  constructor
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₁ hs.le
  · apply h₂.trans
    exact mul_le_mul (le_mul_of_one_le_left hB R.factorOne)
      (le_mul_of_one_le_left (norm_nonneg _) R.factorOne) (norm_nonneg _) (mul_nonneg hs.le hB)

theorem orderOne (hn : 0 < n) (M : ℝ) (hM : 0 ≤ M) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (b : Series) (k : ℕ), 0 < k → ∀ (w : Wall)
      (A : ScalarModel.Oscillator H hbar g s), R.Matches b k w A → |1-A.bottom| ≤ M →
      DiagonalComparison (A.dyn.energy.power 1) (occupationBasis hh U) (R.axis b k w) B := by
  obtain ⟨c,hc,ht⟩ := R.through hn
  exact ⟨R.comparisonCost c M,le_max_left _ _,R.orderOneOf hc ht M hM⟩

end RadialTests
end QG.Cutoffs
