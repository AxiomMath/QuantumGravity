import QG.Cutoffs.Entire

/-! The radial comparison at a single site. Each finite error covers
both the odd and the even homogeneous layer. Testing the bound on one
occupation recovers finiteness of the infinite diagonal from the very
same layer prices. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Oscillator

variable {H : Hilbert} {hbar : ℝ} {n : ℕ}

def Expansion.evenSum (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)
    (P : Expansion n) (j : ℕ) (p : CorePoly n) :=
  core hh U (polyQuant hbar (P.jet (2*j)) p)

theorem Expansion.increments (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)
    (P : Expansion n) (k : ℕ) (p : CorePoly n) :
    Summable fun i => ‖P.evenSum hh U (k+i+1) p - P.evenSum hh U (k+i) p‖ := by
  let f := fun d => core hh U (polyQuant hbar (P.layer d) p)
  have hs : Summable fun d => ‖f d‖ := P.appliedNorm hh U p
  have ho := hs.comp_injective (i := fun i => 2*(k+i)+1) (by intro a b h; dsimp only at h; omega)
  have he := hs.comp_injective (i := fun i => 2*(k+i)+2) (by intro a b h; dsimp only at h; omega)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (ho.add he)
  intro i
  simp only [evenSum, jet, P.termsAction hh U, Function.comp_apply]
  rw [show 2*(k+i+1)+1 = 2*(k+i)+1+1+1 by omega,
    Finset.sum_range_succ, Finset.sum_range_succ, add_assoc, add_sub_cancel_left]
  exact norm_add_le _ _

def radialPart (hbar : ℝ) (j : ℕ) (μ : ℝ) (m : Occupation n) :=
  μ * radialEigen hbar n j (level m)

/-- The first retained power is K+1. At step i, μ i is the multiplier of the block owning
the degree 2(K+i+1). -/
structure RadialTests (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (P : Expansion n) where
  K : ℕ
  μ : ℕ → ℝ
  positive : ∀ i, 0 < μ i
  error : ∀ i p,
    let j := K+i+1
    let y := core hh U (weight hh U (radialPart hbar j (μ i)) p)
    ‖P.evenSum hh U j p - P.evenSum hh U (K+i) p - y‖ ≤ dyadic (j+4) * ‖y‖

namespace RadialTests
variable {hh : 0 < hbar} {U : H.E ≃ₗᵢ[ℂ] Osc n} {P : Expansion n} (R : RadialTests hh U P)

def part (i : ℕ) : Occupation n → ℝ := radialPart hbar (R.K+i+1) (R.μ i)

theorem partNonneg (i : ℕ) (m : Occupation n) : 0 ≤ R.part i m :=
  mul_nonneg (R.positive i).le (radialEigen_nonneg hh _ _ _)

theorem summable (m : Occupation n) : Summable fun i => R.part i m := by
  let p := unitPoly hh U m
  apply Summable.of_nonneg_of_le (fun i => R.partNonneg i m) _
    ((P.increments hh U R.K p).mul_left 2)
  intro i
  let y := core hh U (weight hh U (R.part i) p)
  let t := P.evenSum hh U (R.K+i+1) p - P.evenSum hh U (R.K+i) p
  have hy : ‖y‖ = R.part i m := by
    dsimp only [y,p]
    rw [weight_unitPoly, map_smul, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg (R.partNonneg i m), unitPoly_norm, mul_one]
  have he : ‖t - y‖ ≤ dyadic (R.K+i+1+4) * ‖y‖ := R.error i p
  have hq : dyadic (R.K+i+1+4) ≤ 1/2 := by
    exact pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  have ht := norm_sub_le t (t-y)
  rw [sub_sub_cancel] at ht
  change R.part i m ≤ 2 * ‖t‖
  linarith [mul_le_mul_of_nonneg_right hq (norm_nonneg y)]

def diagonal (m : Occupation n) : ℝ := (∑' i, R.part i m) + 1

theorem diagonalPos (m : Occupation n) : 0 < R.diagonal m :=
  add_pos_of_nonneg_of_pos (tsum_nonneg fun i => R.partNonneg i m) one_pos

theorem below (i : ℕ) (m : Occupation n) : R.part i m ≤ R.diagonal m :=
  ((R.summable m).le_tsum i (fun j _ => R.partNonneg j m)).trans
    (le_add_of_nonneg_right zero_le_one)

theorem contribution (hn : 0 < n) (i : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ m, c * powerWeight (R.K+i+1) m ≤ R.part i m := by
  refine ⟨R.μ i * (hbar / 2)^(R.K+i+1), mul_pos (R.positive _) (by positivity), fun m => ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (radialEigen_lower hh hn _ _) (R.positive _).le

theorem lower (hn : 0 < n) (i : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ m, c * powerWeight (R.K+i+1) m ≤ R.diagonal m := by
  obtain ⟨c,hc,h⟩ := R.contribution hn i
  exact ⟨c,hc,fun m => (h m).trans (R.below i m)⟩

theorem dominates (hn : 0 < n) (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ m, c * powerWeight k m ≤ R.diagonal m := by
  obtain ⟨c,hc,h⟩ := R.lower hn k
  exact ⟨c,hc,fun m => (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg (level m)))
      (show k ≤ R.K+k+1 by omega)) hc.le).trans (h m)⟩

theorem escapes (hn : 0 < n) : Tendsto R.diagonal cofinite atTop := by
  obtain ⟨_,hc,h⟩ := R.lower hn 0
  exact weight_cofinite hc R.K h

end RadialTests
end QG.Cutoffs
