import QG.Scalar.Geometry.Flow.EnergyGrowth
import QG.Scalar.Geometry.Flow.CommutatorBound

/-! The order-m growth inequality from a bound at order m-1. -/

noncomputable section
open Set

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)

/-- A bound at the preceding order makes the derivative of the
higher-order Sobolev energy quadratic in the higher-order norm. -/
theorem high_growth {r : ℝ} (hr : 0 < r) (h : G.TameRemainders r) :
    ∃ r₀ > 0, r₀ ≤ G.radius ∧ ∀ m : ℕ, 7 ≤ m → ∀ L : ℝ, 0 ≤ L → ∃ Q > 0,
      ∀ {s T : ℝ} {N : ℕ} {y : Amp} {u : ℝ → Amp}, s ≤ r₀ →
        solves s (fun z => energyCutoff N (G.grad z)) y u T →
        ∀ t, |t| ≤ T → xNorm (m - 1) (u t) ≤ L →
          ∃ d, HasDerivAt (fun τ => B.sobolevEnergy m (u τ)) d t ∧
            |d| ≤ Q * xNorm m (u t) ^ 2 := by
  obtain ⟨rE, hrE, hrEG, hE⟩ := G.sobolev_growth
  let r₀ := min rE r
  have h₀E : r₀ ≤ rE := min_le_left _ _
  have h₀R : r₀ ≤ r := min_le_right _ _
  refine ⟨r₀, lt_min hrE hr, h₀E.trans hrEG, ?_⟩
  intro m hm L hL
  obtain ⟨C, hC, hEd⟩ := hE m
  obtain ⟨D, hD, hrem⟩ := h m (by omega)
  let P := D * (max 1 L) ^ (m + 1) * L
  have hP : 0 ≤ P := mul_nonneg
    (mul_nonneg hD.le (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)) hL
  let Q := C * (L + P) + 1
  have hQ : 0 < Q := add_pos_of_nonneg_of_pos (mul_nonneg hC.le (add_nonneg hL hP)) zero_lt_one
  refine ⟨Q, hQ, ?_⟩
  intro s T N y u hs hu t ht huL
  have ht' := abs_le.mp ht
  let z := u t
  have hz : inBall s z := (hu.2 t ht').1
  have hzr : inBall r z := ⟨hz.1, hz.2.trans_le (hs.trans h₀R)⟩
  have hzS := (hu.2 t ht').2.1
  let R := P * xNorm m z
  have hR : 0 ≤ R := mul_nonneg hP (xNorm_nonneg _ _)
  have hRb (n : ℕ) (hn : n ≤ m) (a : Fin n → Axis) :
      normAmp (vectorField (energyCutoff N (G.wordRemainder a z))) ≤ R := by
    have hmax : max 1 (xNorm (m - 1) z) ≤ max 1 L := max_le_max le_rfl huL
    have hpow := pow_le_pow_left₀ (zero_le_one.trans (le_max_left 1 (xNorm (m - 1) z))) hmax (m + 1)
    exact (hrem z hzr hzS n hn a N).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hpow hD.le) huL (xNorm_nonneg _ _)
        (mul_nonneg hD.le (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _))) (xNorm_nonneg _ _))
  obtain ⟨d, hd, hdb⟩ := hEd (hs.trans h₀E) hu t ht R hR hRb
  have hz₃ : xNorm 3 z ≤ L := ((lower_X (n := 3) (by omega) (hzS (m - 1))).2).trans huL
  refine ⟨d, hd, hdb.trans ?_⟩
  calc
    _ ≤ C * (L * xNorm m z ^ 2 + R * xNorm m z) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hz₃ (sq_nonneg _)) le_rfl) hC.le
    _ = C * (L + P) * xNorm m z ^ 2 := by dsimp only [R]; ring
    _ ≤ Q * xNorm m z ^ 2 := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)

end PhaseGradient
end QG.Scalar.Geometry.Dirichlet
