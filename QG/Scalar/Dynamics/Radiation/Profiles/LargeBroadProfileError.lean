import QG.Scalar.Fields.Newton.Profiles.NewtonProfilePolynomial
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadControlled

noncomputable section

open Filter
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition Fields QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

/-- The centered Taylor remainder on a joint column gains one small factor
per insertion, with a subpower cost for the derivative and the last column. -/
theorem broad_profile_error {H : Hilbert} {E : Spectrum H} {L : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (A : ℕ → Spectral H ℝ) (U : ℕ → Unitary H H)
    {χ : ℕ → ℝ → ℝ} (hχ : ∀ᶠ n in atTop, ContDiff ℝ ∞ (χ n) ∧ ∀ q, |χ n q| ≤ 1)
    (a : ℕ → ℝ) (k : ℕ) {M : ℕ → ℝ} (hM : subpower atTop L M 0)
    (hd : ∀ᶠ n in atTop, ∀ z, ‖iteratedDeriv (k + 1) (χ n) z‖ ≤ M n)
    {K : ℕ → Module.End ℂ (movingEnergyCore E)}
    (hK : BroadControlled E L (fun n => (L n : ℂ) • K n))
    (hG : ∀ᶠ n in atTop, ∀ i (v : movingEnergyCore E),
      Graph ((A n).mult ((fun q : ℝ => ((q - a n : ℝ) : ℂ)) ^ i))
        (U n v.1) (U n (((K n) ^ i) v).1))
    {v : ℕ → movingEnergyCore E} (hv : Einstein.JointColumn E L (fun n => (v n).1)) :
    ∀ᶠ n in atTop, ‖(A n).bounded (fun q => (χ n q : ℂ)) (U n (v n).1) -
      U n (newtonProfilePolynomial (χ n) (a n) k (K n) (v n)).1‖ ≤ L n ^ (-(k : ℝ)) := by
  let T (n : ℕ) := (L n : ℂ) • K n
  let w (n : ℕ) := (T n ^ (k + 1)) (v n)
  have hw : Einstein.JointColumn E L (fun n => (w n).1) := hK.pow (k + 1) v hv
  obtain ⟨B, hB, hGraph⟩ := hw.price hL 0
  have hHalf : (0 : ℝ) < 1 / 2 := by norm_num
  filter_upwards [hχ, hd, hG, hL.eventually_gt_atTop (0 : ℝ), hGraph,
    hM (1 / 2) hHalf, hB (1 / 2) hHalf] with n hχn hDer hCols hLn hGraphAt hMAt hBAt
  have hM₀ : 0 ≤ M n := (norm_nonneg _).trans (hDer 0)
  have hMNorm : M n ≤ L n ^ (1 / 2 : ℝ) :=
    (le_abs_self _).trans (by simpa only [zero_add] using hMAt)
  obtain ⟨_, z, hz, hzNorm⟩ := hGraphAt
  have hwEq : (w n).1 = z := (powerZero E _ _).mp (by simpa only [Nat.cast_zero] using hz)
  have hwNorm : ‖(w n).1‖ ≤ L n ^ (1 / 2 : ℝ) := by
    rw [hwEq]
    exact hzNorm.trans ((le_abs_self _).trans (by simpa only [zero_add] using hBAt))
  have hScale : ‖(w n).1‖ = (L n) ^ (k + 1) * ‖(((K n) ^ (k + 1)) (v n)).1‖ := by
    simp only [w, T, smul_pow, LinearMap.smul_apply, Submodule.coe_smul_of_tower, norm_smul,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg hLn.le]
  have hNext : ‖(((K n) ^ (k + 1)) (v n)).1‖ ≤ (L n) ^ (1 / 2 - ((k + 1 : ℕ) : ℝ)) := by
    rw [hScale, ← Real.rpow_natCast] at hwNorm
    rw [Real.rpow_sub hLn]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hLn _)).2 (by simpa only [mul_comm] using hwNorm)
  have hb : IsBoundedBorel (fun q => (χ n q : ℂ)) :=
    ⟨hχn.1.continuous.measurable.complex_ofReal, 1, fun q => by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hχn.2 q⟩
  have hTaylor := newton_profile_taylor (A n) hχn.1 hb k hM₀ hDer (a n) (U n (v n).1)
    (fun i => U n (((K n) ^ i) (v n)).1) (fun i _ => hCols i (v n))
  have hPoly : U n (newtonProfilePolynomial (χ n) (a n) k (K n) (v n)).1 =
      ∑ i ∈ Finset.range (k + 1), ((iteratedDeriv i (χ n) (a n) / i.factorial : ℝ) : ℂ) •
        U n (((K n) ^ i) (v n)).1 := by
    change U n ((movingEnergyCore E).subtype (newtonProfilePolynomial (χ n) (a n) k (K n) (v n))) = _
    simp only [newtonProfilePolynomial, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    rfl
  rw [← hPoly, (U n).norm_map] at hTaylor
  calc
    _ ≤ M n * ‖(((K n) ^ (k + 1)) (v n)).1‖ := hTaylor
    _ ≤ (L n) ^ (1 / 2 : ℝ) * (L n) ^ (1 / 2 - ((k + 1 : ℕ) : ℝ)) :=
      mul_le_mul hMNorm hNext (norm_nonneg _) (Real.rpow_nonneg hLn.le _)
    _ = _ := by
      rw [← Real.rpow_add hLn, Nat.cast_add, Nat.cast_one]
      congr 1
      ring

end QG.Scalar.Dynamics.Radiation
