import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadJetAlgebra
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileProduct

/-! Cubic factorization of the ordered Newton profile remainder. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

/-- The first three coefficients and the cubic remainder preserve joint columns. -/
theorem broad_jet_factor {H : Hilbert} {E : Spectrum H} {L : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) {χ : ℕ → ℝ → ℝ} {a : ℕ → ℝ}
    {A R : ℕ → Module.End ℂ (movingEnergyCore E)}
    (hA : BroadControlled E L A) (hR : BroadControlled E L R) (k : ℕ) (hk : 2 ≤ k)
    (hD : ∀ j ≤ k, subpower atTop L (fun n => iteratedDeriv j (χ n) (a n)) 0) :
    let K n := (L n:ℂ)⁻¹ • R n + ((L n:ℂ)⁻¹)^2 • A n
    BroadJet E L (fun n => newtonProfilePolynomial (χ n) (a n) k (K n))
      (fun n => newtonProfileConstantCoefficient E (χ n) (a n))
      (fun n => newtonProfileLinearCoefficient (χ n) (a n) (R n))
      (fun n => newtonProfileQuadraticCoefficient (χ n) (a n) (A n) (R n)) := by
  intro K
  let ε (n : ℕ) : ℂ := (L n:ℂ)⁻¹
  let c (n j : ℕ) : ℂ := (iteratedDeriv j (χ n) (a n) / j.factorial : ℝ)
  let d (n : ℕ) : ℂ := (deriv (χ n) (a n) : ℝ)
  let e (n : ℕ) : ℂ := (iteratedDeriv 2 (χ n) (a n) / 2 : ℝ)
  let V n := R n + ε n • A n
  let U n := A n * R n + R n * A n + ε n • (A n * A n)
  let tail n := ∑ j ∈ Finset.Ico 3 (k+1), c n j • ((ε n)^(j-3) • (V n)^j)
  have hc (j : ℕ) (hj : j ≤ k) : subpower atTop L (fun n => ‖c n j‖) 0 := by
    intro p hp
    filter_upwards [hD j hj p hp] with n hn
    dsimp only [c]
    rw [abs_of_nonneg (norm_nonneg _), Complex.norm_real, norm_div,
      Real.norm_of_nonneg (by positivity : 0 ≤ (j.factorial:ℝ))]
    exact (div_le_self (norm_nonneg _) (by exact_mod_cast Nat.factorial_pos j)).trans
      (by simpa only [Real.norm_eq_abs] using hn)
  have hc0 (n : ℕ) : c n 0 = (χ n (a n):ℂ) := by simp [c]
  have hc1 (n : ℕ) : c n 1 = d n := by simp [c, d, iteratedDeriv_one]
  have hc2 (n : ℕ) : c n 2 = e n := by norm_num [c, e, Nat.factorial]
  have hχ : subpower atTop L (fun n => ‖(χ n (a n):ℂ)‖) 0 := by
    simpa only [hc0] using hc 0 (Nat.zero_le k)
  have hd : subpower atTop L (fun n => ‖d n‖) 0 := by
    simpa only [hc1] using hc 1 (by omega)
  have he : subpower atTop L (fun n => ‖e n‖) 0 := by simpa only [hc2] using hc 2 hk
  have hV : BroadControlled E L V := by
    simpa only [V, ε, pow_one] using hR.add (hA.inv_scale hL 1)
  have hU : BroadControlled E L U := by
    simpa only [U, ε, pow_one] using
      ((hA.mul hR).add (hR.mul hA)).add ((hA.mul hA).inv_scale hL 1)
  have hTail : BroadControlled E L tail := by
    apply BroadControlled.sum (Finset.Ico 3 (k+1))
    intro j hj
    exact (((hV.pow j).inv_scale hL (j-3)).smul hL (hc j (by
      exact Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2)))
  refine ⟨?_, ?_, ?_, ⟨fun n => e n • U n + tail n, (hU.smul hL he).add hTail, ?_⟩⟩
  · exact (BroadControlled.one E L).smul hL hχ
  · exact hR.smul hL hd
  · exact (hA.smul hL hd).add ((hR.mul hR).smul hL he)
  refine Eventually.of_forall fun n => ?_
  let low := (χ n (a n):ℂ) • 1 + d n • K n + e n • (K n)^2
  have hSplit : newtonProfilePolynomial (χ n) (a n) k (K n) =
      low + ∑ j ∈ Finset.Ico 3 (k+1), c n j • (K n)^j := by
    change (∑ j ∈ Finset.range (k+1), c n j • (K n)^j) = _
    rw [← Finset.sum_range_add_sum_Ico (fun j => c n j • (K n)^j) (by omega : 3 ≤ k+1)]
    congr 1
    change (∑ j ∈ Finset.range 3, c n j • (K n)^j) = low
    rw [show (3:ℕ) = 2+1 by rfl, Finset.sum_range_succ,
      show (2:ℕ) = 1+1 by rfl, Finset.sum_range_succ,
      show (1:ℕ) = 0+1 by rfl, Finset.sum_range_succ]
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one, hc0, hc1, hc2, low]
  have hK : K n = ε n • V n := by
    change ε n • R n + (ε n)^2 • A n = ε n • (R n + ε n • A n)
    rw [smul_add, smul_smul, pow_two]
  have hHigh : (∑ j ∈ Finset.Ico 3 (k+1), c n j • (K n)^j) = (ε n)^3 • tail n := by
    dsimp only [tail]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hPow : (ε n)^3 * (ε n)^(j-3) = (ε n)^j := by
      rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Ico.mp hj).1]
    simp only [hK, smul_pow, smul_smul]
    rw [mul_left_comm ((ε n)^3), hPow]
  have hSquare : (K n)^2 = (ε n)^2 • (R n * R n) + (ε n)^3 • U n := by
    change (ε n • R n + (ε n)^2 • A n)^2 = _
    rw [pow_two]
    simp only [U, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
    module
  have hLow : low = newtonProfileConstantCoefficient E (χ n) (a n) +
      ε n • newtonProfileLinearCoefficient (χ n) (a n) (R n) +
      (ε n)^2 • newtonProfileQuadraticCoefficient (χ n) (a n) (A n) (R n) +
      (ε n)^3 • (e n • U n) := by
    dsimp only [low]
    rw [hSquare]
    change (χ n (a n):ℂ) • 1 + d n • (ε n • R n + (ε n)^2 • A n) +
      e n • ((ε n)^2 • (R n * R n) + (ε n)^3 • U n) =
      (χ n (a n):ℂ) • 1 + ε n • (d n • R n) +
      (ε n)^2 • (d n • A n + e n • (R n*R n)) + (ε n)^3 • (e n • U n)
    simp only [smul_add, smul_smul]
    module
  rw [hSplit, hLow, hHigh]
  simp only [ε, smul_add, ← add_assoc]

end QG.Scalar.Dynamics.Radiation
