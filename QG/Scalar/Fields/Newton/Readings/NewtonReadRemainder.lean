import QG.Scalar.Fields.Newton.Readings.NewtonReadTaylor
import QG.Scalar.Fields.Newton.Readings.NewtonReadWave
import QG.Scalar.Fields.Newton.Readings.NewtonWaveSum
import QG.Scalar.Integration.Calibration.SelectedReceiverOffScale

/-! The joint Taylor remainder is paid by pure powers of the
centred measurements on the same incoming column. -/

noncomputable section

open Filter MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private movingCorePower_zero from QG.Scalar.Integration.Calibration.SelectedReceiverOffScale

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

variable {H : Hilbert} {E : Spectrum H} {d : ℕ}

private theorem read_power_sum [Nonempty (Fin d)] (z : Fin d → ℝ) (m : ℕ) :
    ‖z‖^m ≤ ∑ j, |z j|^m := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => |z j|)
    Finset.univ_nonempty
  have hNorm : ‖z‖ ≤ |z j| := by
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    exact hmax i (Finset.mem_univ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) hNorm m).trans
    (Finset.single_le_sum (f := fun i => |z i|^m) (fun _ _ => by positivity) hj)

/-- One price for all jets and the norm remainder, with no derivative
or localization assumption at the endpoint of the reading. -/
theorem newton_read_remainder [Nonempty (Fin d)] {g : (Fin d → ℝ) → ℝ}
    (hg : ContDiff ℝ ∞ g) (N : ℕ) {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) :
    ∃ M ≥ (1 : ℝ), ∀ x, ‖x‖ ≤ R → (∀ i ≤ N, ‖iteratedFDeriv ℝ i g x‖ ≤ M) ∧
      ∀ (S : Sectors H) (U : Unitary H H) (Y : Op H) (p : ∀ n, Shell n → Fin d → ℝ)
        (T : Fin d → Module.End ℂ (movingEnergyCore E)) {P : ℝ}, 0 ≤ P →
      ∀ {s : ℕ}, 0 < s →
      (∀ j m, m < (N+1)*s → movingCoreBound (T j) m (m+s) P) →
      (∀ j (v : movingEnergyCore E) n, ∀ᵐ k ∂volume,
        S.wave n (U (T j v).1) k = ((p n k j - x j : ℝ) : ℂ) • S.wave n (U v.1) k) →
      (∀ n k, |g (p n k)| ≤ B) →
      ∀ v : movingEnergyCore E,
      (∀ n, ∀ᵐ k ∂volume,
        S.wave n (Y (U v.1)) k = (g (p n k) : ℂ) • S.wave n (U v.1) k) →
      ‖Y (U v.1) - U (newtonReadPolynomial g x T N v).1‖ ≤
        M * d * (P^(N+1) * ‖movingCorePower E ((N+1)*s) v‖) := by
  obtain ⟨M, hM, hTaylor⟩ := newton_read_taylor hg N hR hB
  refine ⟨M, hM, ?_⟩
  intro x hx
  obtain ⟨jet, rem⟩ := hTaylor x hx
  refine ⟨jet, ?_⟩
  intro S U Y p T P hP s hs prices action bounded v hY
  let a (j : Fin d) (_ : Fin (N+1)) := j
  let y (j : Fin d) := U (newtonReadWord T (a j) v).1
  have hy (j : Fin d) : ‖y j‖ ≤ P^(N+1) * ‖movingCorePower E ((N+1)*s) v‖ := by
    have h := newton_read_word_bound_step (m := 0) (T := T) hP hs
      (fun i k _ hk => prices i k (by simpa using hk)) (a j) v
    rw [movingCorePower_zero, zero_add] at h
    exact (U.norm_map _).trans_le h
  conv_rhs => rw [← Fintype.card_fin d]
  refine newton_wave_sum S (zero_le_one.trans hM) (by positivity) hy ?_
  intro n
  let u := U v.1
  let w := U (newtonReadPolynomial g x T N v).1
  have hSub : S.wave n (Y u - w) =ᵐ[volume] S.wave n (Y u) - S.wave n w := by
    have hNeg : S.wave n (-w) =ᵐ[volume] -S.wave n w := by
      simpa only [neg_one_smul] using S.wave_smul n (-1 : ℂ) w
    simpa only [sub_eq_add_neg] using (S.wave_add n (Y u) (-w)).trans (EventuallyEq.rfl.add hNeg)
  let z (k : Shell n) := p n k - x
  have hT (j : Fin d) (w' : movingEnergyCore E) :
      ∀ᵐ k ∂volume, S.wave n (U (T j w').1) k = (z k j : ℂ) • S.wave n (U w'.1) k :=
    action j w' n
  filter_upwards [hSub, hY n, newton_read_polynomial_wave S U hT g x N v,
    ae_all_iff.mpr fun j => newton_read_word_wave S U hT (a j) v] with k hsub hgate hpoly hword
  intro σ
  change ‖S.wave n (Y u - w) k σ‖ ≤ _
  change S.wave n (Y u) k = _ at hgate
  change S.wave n w k = _ at hpoly
  rw [hsub, Pi.sub_apply, hgate, hpoly, ← sub_smul, ← Complex.ofReal_sub,
    Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hPoint := (rem _ (bounded n k)).trans
    (mul_le_mul_of_nonneg_left (read_power_sum (z k) (N+1)) (zero_le_one.trans hM))
  refine (mul_le_mul_of_nonneg_right hPoint (norm_nonneg _)).trans_eq ?_
  rw [mul_assoc, Finset.sum_mul]
  refine congrArg (M * ·) (Finset.sum_congr rfl fun j _ => ?_)
  simp only [y, hword j, a, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_pow]

end QG.Scalar.Fields
