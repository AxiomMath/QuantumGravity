import QG.Scalar.Fields.Newton.Readings.HighReadWord
import QG.Scalar.Fields.Newton.Readings.NewtonReadRemainder

/-! Taylor remainder controlled by pure reading words on a common ball. -/

noncomputable section

open Filter MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private read_power_sum from QG.Scalar.Fields.Newton.Readings.NewtonReadRemainder

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

/-- The Taylor remainder spends `N+1` orders of the testing spectrum on
the incident ball. The exact wave identities still act on the original
common core and use the measured endpoint. -/
theorem high_read_remainder {H : Hilbert} {J G : Spectrum H} {d : ℕ} [Nonempty (Fin d)]
    {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (N : ℕ) {r B : ℝ}
    (hr : 0 ≤ r) (hB : 0 ≤ B) :
    ∃ M ≥ (1 : ℝ), ∀ x, ‖x‖ ≤ r → (∀ i ≤ N, ‖iteratedFDeriv ℝ i g x‖ ≤ M) ∧
      ∀ (S : Sectors H) (U : Unitary H H) (Y : Op H) (p : ∀ n, Shell n → Fin d → ℝ)
        (T : Fin d → Module.End ℂ (movingEnergyCore J)) {R P : ℝ}, 1 ≤ R → 0 ≤ P →
      (∀ j m, m < N+1 → ∀ {D : ℝ} (v : movingEnergyCore J),
        HighBall G (m+1) R D v.val → HighBall G m R (P*D) (T j v).val) →
      (∀ j (v : movingEnergyCore J) n, ∀ᵐ k ∂volume,
        S.wave n (U (T j v).1) k = ((p n k j - x j : ℝ) : ℂ) • S.wave n (U v.1) k) →
      (∀ n k, |g (p n k)| ≤ B) →
      ∀ (v : movingEnergyCore J) {D : ℝ}, HighBall G (N+1) R D v.val →
      (∀ n, ∀ᵐ k ∂volume,
        S.wave n (Y (U v.1)) k = (g (p n k) : ℂ) • S.wave n (U v.1) k) →
      ‖Y (U v.1) - U (newtonReadPolynomial g x T N v).1‖ ≤ M * d * (P^(N+1) * D) := by
  obtain ⟨M,hM,hTaylor⟩ := newton_read_taylor hg N hr hB
  refine ⟨M,hM,?_⟩
  intro x hx
  obtain ⟨jet,rem⟩ := hTaylor x hx
  refine ⟨jet,?_⟩
  intro S U Y p T R P hR hP prices action bounded v D hv hY
  let a (j : Fin d) (_ : Fin (N+1)) := j
  let y (j : Fin d) := U (newtonReadWord T (a j) v).1
  have hy (j : Fin d) : ‖y j‖ ≤ P^(N+1)*D := by
    have h := high_read_word T hR hP prices (m := 0) (by simp) (a j) v
      (by simpa only [zero_add] using hv)
    exact (U.norm_map _).trans_le h.norm
  have hD : 0 ≤ D := (norm_nonneg _).trans hv.norm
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
  have hT (j : Fin d) (w' : movingEnergyCore J) :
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
