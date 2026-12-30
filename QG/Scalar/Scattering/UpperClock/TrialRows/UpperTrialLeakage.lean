import QG.Scalar.Scattering.UpperClock.Operators.UpperFitCompletion

/-! Transfer estimates for the high and low spectral tails in a bounded
coarse trial block. -/

noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel

variable {H : Hilbert}

/-- One upper-tail step. The inverse free energy cut is on the left, and
the transferred relative perturbation is tested on the enlarged free tail. -/
theorem upperTrialTail_step (E T P Q R D : Op H)
    (hP : Canonical.CellFrame.IsProjection P) (hTP : Commute T P)
    (hDE : D * E = Q) (hDQ : D * Q = D)
    (hmove : D * (T-E) = D * (T-E) * R)
    {a b ζ : ℝ} (ha : 0 ≤ a) (hab : a*b < 1)
    (hD : ‖D‖ ≤ a) (hT : ‖T*P‖ ≤ b) (hC : ‖D*(T-E)‖ ≤ ζ) :
    ‖Q*P‖ ≤ (ζ / (1-a*b)) * ‖R*P‖ := by
  have hTPP : P * (T*P) = T*P := by rw [← mul_assoc, ← hTP.eq, mul_assoc, hP.2]
  have hsplit : Q*P = D*(Q*P)*(T*P) - (D*(T-E))*(R*P) := by
    calc
      _ = D*E*P := by rw [hDE]
      _ = D*(T*P) - (D*(T-E))*P := by noncomm_ring
      _ = D*(Q*(P*(T*P))) - ((D*(T-E))*R)*P := by
        rw [← hmove, hTPP, ← mul_assoc D Q, hDQ]
      _ = _ := by noncomm_ring
  have hmain : ‖D*(Q*P)*(T*P)‖ ≤ (a*b)*‖Q*P‖ := by
    calc
      _ ≤ ‖D*(Q*P)‖ * ‖T*P‖ := norm_mul_le _ _
      _ ≤ (a*‖Q*P‖)*b := by
        exact mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right hD (norm_nonneg _))) hT (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have htail : ‖(D*(T-E))*(R*P)‖ ≤ ζ*‖R*P‖ := (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  have hnorm : ‖Q*P‖ ≤ (a*b)*‖Q*P‖ + ζ*‖R*P‖ := by
    calc
      _ = ‖D*(Q*P)*(T*P) - (D*(T-E))*(R*P)‖ := congrArg norm hsplit
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hmain htail)
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (sub_pos.mpr hab)).mpr (by nlinarith only [hnorm])

/-- One lower-tail step. The trial inverse is restricted to the complement
of its lower spectral cut, and the perturbation obeys the low-energy
transfer bound. -/
theorem lowerTrialTail_step (E T Q L R D : Op H)
    (hTD : T * D = Q) (hQD : Q * D = D)
    (hLE : L * E = L * E * L)
    (hmove : L * (T-E) = L * (T-E) * R)
    {a b ζ : ℝ} (hb : 0 ≤ b) (hab : a*b < 1)
    (hD : ‖D‖ ≤ a) (hE : ‖L*E‖ ≤ b) (hC : ‖L*(T-E)‖ ≤ ζ) :
    ‖L*Q‖ ≤ (ζ*a / (1-a*b)) * ‖R*Q‖ := by
  have hsplit : L*Q = (L*E)*(L*Q)*D + (L*(T-E))*(R*Q)*D := by
    calc
      _ = L*(T*D) := by rw [hTD]
      _ = (L*E)*D + (L*(T-E))*D := by noncomm_ring
      _ = (L*E)*(L*(Q*D)) + (L*(T-E))*(R*(Q*D)) := by
        rw [hQD, ← mul_assoc (L*E), ← hLE, ← mul_assoc (L*(T-E)), ← hmove]
      _ = _ := by noncomm_ring
  have hmain : ‖(L*E)*(L*Q)*D‖ ≤ (a*b)*‖L*Q‖ := by
    calc
      _ ≤ ‖(L*E)*(L*Q)‖ * ‖D‖ := norm_mul_le _ _
      _ ≤ (b*‖L*Q‖)*a := by
        exact mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right hE (norm_nonneg _))) hD (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hζ : 0 ≤ ζ := (norm_nonneg _).trans hC
  have htail : ‖(L*(T-E))*(R*Q)*D‖ ≤ (ζ*a)*‖R*Q‖ := by
    calc
      _ ≤ ‖(L*(T-E))*(R*Q)‖ * ‖D‖ := norm_mul_le _ _
      _ ≤ (ζ*‖R*Q‖)*a := by
        exact mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right hC (norm_nonneg _))) hD (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hnorm : ‖L*Q‖ ≤ (a*b)*‖L*Q‖ + (ζ*a)*‖R*Q‖ := by
    calc
      _ = ‖(L*E)*(L*Q)*D + (L*(T-E))*(R*Q)*D‖ := congrArg norm hsplit
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hmain htail)
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (sub_pos.mpr hab)).mpr (by nlinarith only [hnorm])

/-- Iterating the transfer estimates over the allowed free cuts gives
the geometric error on the last cut, with the incoming norm retained. -/
theorem trialTail_iterate (f : ℕ → ℝ) {q : ℝ} (hq : 0 ≤ q) (n : ℕ)
    (hstep : ∀ k < n, f (k+1) ≤ q * f k) :
    f n ≤ q^n * f 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    calc
      f (k+1) ≤ q * f k := hstep k (Nat.lt_succ_self k)
      _ ≤ q * (q^k * f 0) := mul_le_mul_of_nonneg_left
        (ih fun j hj => hstep j (Nat.lt_succ_of_lt hj)) hq
      _ = q^(k+1) * f 0 := by rw [pow_succ]; ring

end QG.Scalar.Scattering
