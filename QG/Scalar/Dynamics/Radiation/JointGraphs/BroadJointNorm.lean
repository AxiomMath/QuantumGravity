import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadNorm

/-! Restore both physical cutoffs after translation at a prescribed inverse power. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel

set_option autoImplicit false

variable {H : Hilbert}

/-- The two errors of the ordered multipliers are measured on either
side of the normalized cubic. All four cutoff errors cost the same precision. -/
theorem broad_joint_norm (X P M T : Op H) (hX : ∀ v, ‖X v‖ ≤ ‖v‖)
    (hP : ∀ v, ‖P v‖ ≤ ‖v‖) (hM : ∀ v, ‖M v‖ ≤ ‖v‖) (hXM : Commute X M)
    {K e : ℝ} (hK : 1 ≤ K) (hT : ‖T‖ ≤ K)
    {v y b z p q : H.E} (hb : X ((M*T*M) b) = (M*T*M) b) (hz : X z = z)
    (h : X (T p) = X q) (h₁ : ‖M v-p‖ ≤ e) (h₂ : ‖M q-y‖ ≤ e)
    (h₃ : ‖P v-v‖ ≤ e) (h₄ : ‖v-b‖ ≤ e) (h₅ : ‖y-z‖ ≤ e) (h₆ : ‖P y-y‖ ≤ e) :
    ‖(P*(M*T*M)*P) v - y‖ ≤ 8*K*e := by
  have hK₀ := zero_le_one.trans hK
  have hA (x : H.E) : ‖(M*T*M) x‖ ≤ K*‖x‖ :=
    (hM _).trans ((T.le_of_opNorm_le hT _).trans
      (mul_le_mul_of_nonneg_left (hM x) hK₀))
  have hErr := broad_projected_norm X M T hX hM hXM hT v p q 0 y (by rwa [zero_add])
  rw [norm_zero,add_zero] at hErr
  refine (broad_restore_norm X P (M*T*M) hX hP hA v y b z hb hz).trans ?_
  have he := le_mul_of_one_le_left ((norm_nonneg _).trans h₁) hK
  have a := mul_le_mul_of_nonneg_left h₁ hK₀
  have b₁ := mul_le_mul_of_nonneg_left h₃ hK₀
  have b₂ := mul_le_mul_of_nonneg_left h₄ hK₀
  linarith only [hErr,he,a,b₁,b₂,h₂,h₅,h₆]

theorem broad_joint_norm_rate {l p : ℝ} {k d : ℕ} (hl : 8 ≤ l)
    (hd : p + (k:ℝ) + 4 ≤ d) :
    l^3 * (8*l^k*l^(-(d:ℝ))) ≤ l^(-p) := by
  have hl₁ : 1 ≤ l := by linarith
  have hl₀ := zero_lt_one.trans_le hl₁
  calc
    _ ≤ l^3 * (l*l^k*l^(-(d:ℝ))) := by gcongr
    _ = l^((k:ℝ)+4-(d:ℝ)) := by
      rw [← mul_assoc,← mul_assoc,← pow_succ,← pow_add,← Real.rpow_natCast,
        ← Real.rpow_add hl₀]
      congr 1
      push_cast
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl₁ (by linarith)

/-- Apply the contraction argument after normalizing the physical cubic by
the inverse squared scale. Only the normalized output needs a cutoff estimate. -/
theorem broad_joint_norm_scaled (X P M T : Op H) (hX : ∀ v, ‖X v‖ ≤ ‖v‖)
    (hP : ∀ v, ‖P v‖ ≤ ‖v‖) (hM : ∀ v, ‖M v‖ ≤ ‖v‖) (hXM : Commute X M)
    {l e : ℝ} (hl : 1 ≤ l) {k : ℕ} (hT : ‖T‖ ≤ l^k)
    {v y b z p q : H.E} (hb : X ((M*T*M) b) = (M*T*M) b) (hz : X z = z)
    (h : X (T p) = X q) (h₁ : ‖M v-p‖ ≤ e) :
    let s := (l:ℂ)⁻¹^2
    ‖M (s • q) - s • y‖ ≤ e → ‖P v-v‖ ≤ e → ‖v-b‖ ≤ e →
    ‖s • y-z‖ ≤ e → ‖P (s • y) - s • y‖ ≤ e →
    ‖(l:ℂ) • ((P*(M*T*M)*P) v - y)‖ ≤ l^3 * (8*l^k*e) := by
  intro s h₂ h₃ h₄ h₅ h₆
  have hl₀ := zero_lt_one.trans_le hl
  have hs : ‖s‖ = (l^2)⁻¹ := by
    rw [show s = (l:ℂ)⁻¹^2 from rfl, norm_pow, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hl₀.le, inv_pow]
  have hT' : ‖s • T‖ ≤ l^k := by
    rw [norm_smul,hs]
    exact (mul_le_of_le_one_left (norm_nonneg T) (inv_le_one_of_one_le₀
      (one_le_pow₀ hl))).trans hT
  have h₀ := broad_joint_norm X P M (s • T) hX hP hM hXM (one_le_pow₀ hl) hT'
    (b := b) (by rw [mul_smul_comm,smul_mul_assoc,smul_apply,
      map_smul,hb]) hz (p := p) (q := s • q)
    (by rw [smul_apply,map_smul,map_smul,h]) h₁ h₂ h₃ h₄ h₅ h₆
  rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    smul_apply, ← smul_sub, norm_smul, hs] at h₀
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₀ (pow_nonneg hl₀.le 3))
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hl₀.le,
    pow_succ l 2,mul_comm (l^2),mul_assoc l (l^2),← mul_assoc (l^2),
    mul_inv_cancel₀ (by positivity),one_mul]

end QG.Scalar.Dynamics.Radiation
