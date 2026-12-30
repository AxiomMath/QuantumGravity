import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadJet

/-! Joint column control and multiplication of second-order expansions. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition Fields QG.Spectral

set_option autoImplicit false

variable {H : Hilbert} {E : Spectrum H} {L : ℕ → ℝ}
    {P Q X Y B C D F : ℕ → Module.End ℂ (movingEnergyCore E)}

theorem BroadControlled.inv_scale (h : BroadControlled E L P)
    (hL : Tendsto L atTop atTop) (k : ℕ) :
    BroadControlled E L (fun n => ((L n : ℂ)⁻¹) ^ k • P n) := by
  apply h.smul hL
  intro p hp
  filter_upwards [hL.eventually_ge_atTop 1] with n hn
  rw [abs_of_nonneg (norm_nonneg _), norm_pow, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (zero_le_one.trans hn), zero_add]
  exact (pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hn))
    ((inv_le_one₀ (zero_lt_one.trans_le hn)).mpr hn)).trans
    (Real.one_le_rpow hn hp.le)

theorem BroadJet.controlled (h : BroadJet E L P X B D) (hL : Tendsto L atTop atTop) :
    BroadControlled E L P := by
  obtain ⟨R, hR, hEq⟩ := h.remainder
  apply (((h.constant.add (h.linear.inv_scale hL 1)).add
    (h.quadratic.inv_scale hL 2)).add (hR.inv_scale hL 3)).congr
  exact hEq.mono fun n hn => by simpa only [pow_one] using hn.symm

/-- The product keeps the order of the operators in each coefficient. -/
theorem BroadJet.mul (h : BroadJet E L P X B D) (g : BroadJet E L Q Y C F)
    (hL : Tendsto L atTop atTop) :
    BroadJet E L (fun n => P n * Q n) (fun n => X n * Y n)
      (fun n => X n * C n + B n * Y n) (fun n => X n * F n + B n * C n + D n * Y n) := by
  obtain ⟨R, hR, hP⟩ := h.remainder
  obtain ⟨S, hS, hQ⟩ := g.remainder
  let e (n : ℕ) : ℂ := (L n : ℂ)⁻¹
  let A (n : ℕ) := X n + e n • B n + e n ^ 2 • D n
  let W (n : ℕ) := R n * Q n + A n * S n + B n * F n + D n * C n + e n • (D n * F n)
  have hA : BroadControlled E L A := by
    simpa only [A, e, pow_one] using
      (h.constant.add (h.linear.inv_scale hL 1)).add (h.quadratic.inv_scale hL 2)
  refine ⟨h.constant.mul g.constant,
    (h.constant.mul g.linear).add (h.linear.mul g.constant),
    ((h.constant.mul g.quadratic).add (h.linear.mul g.linear)).add (h.quadratic.mul g.constant),
    ⟨W, ?_, ?_⟩⟩
  · simpa only [W, e, pow_one] using
      ((((hR.mul (g.controlled hL)).add (hA.mul hS)).add (h.linear.mul g.quadratic)).add
        (h.quadratic.mul g.linear)).add ((h.quadratic.mul g.quadratic).inv_scale hL 1)
  · filter_upwards [hP, hQ] with n hp hq
    change P n = A n + e n ^ 3 • R n at hp
    have hRight : A n * Q n =
        A n * (Y n + e n • C n + e n ^ 2 • F n) + e n ^ 3 • (A n * S n) := by
      change Q n = Y n + e n • C n + e n ^ 2 • F n + e n ^ 3 • S n at hq
      rw [hq, mul_add, mul_smul_comm]
    calc
      P n * Q n = A n * Q n + e n ^ 3 • (R n * Q n) := by
        rw [hp, add_mul, smul_mul_assoc]
      _ = A n * (Y n + e n • C n + e n ^ 2 • F n) + e n ^ 3 • (R n * Q n + A n * S n) := by
        rw [hRight, smul_add]
        abel
      _ = X n * Y n + e n • (X n * C n + B n * Y n) +
          e n ^ 2 • (X n * F n + B n * C n + D n * Y n) + e n ^ 3 • W n := by
        simp only [A, W, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul]
        module

end QG.Scalar.Dynamics.Radiation
