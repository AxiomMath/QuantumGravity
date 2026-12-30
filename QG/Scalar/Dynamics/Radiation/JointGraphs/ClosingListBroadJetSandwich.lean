import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadJetAlgebra
import QG.Scalar.Dynamics.Radiation.Profiles.BroadSandwich
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicNormal

/-! The remainder of the ordered sandwich after restoring the physical scale. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition Fields QG.Spectral

set_option autoImplicit false

variable {H : Hilbert} {E : Spectrum H} {L : ℕ → ℝ}

local notation "EndE" => Module.End ℂ (movingEnergyCore E)

/-- The physical sandwich minus its ordered Taylor terms has a controlled
coefficient at inverse-length order. -/
theorem BroadJet.sandwich {P B D W Q T : ℕ → EndE} {φ α : ℕ → ℝ}
    (h : BroadJet E L P (fun n => (φ n : ℂ) • 1) B D) (hL : Tendsto L atTop atTop)
    (ha : subpower atTop L α 0) (hw : BroadControlled E L W) (hq : BroadControlled E L Q)
    (ht : BroadControlled E L T) :
    BroadControlled E L (fun n => (L n : ℂ) •
      (P n * newtonCubicNormal (L n) (α n) (W n) (Q n) (T n) * P n -
        broadTaylor (L n) (φ n) (α n) (B n) (D n) (W n) (Q n))) := by
  let A (n : ℕ) : EndE := (φ n : ℂ) • 1
  let G (n : ℕ) : EndE := (α n : ℂ) • 1
  let M (n : ℕ) : EndE := G n + (L n : ℂ)⁻¹ • W n + ((L n : ℂ)⁻¹)^2 • Q n +
    ((L n : ℂ)⁻¹)^3 • T n
  have hG : BroadControlled E L G := by
    apply (BroadControlled.one E L).smul hL
    intro p hp
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_abs] using ha p hp
  have hM : BroadJet E L M G W Q :=
    ⟨hG, hw, hq, ⟨T, ht, Eventually.of_forall fun _ => rfl⟩⟩
  obtain ⟨R, hR, hEq⟩ := ((h.mul hM hL).mul h hL).remainder
  apply hR.congr
  filter_upwards [hEq, hL.eventually_gt_atTop 0] with n hn hPos
  let l : ℂ := L n
  let e : ℂ := l⁻¹
  have hInv : l * e = 1 := mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hPos.ne')
  have hScale₁ : l^2 * e = l := by rw [pow_two, mul_assoc, hInv, mul_one]
  have hScale₂ : l^2 * e^2 = 1 := by rw [← mul_pow, hInv, one_pow]
  have hScale₃ : l^2 * e^3 = e := by rw [pow_succ e 2, ← mul_assoc, hScale₂, one_mul]
  let c₀ : EndE := (A n * G n) * A n
  let c₁ : EndE := (A n * G n) * B n + (A n * W n + B n * G n) * A n
  let c₂ : EndE := (A n * G n) * D n + (A n * W n + B n * G n) * B n +
    (A n * Q n + B n * W n + D n * G n) * A n
  change P n * M n * P n = c₀ + e • c₁ + e^2 • c₂ + e^3 • R n at hn
  have h₀ : c₀ = ((φ n ^ 2 * α n : ℝ) : ℂ) • (1 : EndE) := by
    simp only [c₀, A, G, smul_mul_smul_comm, mul_one, Complex.ofReal_mul, Complex.ofReal_pow]
    module
  have h₁ : c₁ = newtonCubicFirst (φ n) (α n) (B n) (W n) := by
    simp only [c₁, A, G, newtonCubicFirst, smul_mul_assoc,
      mul_smul_comm, mul_one, one_mul, smul_smul, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    module
  have h₂ : c₂ = newtonCubicSecond (φ n) (α n) (B n) (D n) (W n) (Q n) := by
    simp only [c₂, A, G, newtonCubicSecond, add_mul, smul_mul_assoc,
      mul_smul_comm, mul_one, one_mul, smul_add, smul_smul, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    module
  have hMiddle : l^2 • M n = newtonCubicNormal (L n) (α n) (W n) (Q n) (T n) := by
    change l^2 • (G n + e • W n + e^2 • Q n + e^3 • T n) = _
    rw [smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      hScale₁, hScale₂, hScale₃, one_smul]
    simp only [newtonCubicNormal, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, l, e]
  have hTaylor : broadTaylor (L n) (φ n) (α n) (B n) (D n) (W n) (Q n) =
      l^2 • c₀ + l • c₁ + c₂ := by
    rw [h₀, h₁, h₂, broadTaylor, broadContracted, smul_smul]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, l]
  change R n = l • (P n * newtonCubicNormal (L n) (α n) (W n) (Q n) (T n) * P n -
    broadTaylor (L n) (φ n) (α n) (B n) (D n) (W n) (Q n))
  rw [← hMiddle, mul_smul_comm, smul_mul_assoc, hn, hTaylor,
    smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
    hScale₁, hScale₂, hScale₃, one_smul, add_sub_cancel_left, smul_smul, hInv, one_smul]

end QG.Scalar.Dynamics.Radiation
