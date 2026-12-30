import QG.ScalarModel.BlackHoles.Combine
import QG.Canonical.BlackHoles.ReleasedColumn
import Mathlib.MeasureTheory.Integral.Prod

/-! Fubini identifies the two Fourier steps on the stopped line with the
canonical recoil kernel on the original product volume. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH.IdleLaw

set_option autoImplicit false

/-- The normalized age and spatial Fourier integrals agree with the full recoil
Fourier integral for each frequency pair of an integrable Hilbert-valued field. -/
theorem lineRecoil_eq {H : Hilbert} {f : Four → H.E} (hf : Integrable f)
    (η : ℝ) (p : Space3) :
    Canonical.ReleasedColumn.momentumFourier (H := H)
      (fun X => Canonical.ReleasedColumn.negativeFourier (H := H) (fun u => f (u, X)) η) p =
      ScalarModel.BH.IdleLaw.recoilFourier (H := H) f η p := by
  let phase (q : Four) : ℂ := cis (-⟪q.2,p⟫_ℝ) * cis (-η * q.1)
  have hphase : Continuous phase := by
    unfold phase cis
    fun_prop
  have hint : Integrable (fun q => phase q • f q) := by
    apply hf.bdd_smul 1 hphase.aestronglyMeasurable
    exact ae_of_all _ fun q => by
      simp only [phase, cis, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, le_refl]
  have hnorm : (2 * Real.pi) ^ (-3 / 2 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ =
      ((2 * Real.pi) ^ 2)⁻¹ := by
    have hπ : 0 < 2 * Real.pi := by positivity
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hπ.le, ← Real.rpow_add hπ,
      show (-3 / 2 + -(1 / 2) : ℝ) = -(2 : ℝ) by norm_num,
      Real.rpow_neg hπ.le, Real.rpow_two]
  have hsection (X : Space3) :
      cis (-⟪X,p⟫_ℝ) • ((Real.sqrt (2 * Real.pi))⁻¹ • ∫ u, cis (-η * u) • f (u, X)) =
      (Real.sqrt (2 * Real.pi))⁻¹ • ∫ u, phase (u, X) • f (u, X) := by
    rw [smul_comm (cis (-⟪X,p⟫_ℝ))]
    simp only [phase, mul_smul, integral_smul]
  unfold Canonical.ReleasedColumn.momentumFourier Canonical.ReleasedColumn.negativeFourier
    recoilFourier
  simp_rw [hsection]
  rw [integral_smul, smul_smul, hnorm, ← integral_prod_symm _ hint,
    RCLike.real_smul_eq_coe_smul (K := ℂ), ← integral_smul]
  apply integral_congr_ae
  refine ae_of_all _ fun q => ?_
  dsimp only
  rw [smul_smul]
  congr 1
  change (↑(((2 * Real.pi) ^ (2 : ℕ))⁻¹) : ℂ) * phase q = recoilPhase q.1 η q.2 p
  have harg : -(η * q.1 + ⟪p,q.2⟫_ℝ) = -⟪q.2,p⟫_ℝ + -η * q.1 := by
    rw [real_inner_comm p q.2]
    ring
  have hcis : cis (-(η * q.1 + ⟪p,q.2⟫_ℝ)) = phase q := by
    rw [harg]
    simp only [phase, cis, Complex.ofReal_add, mul_add, Complex.exp_add]
  rw [recoilPhase, hcis, div_eq_mul_inv, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_ofNat, mul_comm (phase q)]

end QG.Scalar.Integration.RegisteredClockBlocks
