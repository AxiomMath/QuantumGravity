import QG.Scalar.Fields.Newton.Cubic.NewtonCubicPairForm
import QG.Scalar.Fields.Newton.Readings.NewtonReadLow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The doubled-energy pairing of the Hessian of a Newton reading. -/

noncomputable section

open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The imaginary Hessian pairing costs one weighted label on each leg
and only half the order of the energy power in the pairing. -/
theorem newton_read_hessian_form {H : Hilbert} (S : Sectors H) (c : Constants) (p : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {d : ℕ} (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ),
      ContDiff ℝ ∞ g → ∀ {D M : ℝ}, 0 ≤ D → 0 ≤ M → ‖iteratedFDeriv ℝ 2 g x‖ ≤ M →
      ∀ (u : Fin d → Amp), (∀ j, Amplitude (u j)) →
        (∀ j k, Amplitude (weightAmp (labelWeight k) (u j))) →
        (∀ j, normAmp (weightAmp (labelWeight (p+1)) (u j)) ≤ D) →
        ∀ (X : Fin d → Spectrum H), (∀ j, Stone (X j) (fun t => S.displacement (t • u j))) →
        let J := S.jointEnergy c.hbar 1
        ∀ (B : Fin d → Module.End ℂ (movingEnergyCore J)),
          (∀ j v, Graph (X j).operator v.val (B j v).val) →
          ∀ (v : movingEnergyCore J) {y w : H.E},
            Graph (J.power p) v.val y → Graph (J.power ((p : ℝ)+p)) v.val w →
            |(⟪w, (newtonReadLayer g x B 2 v).val⟫_ℂ).im| ≤
              (d : ℝ)^2 * M * C * D^2 * ‖y‖^2 := by
  obtain ⟨C, hC, hPair⟩ := newton_cubic_pair_form S c p
  refine ⟨C / 2, by positivity, ?_⟩
  intro d g x hg D M hD hM hJet u hu huW huD X hX J B hB v y w hy hw
  let coeff := newtonReadCoefficient g x 2
  have hSym : (iteratedFDeriv ℝ 2 g x).domDomCongr Fin.revPerm = iteratedFDeriv ℝ 2 g x :=
    isSymmSndFDerivAt_iff_iteratedFDeriv.mp (hg.contDiffAt.isSymmSndFDerivAt (by simp))
  have hCoeff (a : Fin 2 → Fin d) : coeff (a ∘ Fin.revPerm) = coeff a := by
    have h := DFunLike.congr_fun hSym (fun j => Pi.single (a j) 1)
    exact congrArg (fun z : ℝ => z / ((2 : ℕ).factorial : ℝ)) h
  have hSwap : (∑ a : Fin 2 → Fin d, (coeff a : ℂ) • (B (a 0) * B (a 1))) =
      ∑ a : Fin 2 → Fin d, (coeff a : ℂ) • (B (a 1) * B (a 0)) := by
    refine Fintype.sum_equiv (Fin.revPerm.arrowCongr (Equiv.refl (Fin d))) _ _ (fun a => ?_)
    change (coeff a : ℂ) • (B (a 0) * B (a 1)) =
      (coeff (a ∘ Fin.revPerm.symm) : ℂ) •
        (B (a (Fin.revPerm.symm 1)) * B (a (Fin.revPerm.symm 0)))
    rw [Fin.revPerm_symm, hCoeff a,
      show Fin.revPerm (1 : Fin 2) = 0 by decide, show Fin.revPerm (0 : Fin 2) = 1 by decide]
  let Q (a : Fin 2 → Fin d) := B (a 0) * B (a 1) + B (a 1) * B (a 0)
  have hLayer : newtonReadLayer g x B 2 =
      ((1 / 2 : ℝ) : ℂ) • ∑ a, (coeff a : ℂ) • Q a := by
    rw [newton_read_layer_two]
    change (∑ a : Fin 2 → Fin d, (coeff a : ℂ) • (B (a 0) * B (a 1))) = _
    simp only [Q, smul_add, Finset.sum_add_distrib, ← hSwap, ← add_smul]
    rw [show ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) = 1 by norm_num, one_smul]
  let f (a : Fin 2 → Fin d) := (⟪w, (Q a v).val⟫_ℂ).im
  have hSumForm : (⟪w, ((∑ a, (coeff a : ℂ) • Q a) v).val⟫_ℂ).im =
      ∑ a, coeff a * f a := by
    simp only [LinearMap.sum_apply, Submodule.coe_sum, inner_sum, Complex.im_sum,
      LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, f]
  have hBound (a : Fin 2 → Fin d) : |f a| ≤ C * D^2 * ‖y‖^2 := by
    have h := (hPair (hu (a 0)) (hu (a 1)) (huW (a 0)) (huW (a 1))
      (hX (a 0)) (hX (a 1)) (B (a 0)) (B (a 1)) (hB (a 0)) (hB (a 1)) v hy hw).1
    have hProduct :
        normAmp (weightAmp (labelWeight (p+1)) (u (a 0))) *
          normAmp (weightAmp (labelWeight (p+1)) (u (a 1))) ≤ D^2 := by
      rw [pow_two]
      exact mul_le_mul (huD (a 0)) (huD (a 1)) (Real.sqrt_nonneg _) hD
    refine h.trans ?_
    rw [mul_assoc C]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hProduct hC) (sq_nonneg ‖y‖)
  have hSumBound : |∑ a, coeff a * f a| ≤ (d : ℝ)^2 * (M * (C * D^2 * ‖y‖^2)) := by
    calc
      _ ≤ ∑ a, |coeff a * f a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin 2 → Fin d, M * (C * D^2 * ‖y‖^2) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [abs_mul]
        exact mul_le_mul ((abs_newtonReadCoefficient_le g x 2 a).trans hJet)
          (hBound a) (abs_nonneg _) hM
      _ = _ := by simp
  rw [hLayer]
  simp only [LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [hSumForm]
  calc
    _ ≤ (1 / 2 : ℝ) * ((d : ℝ)^2 * (M * (C * D^2 * ‖y‖^2))) :=
      mul_le_mul_of_nonneg_left hSumBound (by norm_num)
    _ = _ := by ring

end QG.Scalar.Fields
