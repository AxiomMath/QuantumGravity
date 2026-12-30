import QG.Scalar.Fields.Newton.Spin.NewtonSpinPolar
import QG.Scalar.Fields.Newton.Spin.NewtonSpinBudget

/-! Symmetric coefficient of the two orientations of one Wick row. -/

noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

variable {H : Hilbert} (S : Sectors H) (c : Constants) (j : ℕ)

local notation "J" => S.jointEnergy c.hbar 1
local notation "hV" => trialPhysicalAnnulus_measurable c j 1

/-- The coherent entry includes the dilation factor for every leg.
There is no graph loss for the constant term. -/
theorem newton_spin_coefficient (l k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {u : ℝ} (hu : 0 < u), u ≤ (j:ℝ)+1 →
      ∀ B : NewtonSpin k →L[ℂ] NewtonSpin l,
      let X := fun (i : ℕ) {g : Amp} (hg : Amplitude g) =>
        newtonSpinProduct i (newton_indicator_amp hV (dilate_valid hu hg))
      let F := fun {g h : Amp} (hg : Amplitude g) (hh : Amplitude h) => ⟪X l hg,B (X k hh)⟫_ℂ
      ∃ T : Module.End ℂ (movingEnergyCore J),
        (∀ v w, ⟪(T v).val,w.val⟫_ℂ = ⟪v.val,(T w).val⟫_ℂ) ∧
        (∀ p : ℕ, p ≤ 320 → movingCoreBound T p (p+32*(l+k)) (C*‖B‖)) ∧
        (l+k = 2 → ∀ v, |(⟪movingCorePower J 640 v,(T v).val⟫_ℂ).im| ≤
          C*‖B‖*‖movingCorePower J 320 v‖^2) ∧
        (∀ {g h : Amp} (hg : Amplitude g) (hh : Amplitude h) (v : movingEnergyCore J),
          v.val = S.expVec h → ⟪S.expVec g,(T v).val⟫_ℂ =
            (u:ℂ)^(l+k) * (F hg hh + conj (F hh hg)) * Complex.exp (pairAmp g h)) ∧
        (l+k = 0 → ∀ {g : Amp} (hg : Amplitude g), T = ((2 * (F hg hg).re : ℝ) : ℂ) • 1) := by
  by_cases h : 0 < l+k
  · obtain ⟨C,hC,get⟩ := newton_spin_polar S c j l k h
    refine ⟨C,hC,?_⟩
    intro u hu hr B X F
    obtain ⟨T,sym,graph,form,act⟩ := get hu hr B
    refine ⟨T,sym,graph,form,?_,fun he => (h.ne' he).elim⟩
    intro g y hg hy v hv
    rw [act, inner_smul_right, inner_add_right,
      newtonSpinScaled_coherent S hu c.quantum hV B hg hy v hv,
      newtonSpinScaled_coherent S hu c.quantum hV B.adjoint hg hy v hv,
      ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm (B (X k hg)) (X l hy)]
    dsimp only [F,X]
    ring
  have hl : l = 0 := by omega
  have hk : k = 0 := by omega
  subst l k
  refine ⟨2, by norm_num, ?_⟩
  intro u hu _ B X F
  let Y : NewtonSpin 0 := newtonSpinProduct 0 zero_amplitude
  have hY : ‖Y‖ = 1 := by simp only [Y, newtonSpinProduct_norm, pow_zero]
  have hX {g : Amp} (hg : Amplitude g) : X 0 hg = Y := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [norm_sub_sq (𝕜 := ℂ)]
    simp only [X,Y,newtonSpinProduct_norm,newtonSpinProduct_inner,pow_zero]
    norm_num
  let z := ⟪Y,B Y⟫_ℂ
  let b := 2*z.re
  have hF {g h : Amp} (hg : Amplitude g) (hh : Amplitude h) : F hg hh = z := by
    dsimp only [F]
    rw [hX hg,hX hh]
  have hb : |b| ≤ 2*‖B‖ := by
    have hNorm : ‖z‖ ≤ ‖B‖ := by
      simpa only [hY,one_mul,mul_one] using
        (norm_inner_le_norm Y (B Y)).trans (mul_le_mul_of_nonneg_left (B.le_opNorm Y) (norm_nonneg _))
    unfold b
    rw [abs_mul, abs_of_pos two_pos]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm z).trans hNorm) zero_le_two
  refine ⟨(b:ℂ) • 1, ?_,?_,by omega,?_,?_⟩
  · intro v w
    simp only [LinearMap.smul_apply, Module.End.one_apply, Submodule.coe_smul,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  · intro p _ v
    simp only [Nat.add_zero, Nat.mul_zero, LinearMap.smul_apply, Module.End.one_apply, map_smul,
      norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  · intro g y hg hy v hv
    simp only [LinearMap.smul_apply, Module.End.one_apply, Submodule.coe_smul, hv,
      inner_smul_right, S.coherent_pair hg hy, hF, Nat.add_zero, pow_zero, one_mul]
    congr 1
    apply Complex.ext <;> simp [b]
    ring
  · intro _ g hg
    rw [hF hg hg]

end QG.Scalar.Fields
