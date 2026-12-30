import QG.Scalar.Fields.Newton.Spin.NewtonSpinPolar
import QG.Scalar.Fields.Newton.Spin.NewtonSpinBudget

/-! Graph bounds through a requested order for the two orientations of a Wick row. -/

noncomputable section

open Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Spectral
open private spin_polar_cap from QG.Scalar.Fields.Newton.Spin.NewtonSpinPolar
open private reached_wait_capped_power from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

variable {H : Hilbert} (S : Sectors H) (c : Constants) (j : ℕ)

local notation "J" => S.jointEnergy c.hbar 1
local notation "hV" => trialPhysicalAnnulus_measurable c j 1

/-- One constant bounds the coefficient at every graph order up to `N`.
The coherent entry includes the dilation factor for every leg, and the constant term is scalar. -/
theorem short_spin_coefficient (N l k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {u : ℝ} (hu : 0 < u), u ≤ (j:ℝ)+1 →
      ∀ B : NewtonSpin k →L[ℂ] NewtonSpin l,
      let X := fun (i : ℕ) {g : Amp} (hg : Amplitude g) =>
        newtonSpinProduct i (newton_indicator_amp hV (dilate_valid hu hg))
      let F := fun {g h : Amp} (hg : Amplitude g) (hh : Amplitude h) => ⟪X l hg,B (X k hh)⟫_ℂ
      ∃ T : Module.End ℂ (movingEnergyCore J),
        (∀ p : ℕ, p ≤ N → movingCoreBound T p (p+32*(l+k)) (C*‖B‖)) ∧
        (∀ {g h : Amp} (hg : Amplitude g) (hh : Amplitude h) (v : movingEnergyCore J),
          v.val = S.expVec h → ⟪S.expVec g,(T v).val⟫_ℂ =
            (u:ℂ)^(l+k) * (F hg hh + conj (F hh hg)) * Complex.exp (pairAmp g h)) ∧
        (l+k = 0 → ∀ {g : Amp} (hg : Amplitude g), T = ((2 * (F hg hg).re : ℝ) : ℂ) • 1) := by
  by_cases h : 0 < l+k
  · let n := (l+k+1)/2
    obtain ⟨d, hd, K, hK, cap⟩ := spin_polar_cap S c j l k n (by unfold n; omega)
    choose M hM price using fun p => newton_cubic_power_degree p n d hd
    let C := (∑ p ∈ Finset.range (N+1), M p) * K
    have hSum : 0 ≤ ∑ p ∈ Finset.range (N+1), M p := Finset.sum_nonneg fun p _ => hM p
    have hC : 0 ≤ C := mul_nonneg hSum hK
    refine ⟨C, hC, ?_⟩
    intro u hu hr B X F
    obtain ⟨_, _, get⟩ := newton_spin_polar S c j l k h
    obtain ⟨T, sym, _, _, hAct⟩ := get hu hr B
    let Z := (u:ℂ)^(l+k) • (newtonSpinScaled S hu c.quantum hV B +
      newtonSpinScaled S hu c.quantum hV B.adjoint)
    have hZ (v : movingEnergyCore J) : (T v).val = Z v := hAct v
    have hSym (v w : movingEnergyCore J) : ⟪Z v,w.val⟫_ℂ = ⟪v.val,Z w⟫_ℂ := by
      simpa only [hZ] using sym v w
    have hJ := S.joint_nonnegative c.quantum zero_le_one
    have hDomain (b : ℝ) (hb : 0 ≤ b) (x : H.E) (hx : (J).P (Iic b) x = x) :
        x ∈ movingEnergyCore J := by
      apply (Submodule.mem_iInf _).mpr
      intro p
      obtain ⟨y, hy, _⟩ := reached_wait_capped_power J hJ hb (Nat.cast_nonneg p) hx
      exact graphExists.mpr ⟨y, hy⟩
    have hCap := cap hu hr B
    refine ⟨T, ?_, ?_, fun he => (h.ne' he).elim⟩
    · intro p hp
      have hMP : M p ≤ ∑ i ∈ Finset.range (N+1), M i :=
        Finset.single_le_sum (fun i _ => hM i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hp))
      have hPrice : M p * (K * ‖B‖) ≤ C * ‖B‖ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMP hK) (norm_nonneg _)
      apply movingCoreBound_mono_input hJ (show p+n+2 ≤ p+32*(l+k) by unfold n; omega)
        (mul_nonneg hC (norm_nonneg B))
      intro v
      obtain ⟨y, hy, hyN⟩ := price p J hJ (movingEnergyCore J) hDomain Z hSym
        (mul_nonneg hK (norm_nonneg B))
        (fun b hb x hx => (hCap b hb x hx).1) (fun b hb x hx => (hCap b hb x hx).2)
        v (movingCorePower_graph J (p+n+2) v)
      rw [← hZ v] at hy
      rw [graphUnique (movingCorePower_graph J p (T v)) hy]
      exact hyN.trans (mul_le_mul_of_nonneg_right hPrice (norm_nonneg _))
    · intro g y hg hy v hv
      rw [hAct, inner_smul_right, inner_add_right,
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
  refine ⟨(b:ℂ) • 1, ?_,?_,?_⟩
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
