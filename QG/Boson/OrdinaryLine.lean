import QG.Boson.Ordinary
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Ordinary displacement along a real amplitude line. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Boson
open ScalarModel

namespace Sectors

variable {H : Hilbert} (S : Sectors H) {a f g : Amp}

private theorem displacement_pair_line (ha : Amplitude a) (hf : Amplitude f)
    (hg : Amplitude g) (t : ℝ) :
    ⟪S.expVec g, S.displacement (t • a) (S.expVec f)⟫_ℂ =
      Complex.exp ((t : ℂ) * (pairAmp g a - pairAmp a f) -
        (t : ℂ) ^ 2 * pairAmp a a / 2 + pairAmp g f) := by
  change ⟪S.expVec g, S.displacement ((t : ℂ) • a) (S.expVec f)⟫_ℂ = _
  have ht := amplitude_smul (t : ℂ) ha
  rw [S.ordinary ht hf, inner_smul_right, S.coherent_pair hg (amplitude_add ht hf),
    shiftCoeff, ← Complex.exp_add, pair_add_right ht hf hg, pair_smul_left, pair_smul_right,
    pair_smul_left, pair_smul_right, Complex.conj_ofReal]
  congr 1
  ring

theorem displacement_derivative (ha : Amplitude a) (hf : Amplitude f) (hg : Amplitude g) :
    HasDerivAt (fun t : ℝ => ⟪S.expVec g, S.displacement (t • a) (S.expVec f)⟫_ℂ)
      ((pairAmp g a - pairAmp a f) * Complex.exp (pairAmp g f)) 0 := by
  simp_rw [S.displacement_pair_line ha hf hg]
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).ofReal_comp
  have hd := (((ht.mul_const (pairAmp g a - pairAmp a f)).sub
    (((ht.pow 2).mul_const (pairAmp a a)).div_const 2)).add_const (pairAmp g f)).cexp
  simpa [mul_comm] using hd

private theorem one_sub_exp_mul_cos {q : ℝ} (hq : 0 ≤ q) (y : ℝ) :
    1 - Real.exp (-q) * Real.cos y ≤ q + y ^ 2 / 2 := by
  have he : Real.exp (-q) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq)
  have hcos := mul_le_of_le_one_left (sub_nonneg.2 (Real.cos_le_one y)) he
  calc
    _ = (1 - Real.exp (-q)) + Real.exp (-q) * (1 - Real.cos y) := by ring
    _ ≤ q + (1 - Real.cos y) := add_le_add (by linarith [Real.add_one_le_exp (-q)]) hcos
    _ ≤ _ := by linarith [Real.one_sub_sq_div_two_le_cos (x := y)]

theorem displacement_local (ha : Amplitude a) (hf : Amplitude f) :
    ∃ C : ℝ, ∀ᶠ t : ℝ in 𝓝 0, ‖S.displacement (t • a) (S.expVec f) - S.expVec f‖ ≤ C * |t| := by
  let P := normAmp f ^ 2
  let Q := normAmp a ^ 2
  let θ := 2 * (pairAmp a f).im
  let E := Real.exp P
  have hE : ‖S.expVec f‖ ^ 2 = E := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), S.coherent_pair hf hf, pair_norm_sq hf,
      ← Complex.ofReal_pow, ← Complex.ofReal_exp]
    rfl
  refine ⟨Real.sqrt (E * (Q + θ ^ 2)), Eventually.of_forall fun t => ?_⟩
  have hdiag :
      (⟪S.expVec f, S.displacement (t • a) (S.expVec f)⟫_ℂ).re =
        E * (Real.exp (-(t ^ 2 * Q / 2)) * Real.cos (t * θ)) := by
    rw [S.displacement_pair_line ha hf hf, pair_skew, pair_norm_sq hf, pair_norm_sq ha]
    have hexp : (t : ℂ) * (-2 * Complex.I * ((pairAmp a f).im : ℂ)) -
        (t : ℂ) ^ 2 * (normAmp a : ℂ) ^ 2 / 2 + (normAmp f : ℂ) ^ 2 =
        ((P - t ^ 2 * Q / 2 : ℝ) : ℂ) + ((-(t * θ) : ℝ) : ℂ) * Complex.I := by
      dsimp only [P, Q, θ]
      push_cast
      ring
    rw [hexp, Complex.exp_re]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
      sub_zero, add_zero, zero_add, mul_one, Real.cos_neg]
    rw [sub_eq_add_neg, Real.exp_add]
    simp only [E, mul_assoc]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg t))).mp
  rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), (S.displacement (t • a)).norm_map,
    hE, RCLike.re_to_complex, hdiag, mul_pow, Real.sq_sqrt (by positivity), sq_abs]
  calc
    _ = 2 * E * (1 - Real.exp (-(t ^ 2 * Q / 2)) * Real.cos (t * θ)) := by ring
    _ ≤ 2 * E * (t ^ 2 * Q / 2 + (t * θ) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (one_sub_exp_mul_cos (by positivity) _) (by positivity)
    _ = _ := by ring

end Sectors
end QG.Boson
