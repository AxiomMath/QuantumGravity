import QG.Scalar.Integration.Calibration.GaussianStoneOccupation
import QG.Scalar.Fields.Operators.Translate
import QG.Spectral.Compact
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Vacuum subtraction from the exact Weyl translation of the ordinary
Stone graph. Only first graph domains are needed. -/

noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Integration

open ScalarModel Boson
open ScalarModel.BH ScalarModel.BH.Composite Canonical.BH.Calibration
open QG.Scalar.Geometry.PriorGaussian
open QG.Scalar.Fields QG.Spectral

set_option autoImplicit false

private theorem ordinary_quadrature_cross {H : Hilbert} (S : Sectors H) {f : Amp} (hf : Amplitude f)
    {X Y : Spectrum H} (hX : Stone X (fun t => S.displacement (t • f)))
    (hY : Stone Y (fun t => S.displacement (t • (Complex.I • f))))
    {v a b : H.E} (ha : Graph X.operator v a) (hb : Graph Y.operator v b) :
    (⟪a,b⟫_ℂ).im = normAmp f ^ 2 * ‖v‖ ^ 2 := by
  let U (t : ℝ) := S.displacement (t • f)
  let d := 2 * normAmp f ^ 2
  have h0 (x : H.E) : U 0 x = x := by simp [U, S.displacement_zero]
  have hEq (t : ℝ) : ⟪b,U t v⟫_ℂ =
      ⟪U (-t) v,b⟫_ℂ + (t * d : ℝ) * ⟪v,U t v⟫_ℂ := by
    have hGraph := weyl_graph (fun hx hy x => S.displacement_mul hx hy x) S.displacement_zero hY
      (amplitude_smul Complex.I hf) (amplitude_smul (t : ℂ) hf) hb
    have hc : 2 * (pairAmp ((t : ℂ) • f) (Complex.I • f)).im = t * d := by
      rw [pair_smul_left, pair_smul_right, Complex.conj_ofReal, pair_norm_sq hf, ← Complex.ofReal_pow]
      simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, one_mul, add_zero, zero_add, d]
      ring
    rw [hc] at hGraph
    have he := symmetricPair (symmetricOfSelfAdjoint (Y.real id measurable_id)) hb hGraph
    change ⟪b,U t v⟫_ℂ = ⟪v,U t (b + (t * d) • v)⟫_ℂ at he
    rw [he, map_add, ← Complex.coe_smul, map_smul, inner_add_right, inner_smul_right]
    congr 1
    rw [← (U t).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply,
      show (U t).symm = U (-t) by
        change (S.displacement ((t : ℂ) • f)).symm = S.displacement (((-t : ℝ) : ℂ) • f)
        rw [S.displacement_symm (amplitude_smul (t : ℂ) hf), Complex.ofReal_neg, neg_smul]]
  have hx : HasDerivAt (fun t => U t v) (Complex.I • a) 0 := (hX.2 v a).mpr ha
  have hx' : HasDerivAt (fun t => U (-t) v) (-(Complex.I • a)) 0 := by
    simpa only [Function.comp_def, neg_one_smul] using
      hx.scomp_of_eq 0 (hasDerivAt_neg (0 : ℝ)) (neg_zero.symm)
  have hL : HasDerivAt (fun t => ⟪b,U t v⟫_ℂ) ⟪b,Complex.I • a⟫_ℂ 0 := by
    simpa only [inner_zero_left, add_zero] using (hasDerivAt_const 0 b).inner ℂ hx
  have hR₁ : HasDerivAt (fun t => ⟪U (-t) v,b⟫_ℂ) ⟪-(Complex.I • a),b⟫_ℂ 0 := by
    simpa only [inner_zero_right, zero_add] using hx'.inner ℂ (hasDerivAt_const 0 b)
  have hR₀ : HasDerivAt (fun t => ⟪v,U t v⟫_ℂ) ⟪v,Complex.I • a⟫_ℂ 0 := by
    simpa only [inner_zero_left, add_zero] using (hasDerivAt_const 0 v).inner ℂ hx
  have hC : HasDerivAt (fun t : ℝ => (t * d : ℝ) : ℝ → ℂ) (d : ℂ) 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const d).ofReal_comp
  have hR₂ : HasDerivAt (fun t => (t * d : ℝ) * ⟪v,U t v⟫_ℂ) ((d : ℂ) * ⟪v,v⟫_ℂ) 0 := by
    have h := hC.mul hR₀
    change HasDerivAt (fun t => (t * d : ℝ) * ⟪v,U t v⟫_ℂ)
      ((d : ℂ) * ⟪v,U 0 v⟫_ℂ + (0 * d : ℝ) * ⟪v,Complex.I • a⟫_ℂ) 0 at h
    simpa only [h0, zero_mul, Complex.ofReal_zero, add_zero] using h
  have hR := hR₁.add hR₂
  change HasDerivAt (fun t => ⟪U (-t) v,b⟫_ℂ + (t * d : ℝ) * ⟪v,U t v⟫_ℂ) _ _ at hR
  rw [← funext hEq] at hR
  have h := congrArg Complex.re (hL.unique hR)
  rw [inner_smul_right, inner_neg_left, inner_smul_left, Complex.conj_I, ← inner_conj_symm b a,
    inner_self_eq_norm_sq_to_K] at h
  simp only [RCLike.ofReal_eq_complex_ofReal, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.conj_im, Complex.conj_re, Complex.add_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, one_mul, neg_zero, sub_zero, d] at h
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at h
  linarith

/-- One annihilation row has the two quadrature norms minus the exact
vacuum contribution on the same column. -/
theorem ordinary_annihilation_norm_sq {H : Hilbert} (S : Sectors H) {f : Amp} (hf : Amplitude f)
    {X Y : Spectrum H} (hX : Stone X (fun t => S.displacement (t • f)))
    (hY : Stone Y (fun t => S.displacement (t • (Complex.I • f))))
    {v a b : H.E} (ha : Graph X.operator v a) (hb : Graph Y.operator v b) :
    ‖(1/2 : ℂ) • (b - Complex.I • a)‖ ^ 2 =
      (‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * normAmp f ^ 2 * ‖v‖ ^ 2) / 4 := by
  rw [norm_smul, mul_pow, norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_I, one_mul,
    inner_smul_right, ← inner_conj_symm b a]
  simp only [RCLike.re_eq_complex_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.conj_im, zero_mul, one_mul, zero_sub, neg_neg,
    ordinary_quadrature_cross S hf hX hY ha hb]
  norm_num [norm_div]
  ring

/-- The annihilation row on the normalized density columns is exactly the
vacuum-subtracted Gaussian quadrature variance. -/
theorem carrierGaussian_annihilationGraphMoment {H : Hilbert} (S : Sectors H) (ħ : ℝ)
    {p : Prior} {n : ℕ} {T : Tangent} (D : Difference p n T)
    (κ : Density (fockCarrier (S.fock ħ) (carrier D)))
    (hκ : ∀ f, Amplitude f → ampLp f ∈ carrier D →
      κ.read (carrierWeyl (S.fock ħ) (carrier D) f) = Complex.exp (-(gaussian p n T f / 2 : ℝ) : ℂ))
    {f : Amp} (hf : Amplitude f) {X Y : Spectrum H}
    (hX : Stone X (fun t => S.displacement (t • f)))
    (hY : Stone Y (fun t => S.displacement (t • (Complex.I • f))))
    (a b : ℕ → H.E)
    (ha : ∀ j, Graph X.operator (κ.vec j : H.E) (a j))
    (hb : ∀ j, Graph Y.operator (κ.vec j : H.E) (b j)) :
    HasSum (fun j => ‖(1/2 : ℂ) • (b j - Complex.I • a j)‖ ^ 2)
      ((gaussian p n T f + gaussian p n T (Complex.I • f) - 2 * normAmp f ^ 2) / 4) := by
  obtain ⟨a', ha', hAn⟩ := carrierGaussian_ordinaryGraphMoment (S.fock ħ) D κ hκ hf hX
  obtain ⟨b', hb', hBn⟩ := carrierGaussian_ordinaryGraphMoment (S.fock ħ) D κ hκ
    (amplitude_smul Complex.I hf) hY
  have hA : a' = a := funext fun j => graphUnique (ha' j) (ha j)
  have hB : b' = b := funext fun j => graphUnique (hb' j) (hb j)
  rw [hA] at hAn
  rw [hB] at hBn
  have h := ((hAn.add hBn).sub (κ.trace_one.mul_left (2 * normAmp f ^ 2))).div_const 4
  rw [mul_one] at h
  exact h.congr_fun fun j => ordinary_annihilation_norm_sq S hf hX hY (ha j) (hb j)

end QG.Scalar.Integration
