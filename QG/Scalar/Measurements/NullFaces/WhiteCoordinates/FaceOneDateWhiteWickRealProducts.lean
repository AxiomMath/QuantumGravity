import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickProductFormula
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickBilateralReadout
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalContractedShellMembership

/-! Real compact factors and the exact multiplication-label readout. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Boson.Labels
open scoped ComplexConjugate ContDiff InnerProductSpace SchwartzMap
open QG.Scalar.Evaporation.TerminalContractedShell
open QG.Scalar.Evaporation.TerminalCottonInverse (quadrature)
open QG.Scalar.Evaporation.TerminalCompactLabels (CauchyTests cottonTest fourier_cottonTest)
open QG.Scalar.Evaporation.TerminalContractedShellMembership (whiteTestSpectrum)

namespace QG.Scalar.Laboratory

private def maskBranch (χ : Test) (p : Space3) (b : Bool) (x : Space3) : ℝ :=
  χ x * quadrature b (cis (⟪p,x⟫_ℝ))

private theorem maskBranch_support (χ : Test) (p : Space3) (b : Bool) :
    tsupport (maskBranch χ p b) ⊆ tsupport (χ : Space3 → ℝ) := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra h
  exact hx (by simp [maskBranch, image_eq_zero_of_notMem_tsupport h])

private theorem maskBranch_smooth (χ : Test) (p : Space3) (b : Bool) :
    ContDiff ℝ ∞ (maskBranch χ p b) := by
  have hc : ContDiff ℝ ∞ (fun x : Space3 => (⟪p,x⟫_ℝ : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((innerSL ℝ) p).contDiff
  have h : ContDiff ℝ ∞ (fun x : Space3 => cis (⟪p,x⟫_ℝ)) :=
    (contDiff_const.mul hc).cexp
  exact χ.smooth'.mul ((quadrature b).contDiff.comp h)

/-- Take a real or imaginary modulation of the same physical mask. -/
def whiteWickMaskBranch (χ : Test) (hχ : HasCompactSupport (χ : Space3 → ℝ))
    (p : Space3) (b : Bool) : Test :=
  let hf : HasCompactSupport (maskBranch χ p b) :=
    hχ.of_isClosed_subset (isClosed_tsupport _) (maskBranch_support χ p b)
  hf.toSchwartzMap (maskBranch_smooth χ p b)

theorem whiteWickMaskBranch_support (χ : Test) (hχ : HasCompactSupport (χ : Space3 → ℝ))
    (p : Space3) (b : Bool) :
    tsupport (whiteWickMaskBranch χ hχ p b : Space3 → ℝ) ⊆ tsupport (χ : Space3 → ℝ) :=
  maskBranch_support χ p b

theorem whiteWickMaskBranch_fourier (χ : Test) (hχ : HasCompactSupport (χ : Space3 → ℝ))
    (p q : Space3) (b : Bool) :
    transformSchwartz (whiteWickMaskBranch χ hχ p b) q =
      whiteWickCauchyQuadrature b (fun k => transformSchwartz χ (k-p)) q := by
  have hint : Integrable (fun x => cis (⟪p,x⟫_ℝ) * (χ x : ℂ)) := by
    refine χ.integrable.norm.mono' ?_ (ae_of_all _ fun x => ?_)
    · exact (show Continuous (fun x => cis (⟪p,x⟫_ℝ) * (χ x : ℂ)) by
        unfold cis; fun_prop).aestronglyMeasurable
    · rw [norm_mul]
      simp [cis, Complex.norm_exp]
  have hMul (x : Space3) :
      (whiteWickMaskBranch χ hχ p b x : ℂ) =
        (quadrature b (cis (⟪p,x⟫_ℝ) * (χ x : ℂ)) : ℂ) := by
    change ((χ x * quadrature b (cis (⟪p,x⟫_ℝ)) : ℝ) : ℂ) = _
    rw [mul_comm (cis _), ← Complex.real_smul, map_smul, smul_eq_mul]
  rw [← whiteWickCauchyMomentum_real]
  simp only [hMul]
  rw [whiteWickCauchyMomentum_quadrature b hint]
  congr 1
  funext k
  rw [whiteWickCauchyMomentum_modulate, whiteWickCauchyMomentum_real]

/-- Joint reflected-conjugate projection on the two outgoing frequencies. -/
def whiteWickJointReal (A : Plane → ℂ) (q : Plane) : ℂ := (A q + conj (A (-q))) / 2

theorem whiteWickJointReal_reflect (A : Plane → ℂ) (q : Plane) :
    conj (whiteWickJointReal A (-q)) = whiteWickJointReal A q := by
  simp [whiteWickJointReal, add_comm, map_ofNat]

/-- The joint-real part of each complex sample is the sum of four products
of real smooth tests, each inside its original mask. -/
theorem whiteWickJointReal_mask_product (χ₁ χ₂ : Test)
    (hχ₁ : HasCompactSupport (χ₁ : Space3 → ℝ))
    (hχ₂ : HasCompactSupport (χ₂ : Space3 → ℝ)) (p q : Plane) (z : ℂ) :
    let X (b : Bool) := transformSchwartz (whiteWickMaskBranch χ₁ hχ₁ p.1 b) q.1
    let Y (b : Bool) := transformSchwartz (whiteWickMaskBranch χ₂ hχ₂ p.2 b) q.2
    whiteWickJointReal (fun k =>
      z * (transformSchwartz χ₁ (k.1-p.1) * transformSchwartz χ₂ (k.2-p.2))) q =
      (z.re : ℂ) * (X false * Y false - X true * Y true) -
      (z.im : ℂ) * (X false * Y true + X true * Y false) := by
  dsimp only
  simp_rw [whiteWickMaskBranch_fourier]
  let F₁ (k : Space3) := transformSchwartz χ₁ (k-p.1)
  let F₂ (k : Space3) := transformSchwartz χ₂ (k-p.2)
  let X (b : Bool) := whiteWickCauchyQuadrature b F₁ q.1
  let Y (b : Bool) := whiteWickCauchyQuadrature b F₂ q.2
  change whiteWickJointReal (fun k => z * (F₁ k.1 * F₂ k.2)) q = _
  have h₁ := whiteWickCauchyQuadrature_recombine F₁ q.1
  have h₂ := whiteWickCauchyQuadrature_recombine F₂ q.2
  have h₃ : conj (F₁ (-q.1)) = X false - Complex.I * X true := by
    rw [← whiteWickCauchyQuadrature_recombine F₁ (-q.1)]
    simp [X, whiteWickCauchyQuadrature_reflect, sub_eq_add_neg]
  have h₄ : conj (F₂ (-q.2)) = Y false - Complex.I * Y true := by
    rw [← whiteWickCauchyQuadrature_recombine F₂ (-q.2)]
    simp [Y, whiteWickCauchyQuadrature_reflect, sub_eq_add_neg]
  change _ = (z.re : ℂ) * (X false * Y false - X true * Y true) -
    (z.im : ℂ) * (X false * Y true + X true * Y false)
  simp only [whiteWickJointReal, Prod.fst_neg, Prod.snd_neg, map_mul]
  rw [h₃, h₄, ← h₁, ← h₂]
  change (z * ((X false + Complex.I * X true) * (Y false + Complex.I * Y true)) +
    conj z * ((X false - Complex.I * X true) * (Y false - Complex.I * Y true))) / 2 = _
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  conv_lhs =>
    congr
    · congr
      · rw [hz]
      · rw [hz, map_add, map_mul]
  simp only [Complex.conj_ofReal, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The exact Cotton and white Fourier multiplier on a real Cauchy test. -/
theorem whiteWickCauchyReadout_whiteTestSpectrum (h : ℝ) (u : CauchyTests) (q : Space3) :
    whiteWickCauchyReadout h q (fun a => Sum.elim
      (fun ij : Axis × Axis => transformSchwartz (u.potential ij.1 ij.2) q)
      (fun _ => transformSchwartz u.scalar q) a) = whiteTestSpectrum h u q := by
  funext a
  rcases a with ⟨i,j⟩ | ⟨⟩
  · change whiteWickCauchyReadout h q _ (tt i j) =
      fieldScale h * (positionWeight q : ℂ) * fourierSlice u.slice q (tt i j)
    rw [whiteWickCauchyReadout_tt, fourierSlice_component]
    change _ = _ * transformSchwartz (cottonTest u.potential i j) q
    rw [fourier_cottonTest]
    rfl
  · rename_i a
    cases a
    change whiteWickCauchyReadout h q _ sc =
      fieldScale h * (momentumWeight q : ℂ) * fourierSlice u.slice q sc
    rw [whiteWickCauchyReadout_sc, fourierSlice_component]
    rfl

end QG.Scalar.Laboratory
