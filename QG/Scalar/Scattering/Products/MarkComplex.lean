import QG.Scalar.Scattering.Products.MarkOperator
import QG.Boson.AmpSpace

/-! The complex extension of the real vacuum derivative for each mark. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel Boson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def markComponent (j : MarkKind) (d : Amp → E) (g : Amp) : E :=
  match j with
  | .real => d g
  | .imaginary => (-Complex.I) • d (Complex.I • g)
  | .both => (2 : ℝ)⁻¹ • (d g + (-Complex.I) • d (Complex.I • g))

def markComplex (j : MarkKind) (d : Amp → E) (f : Amp) : E :=
  markComponent j d (realAmplitude f) + Complex.I • markComponent j d (imagAmplitude f)

private theorem realAmplitude_valid {f : Amp} (hf : Amplitude f) : Amplitude (realAmplitude f) := by
  rw [realAmplitude, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact amplitude_smul _ (amplitude_add hf (mate_valid hf))

private theorem imagAmplitude_valid {f : Amp} (hf : Amplitude f) : Amplitude (imagAmplitude f) :=
  amplitude_smul _ (amplitude_sub hf (mate_valid hf))

theorem markComplex_graph {c : Constants} {x : Realized c} (w : Field x) (d : Amp → x.H.E)
    (h : ∀ f, Amplitude f → HasDerivAt (fun t : ℝ => w.W (t • f) x.o) (x.J (d f)) 0)
    (j : MarkKind) {f : Amp} (hf : Amplitude f) :
    Graph (markOperator w j f) x.o (x.J (markComplex j d f)) := by
  have hMark (g : Amp) (hg : Amplitude g) : MarkReal w g x.o (x.J (markComponent j d g)) j := by
    have hImag : HasDerivAt (fun t : ℝ => w.W (t • Complex.I • g) x.o)
        (Complex.I • x.J ((-Complex.I) • d (Complex.I • g))) 0 := by
      rw [map_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
      exact h (Complex.I • g) (amplitude_smul _ hg)
    cases j with
    | real => exact h g hg
    | imaginary => exact hImag
    | both =>
      refine ⟨x.J (d g), x.J ((-Complex.I) • d (Complex.I • g)), h g hg, hImag, ?_⟩
      simp only [markComponent, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, map_add]
  apply (graph_markOperator w j f _ _).mpr
  refine ⟨_, _, hMark _ (realAmplitude_valid hf), hMark _ (imagAmplitude_valid hf), ?_⟩
  simp only [markComplex, map_smul, map_add]

private theorem conj_re_add_im (a : ℂ) : conj a = (a.re : ℂ) - (a.im : ℂ) * Complex.I := calc
  conj a = conj ((a.re : ℂ) + (a.im : ℂ) * Complex.I) :=
    congrArg (starRingEnd ℂ) (Complex.re_add_im a).symm
  _ = _ := by simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, sub_eq_add_neg]

private theorem realAmplitude_linear (a : ℂ) (f g : Amp) :
    realAmplitude (a • f + g) =
      a.re • realAmplitude f + (-a.im • imagAmplitude f + realAmplitude g) := by
  have ha : a = (a.re : ℂ) + (a.im : ℂ) * Complex.I := (Complex.re_add_im a).symm
  have hc := conj_re_add_im a
  simp only [realAmplitude, imagAmplitude, mate_add_apply, mate_smul_apply]
  funext k i
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.ofReal_neg]
  nth_rw 1 [ha]
  rw [hc]
  ring

private theorem imagAmplitude_linear (a : ℂ) (f g : Amp) :
    imagAmplitude (a • f + g) =
      a.im • realAmplitude f + (a.re • imagAmplitude f + imagAmplitude g) := by
  have ha : a = (a.re : ℂ) + (a.im : ℂ) * Complex.I := (Complex.re_add_im a).symm
  have hc := conj_re_add_im a
  simp only [imagAmplitude, realAmplitude, mate_add_apply, mate_smul_apply]
  funext k i
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_ofNat]
  nth_rw 1 [ha]
  rw [hc]
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem markComponent_linear (d : Amp → E)
    (hl : ∀ f g, Amplitude f → Amplitude g → ∀ a : ℝ, d (a • f + g) = a • d f + d g)
    (j : MarkKind) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (a : ℝ) :
    markComponent j d (a • f + g) = a • markComponent j d f + markComponent j d g := by
  have hImag : (-Complex.I) • d (Complex.I • (a • f + g)) =
      a • ((-Complex.I) • d (Complex.I • f)) + (-Complex.I) • d (Complex.I • g) := by
    rw [smul_add, smul_comm Complex.I a, hl _ _ (amplitude_smul _ hf) (amplitude_smul _ hg),
      smul_add, smul_comm (-Complex.I) a]
  cases j with
  | real => exact hl f g hf hg a
  | imaginary => exact hImag
  | both =>
    simp only [markComponent]
    rw [hl f g hf hg a, hImag]
    simp only [smul_add, smul_comm a ((2 : ℝ)⁻¹)]
    abel

theorem markComplex_linear (d : Amp → E)
    (hl : ∀ f g, Amplitude f → Amplitude g → ∀ a : ℝ, d (a • f + g) = a • d f + d g)
    (j : MarkKind) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (a : ℂ) :
    markComplex j d (a • f + g) = a • markComplex j d f + markComplex j d g := by
  have hRf := realAmplitude_valid hf
  have hIf := imagAmplitude_valid hf
  have hRg := realAmplitude_valid hg
  have hIg := imagAmplitude_valid hg
  have h₁ : Amplitude (-a.im • imagAmplitude f + realAmplitude g) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact amplitude_add (amplitude_smul _ hIf) hRg
  have h₂ : Amplitude (a.re • imagAmplitude f + imagAmplitude g) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact amplitude_add (amplitude_smul _ hIf) hIg
  simp only [markComplex, realAmplitude_linear, imagAmplitude_linear,
    markComponent_linear d hl j hRf h₁, markComponent_linear d hl j hIf hRg,
    markComponent_linear d hl j hRf h₂, markComponent_linear d hl j hIf hIg]
  have hRect : ((a.re : ℂ) + (a.im : ℂ) * Complex.I) * Complex.I =
      (a.re : ℂ) * Complex.I - (a.im : ℂ) := by
    rw [add_mul, mul_assoc, Complex.I_mul_I, mul_neg, mul_one, sub_eq_add_neg]
  conv_rhs => rw [← Complex.re_add_im a]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal,
    add_smul, smul_add, smul_smul, hRect, sub_smul, Complex.ofReal_neg, neg_smul]
  rw [mul_comm Complex.I (a.re : ℂ), mul_comm Complex.I (a.im : ℂ)]
  abel

theorem markComplex_congr (d : Amp → E)
    (h : ∀ f g, Amplitude f → Amplitude g → f =ᵐ[volume] g → d f = d g)
    (j : MarkKind) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (he : f =ᵐ[volume] g) : markComplex j d f = markComplex j d g := by
  have hR : realAmplitude f =ᵐ[volume] realAmplitude g :=
    (he.add (realMate_congr he)).const_smul ((2 : ℝ)⁻¹)
  have hI : imagAmplitude f =ᵐ[volume] imagAmplitude g :=
    (he.sub (realMate_congr he)).const_smul (-Complex.I / 2)
  have hComponent {u v : Amp} (hu : Amplitude u) (hv : Amplitude v) (huv : u =ᵐ[volume] v) :
      markComponent j d u = markComponent j d v := by
    have h₀ := h u v hu hv huv
    have h₁ := h (Complex.I • u) (Complex.I • v) (amplitude_smul _ hu) (amplitude_smul _ hv)
      (huv.const_smul Complex.I)
    cases j <;> simp only [markComponent, h₀, h₁]
  rw [markComplex, markComplex, hComponent (realAmplitude_valid hf) (realAmplitude_valid hg) hR,
    hComponent (imagAmplitude_valid hf) (imagAmplitude_valid hg) hI]

private theorem normAmp_smul_complex (a : ℂ) {f : Amp} (hf : Amplitude f) :
    normAmp (a • f) = ‖a‖ * normAmp f := by
  rw [← ampLp_norm (amplitude_smul a hf), ampLp_smul a hf, norm_smul, ampLp_norm hf]

private theorem normAmp_mate_eq (f : Amp) : normAmp (realMate f) = normAmp f := by
  simp only [normAmp, mate_pair, Complex.conj_re]

private theorem realAmplitude_norm_le {f : Amp} (hf : Amplitude f) :
    normAmp (realAmplitude f) ≤ normAmp f := by
  rw [realAmplitude, RCLike.real_smul_eq_coe_smul (K := ℂ),
    normAmp_smul_complex _ (amplitude_add hf (mate_valid hf))]
  have h := norm_add_le (ampLp f) (ampLp (realMate f))
  rw [← ampLp_add hf (mate_valid hf), ampLp_norm (amplitude_add hf (mate_valid hf)),
    ampLp_norm hf, ampLp_norm (mate_valid hf), normAmp_mate_eq] at h
  norm_num [Complex.norm_real, Real.norm_eq_abs]
  linarith

private theorem imagAmplitude_norm_le {f : Amp} (hf : Amplitude f) :
    normAmp (imagAmplitude f) ≤ normAmp f := by
  rw [imagAmplitude, normAmp_smul_complex _ (amplitude_sub hf (mate_valid hf))]
  have h := norm_sub_le (ampLp f) (ampLp (realMate f))
  rw [← ampLp_sub hf (mate_valid hf), ampLp_norm (amplitude_sub hf (mate_valid hf)),
    ampLp_norm hf, ampLp_norm (mate_valid hf), normAmp_mate_eq] at h
  rw [norm_div, norm_neg, Complex.norm_I]
  norm_num
  linarith

private theorem markComponent_sub_le (j : MarkKind) (d e : Amp → E) {g : Amp} {C : ℝ}
    (hg : Amplitude g) (h₀ : ‖d g - e g‖ ≤ C * normAmp g)
    (h₁ : ‖d (Complex.I • g) - e (Complex.I • g)‖ ≤ C * normAmp (Complex.I • g)) :
    ‖markComponent j d g - markComponent j e g‖ ≤ C * normAmp g := by
  have hImag :
      ‖(-Complex.I) • d (Complex.I • g) - (-Complex.I) • e (Complex.I • g)‖ ≤ C * normAmp g := by
    rw [normAmp_smul_complex _ hg, Complex.norm_I, one_mul] at h₁
    rw [← smul_sub, norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact h₁
  cases j with
  | real => exact h₀
  | imaginary => exact hImag
  | both =>
    simp only [markComponent, ← smul_sub, norm_smul, Real.norm_eq_abs]
    rw [show |(2 : ℝ)⁻¹| = 1/2 by norm_num, add_sub_add_comm]
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h₀ hImag))
      (by norm_num)).trans_eq (by ring)

private theorem markComplex_sub_le_of (P : Amp → Prop) (d e : Amp → E) {C : ℝ}
    (h : ∀ g, Amplitude g → P g → ‖d g - e g‖ ≤ C * normAmp g) (hC : 0 ≤ C)
    (j : MarkKind) {f : Amp} (hf : Amplitude f) (hR : P (realAmplitude f))
    (hI : P (imagAmplitude f)) (hRot : ∀ {g}, P g → P (Complex.I • g)) :
    ‖markComplex j d f - markComplex j e f‖ ≤ 2 * C * normAmp f := by
  have hReal := realAmplitude_valid hf
  have hImag := imagAmplitude_valid hf
  have h₀ := markComponent_sub_le j d e hReal (h _ hReal hR)
    (h _ (amplitude_smul _ hReal) (hRot hR))
  have h₁ := markComponent_sub_le j d e hImag (h _ hImag hI)
    (h _ (amplitude_smul _ hImag) (hRot hI))
  rw [markComplex, markComplex, add_sub_add_comm, ← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul]
  calc
    _ ≤ C * normAmp (realAmplitude f) + C * normAmp (imagAmplitude f) := add_le_add h₀ h₁
    _ ≤ C * normAmp f + C * normAmp f := by
      exact add_le_add (mul_le_mul_of_nonneg_left (realAmplitude_norm_le hf) hC)
        (mul_le_mul_of_nonneg_left (imagAmplitude_norm_le hf) hC)
    _ = _ := by ring

theorem markComplex_sub_le (d e : Amp → E) {C : ℝ}
    (h : ∀ g, Amplitude g → ‖d g - e g‖ ≤ C * normAmp g) (hC : 0 ≤ C)
    (j : MarkKind) {f : Amp} (hf : Amplitude f) :
    ‖markComplex j d f - markComplex j e f‖ ≤ 2 * C * normAmp f :=
  markComplex_sub_le_of (fun _ => True) d e (fun g hg _ => h g hg) hC j hf trivial trivial
    (fun _ => trivial)

theorem markComplex_sub_le_inBand (d e : Amp → E) {a b C : ℝ}
    (h : ∀ g, Amplitude g → inBand a b g → ‖d g - e g‖ ≤ C * normAmp g) (hC : 0 ≤ C)
    (j : MarkKind) {f : Amp} (hf : Amplitude f) (hBand : inBand a b f) :
    ‖markComplex j d f - markComplex j e f‖ ≤ 2 * C * normAmp f := by
  have hNeg : inBand a b (realMate f) := by
    filter_upwards [(Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae
      hBand] with k hk
    intro hOut
    have he := hk (by simpa only [norm_neg] using hOut)
    funext i
    simp [realMate, he]
  refine markComplex_sub_le_of (inBand a b) d e h hC j hf ?_ ?_ ?_
  · filter_upwards [hBand, hNeg] with k hk hk'
    intro ho
    simp only [realAmplitude, Pi.smul_apply, Pi.add_apply, hk ho, hk' ho, add_zero, smul_zero]
  · filter_upwards [hBand, hNeg] with k hk hk'
    intro ho
    simp only [imagAmplitude, Pi.smul_apply, Pi.sub_apply, hk ho, hk' ho, sub_zero, smul_zero]
  · intro g hg
    filter_upwards [hg] with k hk
    intro ho
    simp only [Pi.smul_apply, hk ho, smul_zero]

end QG.Scalar.Scattering
