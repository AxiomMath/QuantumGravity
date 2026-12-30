import QG.Scalar.Scattering.Products.MarkComplex
import QG.Scalar.Fields.Operators.CutGraph
import QG.Boson.Removal.Extension

/-! The actual real vacuum derivative in the original cut coordinates.
Its coherent matrix elements contain a linear single and a quadratic pair. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition
open private config_total from QG.Boson.Removal.Extension

variable {c : Constants} {H : Hilbert} (A : Shear c) (S : Sectors H) (B : WhiteBasis)

def cutLine (g : Amp) : H.E :=
  deriv (fun t : ℝ => A.W S B (t • g) S.vac) 0

private theorem cutLine_pair {g : Amp} (y : H.E)
    (h : ∀ u : realFrameSpace, ⟪S.expVec (configuration u), y⟫_ℂ =
      A.symbol g u 0 * Complex.exp (pairAmp (configuration u) (configuration 0)))
    (u : realFrameSpace) : ⟪S.expVec (configuration u), Complex.I • y⟫_ℂ =
      pairAmp (configuration u) g + Complex.I * (3 / (c.hbar : ℂ)) * A.A (shift g) u u := by
  have h0 (f : Amp) : pairAmp f (configuration 0) = 0 := by
    rw [realFrame_pair_congr EventuallyEq.rfl config_zero]
    simp [pairAmp]
  have hq : A.A (shift g) (0-u) (0-u) = A.A (shift g) u u := by
    simp only [zero_sub, map_neg, neg_apply, neg_neg]
  have alg (a b d : ℂ) : Complex.I * (-Complex.I * a + b * d) = a + Complex.I * b * d := by
    rw [mul_add, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul, mul_assoc]
  simp only [inner_smul_right, h u, Shear.symbol, h0, Complex.exp_zero, mul_one, sub_zero, hq]
  exact alg _ _ _

set_option maxHeartbeats 600000 in
theorem cutLine_spec {g : Amp} (hg : Amplitude g) :
    HasDerivAt (fun t : ℝ => A.W S B (t • g) S.vac) (cutLine A S B g) 0 ∧
      ∀ u : realFrameSpace, ⟪S.expVec (configuration u), cutLine A S B g⟫_ℂ =
        pairAmp (configuration u) g + Complex.I * (3 / (c.hbar : ℂ)) * A.A (shift g) u u := by
  have h := (generators_spec A S B hg).1
  obtain ⟨y,hy,hs⟩ := cut_graph A S B hg h 0
  rw [S.expVec_congr (config_valid 0) zero_amplitude config_zero] at hy
  have hd : HasDerivAt (fun t : ℝ => A.W S B (t • g) S.vac) (Complex.I • y) 0 :=
    (h.2 S.vac y).mpr hy
  have he : cutLine A S B g = Complex.I • y := hd.deriv
  rw [he]
  exact ⟨hd, cutLine_pair A S y hs⟩

set_option maxHeartbeats 1200000 in
theorem cutLine_linear (f g : Amp) (hf : Amplitude f) (hg : Amplitude g) (t : ℝ) :
    cutLine A S B (t • f + g) = t • cutLine A S B f + cutLine A S B g := by
  apply eqByTotal (config_total S)
  intro u
  change ⟪S.expVec (configuration u), cutLine A S B ((t : ℂ) • f + g)⟫_ℂ =
    ⟪S.expVec (configuration u), (t : ℂ) • cutLine A S B f + cutLine A S B g⟫_ℂ
  rw [
    (cutLine_spec A S B (amplitude_add (amplitude_smul _ hf) hg)).2 u,
    inner_add_right, inner_smul_right, (cutLine_spec A S B hf).2 u, (cutLine_spec A S B hg).2 u,
    shift_add (amplitude_smul _ hf) hg, shift_smul t hf, pair_add_right (amplitude_smul _ hf) hg
      (config_valid u), pair_smul_right]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, Complex.ofReal_add,
    Complex.ofReal_mul]
  ring

set_option maxHeartbeats 600000 in
theorem cutLine_congr (f g : Amp) (hf : Amplitude f) (hg : Amplitude g)
    (he : f =ᵐ[volume] g) : cutLine A S B f = cutLine A S B g := by
  apply eqByTotal (config_total S)
  intro u
  rw [(cutLine_spec A S B hf).2 u, (cutLine_spec A S B hg).2 u, shift_congr hf hg he,
    realFrame_pair_congr EventuallyEq.rfl he]

def cutMark (j : MarkKind) := markComplex j (cutLine A S B)

theorem cutMark_linear (j : MarkKind) (f g : Amp) (hf : Amplitude f) (hg : Amplitude g) (a : ℂ) :
    cutMark A S B j (a • f + g) = a • cutMark A S B j f + cutMark A S B j g :=
  markComplex_linear _ (cutLine_linear A S B) j hf hg a

theorem cutMark_congr (j : MarkKind) (f g : Amp) (hf : Amplitude f) (hg : Amplitude g)
    (he : f =ᵐ[volume] g) : cutMark A S B j f = cutMark A S B j g :=
  markComplex_congr _ (cutLine_congr A S B) j hf hg he

theorem cutMark_graph {x : Realized c} (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (hJ : x.J S.vac = S.vac)
    (w : Field x) (j : MarkKind) {g : Amp} (hg : Amplitude g) :
    Graph (markOperator w j g) x.o (x.J (cutMark A S B j g)) := by
  refine markComplex_graph w (cutLine A S B) ?_ j hg
  intro f hf
  have ho : x.o = x.J S.vac := by
    rw [hJ]
    change x.C.D.S.vacuum = _
    rw [x.Q.vacuum, hx]
    rfl
  have he : (fun t : ℝ => w.W (t • f) x.o) =
      (fun t : ℝ => x.J (A.W S B (t • f) S.vac)) := by
    funext t
    rw [ho, field_action x A S B hx w (line_valid hf t)]
  rw [he]
  exact (x.J.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt
    |>.comp_hasDerivAt 0 (cutLine_spec A S B hf).1

end QG.Scalar.Scattering
