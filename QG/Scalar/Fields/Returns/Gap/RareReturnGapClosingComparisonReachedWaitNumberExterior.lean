import QG.Scalar.Fields.Returns.Sharp.SharpReturnOutsideLaw
import QG.Scalar.Fields.Returns.Sharp.SharpReturnLocalKick
import QG.Scalar.Fields.Returns.Closing.RareReturnWickDrift

/-! The centered closing pulse leaves the entire exterior occupation law unchanged. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private indicator_amp offBand_exp_mem from QG.Scalar.Fields.Returns.Sharp.SharpReturnOutsideLaw
open private local_pair_zero shift_preserves_zeros wick_translated_eq_of_zero
  from QG.Scalar.Fields.Returns.Sharp.SharpReturnLocalKick

variable {H : Hilbert} {c : Constants}

private theorem reached_localKick_exterior_phase (S : Sectors H) {V : Set Space3}
    (hV : MeasurableSet V) {w : Space3 → ℝ} (hw : Measurable w)
    (hwV : ∀ k ∈ V, w k = 0) (U : Unitary H H)
    (hU : ∀ f : Amp, Amplitude f → (∀ᵐ k ∂volume, k ∈ V → f k = 0) → ∀ v,
      U (S.displacement f v) = S.displacement f (U v))
    (t : ℝ) (v : H.E) :
    let E := (sharpAdditiveObservable w hw).spectral S
    E.bounded (wave t) (U v) = U (E.bounded (wave t) v) := by
  intro E
  let B := E.bounded (wave t)
  have hOp : B.comp (unitaryOp U) = (unitaryOp U).comp B := by
    apply onTotal S.total
    rintro ⟨g,hg⟩
    change B (U (S.expVec g)) = U (B (S.expVec g))
    let f := V.indicator g
    let e := Vᶜ.indicator g
    have hf := indicator_amp hV hg
    have he := indicator_amp hV.compl hg
    have hfV : ∀ᵐ k ∂volume, k ∉ V → f k = 0 :=
      ae_of_all _ fun k hk => indicator_of_notMem hk g
    have heV : ∀ᵐ k ∂volume, k ∈ V → e k = 0 :=
      ae_of_all _ fun k hk => indicator_of_notMem (notMem_compl_iff.mpr hk) g
    have hSum : f + e = g := by
      funext k
      by_cases hk : k ∈ V <;> simp [f, e, hk, Pi.add_apply]
    let T := (S.displacement f).trans U
    have hT (a : Amp) (ha : Amplitude a) (haV : ∀ᵐ k ∂volume, k ∈ V → a k = 0)
        (z : H.E) : T (S.displacement a z) = S.displacement a (T z) := by
      change U (S.displacement f (S.displacement a z)) =
        S.displacement a (U (S.displacement f z))
      rw [S.displacement_swap hf ha, local_pair_zero hfV haV]
      simpa only [map_smul, Complex.zero_im, mul_zero, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero, one_smul] using hU a ha haV (S.displacement f z)
    have hWeight : ∀ᵐ k ∂volume, w k ≠ 0 → f k = 0 :=
      hfV.mono fun k hk h => hk (fun hmem => h (hwV k hmem))
    have hPhase := sharpReturn_localKick_outside_phase S hV hw hwV T hT t
      (offBand_exp_mem S he heV)
    change B (U (S.displacement f (S.expVec e))) = U (S.displacement f (B (S.expVec e))) at hPhase
    rw [← sharpAdditiveObservable_displacement_wait S hw t hf hWeight (S.expVec e),
      S.ordinary hf he, hSum, map_smul, map_smul, map_smul, map_smul] at hPhase
    exact smul_right_injective H.E (Complex.exp_ne_zero _) hPhase
  exact DFunLike.congr_fun hOp v

/-- In physical Fock coordinates, the centered last pulse leaves the law of
any additive momentum weight vanishing on the enlarged annulus unchanged.
This includes the count of exterior particles on arbitrary incident columns.
The ordinary displacement cancels on the actual centered word. -/
theorem rareReturn_closing_reached_exterior_law (A : Shear c) (S : Sectors H)
    (B : WhiteBasis) {δ M L : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hL : 0 < L)
    {q : Amp} (hq : Amplitude q)
    (hBand : ∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → frameRep (shift q) k = 0)
    (b : ℝ) {w : Space3 → ℝ} (hw : Measurable w) (v : H.E) :
    let Hlog := rareReturn_annularLog δ L
    let V := {k : Space3 | δ/(2*L*Hlog) ≤ ‖k‖ ∧ ‖k‖ ≤ 2*(1+M)*Hlog/L}
    (∀ k ∈ V, w k = 0) →
    let E := (sharpAdditiveObservable w hw).spectral S
    E.law (A.W S B (-((b : ℂ) • q)) (S.displacement ((b : ℂ) • q) v)) = E.law v := by
  intro Hlog V hwV E
  let r := (b : ℂ) • q
  let U := (S.displacement r).trans (A.W S B (-r))
  let Q := A.form (shift r)
  have hr : Amplitude r := amplitude_smul _ hq
  have hAction (z : H.E) : U z = Q.action S B (1/c.hbar) z := by
    apply (A.W S B r).injective
    change A.W S B r (A.W S B (-r) (S.displacement r z)) = _
    rw [A.W_inv S B hr, A.W_apply, show A.twist S B (shift r) =
      Q.action S B (-1 / c.hbar) from rfl, Q.group]
    have hTime : -1 / c.hbar + 1 / c.hbar = 0 := by rw [neg_div, neg_add_cancel]
    rw [hTime, Q.action_zero]
  have hrBand : ∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → frameRep (shift r) k = 0 := by
    rw [show shift r = b • shift q from shift_smul b hq]
    filter_upwards [hBand, frameRep_real_smul b (shift q)] with k hk hRep hOutside
    rw [hRep, Pi.smul_apply, hk hOutside, smul_zero]
  obtain ⟨_, _, hContract⟩ := rareReturn_annular_linear_contraction A hδ hM
  have hZero := (hContract hL (shift r) B hrBand).2
  have hV : MeasurableSet V :=
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hSym (k : Space3) : -k ∈ V ↔ k ∈ V := by simp only [V, mem_ofPred_eq, norm_neg]
  have hU (f : Amp) (hf : Amplitude f) (hfV : ∀ᵐ k ∂volume, k ∈ V → f k = 0)
      (z : H.E) : U (S.displacement f z) = S.displacement f (U z) := by
    have hg := shift_preserves_zeros hf hSym hfV
    have hB (u : realFrameSpace) : Q.B (shift f) u = 0 := by
      rw [show Q.B (shift f) u = 3 * A.A (shift r) (shift f) u from A.form_B _ _ _,
        A.swap₂, hZero u (shift f) hg, mul_zero]
    have hL' : Q.L (shift f) = 0 := by
      rw [show Q.L (shift f) = 3 * A.A (shift r) (shift r) (shift f) from A.form_L _ _,
        hZero (shift r) (shift f) hg, mul_zero]
    rw [hAction, hAction, Q.action_translate S B hf, wick_translated_eq_of_zero Q _ hB hL']
  change E.law (U v) = E.law v
  let := E.finite (U v)
  let := E.finite v
  apply Measure.ext_of_charFun
  funext t
  simp only [← waveChar, ← boundedDiag _ (waveBB t)]
  rw [reached_localKick_exterior_phase S hV hw hwV U hU t v, U.inner_map_map]

end QG.Scalar.Fields
