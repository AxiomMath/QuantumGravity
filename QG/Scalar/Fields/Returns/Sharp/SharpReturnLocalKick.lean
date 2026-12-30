import QG.Scalar.Fields.Returns.Sharp.SharpReturnBandCommutant
import QG.Scalar.Fields.Returns.Sharp.SharpReturnShearKernel
import QG.Scalar.Fields.Returns.Sharp.SharpReturnBandCount

/-! Exterior Weyl commutation of the actual second kick transfers the
local count law to its orbit on the vacuum. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert}

private theorem wick_translated_eq_of_zero (P : WickForm) (u : realFrameSpace)
    (hB : ∀ v, P.B u v = 0) (hL : P.L u = 0) : P.translated u = P := by
  have hB' : P.B u = 0 := by ext v; exact hB v
  cases P
  simp_all [WickForm.translated]

private theorem shift_preserves_zeros {f : Amp} (hf : Amplitude f) {V : Set Space3}
    (hSym : ∀ k, -k ∈ V ↔ k ∈ V) (hV : ∀ᵐ k ∂volume, k ∈ V → f k = 0) :
    ∀ᵐ k ∂volume, k ∈ V → frameRep (shift f) k = 0 := by
  have hNeg := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae hV
  filter_upwards [hV,hNeg,shift_rep hf] with k hk hn hr hkV
  rw [hr]
  funext i
  simp [shiftAmp,rotateScalar,signAmp,realMate,undoScalar,hk hkV,hn ((hSym k).mpr hkV)]

private theorem local_pair_zero {f g : Amp} {V : Set Space3}
    (hfV : ∀ᵐ k ∂volume, k ∉ V → f k = 0) (hgV : ∀ᵐ k ∂volume, k ∈ V → g k = 0) :
    pairAmp f g = 0 := by
  rw [pairAmp, ← integral_zero (α := Space3) (G := ℂ)]
  apply integral_congr_ae
  filter_upwards [hfV,hgV] with k hf hg
  by_cases hk : k ∈ V
  · simp [hg hk]
  · simp [hf hk]

private theorem shearKick_commutes_of_support {c : Constants} {S : Sectors H} {B : WhiteBasis}
    {A : Shear c} {V : Set Space3} {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hfV : ∀ᵐ k ∂volume, k ∉ V → f k = 0) (hgV : ∀ᵐ k ∂volume, k ∈ V → g k = 0)
    (hAnn : ∀ u, A.A (shift f) (shift g) u = 0) (v : H.E) :
    A.W S B f (S.displacement g v) = S.displacement g (A.W S B f v) := by
  let P := A.form (shift f)
  have hB (u : realFrameSpace) : P.B (shift g) u = 0 := by
    rw [A.form_B,hAnn u,mul_zero]
  have hL : P.L (shift g) = 0 := by
    rw [A.form_L,A.swap₂,hAnn (shift f),mul_zero]
  have htrans := wick_translated_eq_of_zero P (shift g) hB hL
  have hsw (u : H.E) : S.displacement f (S.displacement g u) =
      S.displacement g (S.displacement f u) := by
    rw [S.displacement_swap hf hg,local_pair_zero hfV hgV]
    simp
  simp only [A.W_apply,Shear.twist]
  change S.displacement f (P.action S B _ (S.displacement g v)) =
    S.displacement g (S.displacement f (P.action S B _ v))
  rw [P.action_translate S B hg,htrans,hsw]

/-- The shear kick commutes with all ordinary displacements outside any
band containing its one-particle label and the annulus of its contraction. -/
theorem sharpReturn_shearKick_annulus_commutes {c : Constants} (A : Shear c)
    (S : Sectors H) (B : WhiteBasis) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > (0 : ℝ), ∀ {V : Set Space3}, (∀ k, -k ∈ V ↔ k ∈ V) →
      (∀ k : Space3, ε ≤ ‖k‖ ∧ ‖k‖ ≤ 2 / (2 : ℝ)^A.cut.first → k ∈ V) →
      ∀ {f g : Amp}, Amplitude f → Amplitude g →
      (∀ᵐ k ∂volume, ‖k‖ < δ → f k = 0) →
      (∀ᵐ k ∂volume, k ∉ V → f k = 0) →
      (∀ᵐ k ∂volume, k ∈ V → g k = 0) →
      ∀ v, A.W S B f (S.displacement g v) = S.displacement g (A.W S B f v) := by
  obtain ⟨ε,hε,hAnn⟩ := sharpReturn_shear_annulus A hδ
  refine ⟨ε,hε,fun {V} hSym hAnnV {f g} hf hg hfδ hfV hgV v => ?_⟩
  have hsδ : ∀ k : Space3, -k ∈ {k : Space3 | ‖k‖ < δ} ↔ k ∈ {k : Space3 | ‖k‖ < δ} := by
    simp
  have hd := shift_preserves_zeros hf hsδ hfδ
  have hgShift := (shift_preserves_zeros hg hSym hgV).mono fun k hk hann => hk (hAnnV k hann)
  exact shearKick_commutes_of_support hf hg hfV hgV (fun u => hAnn _ _ u hd hgShift) v

/-- A real positive band radius controls the one-particle label and
the translated Wick form for all sufficiently soft contracted labels. -/
theorem sharpReturn_shearKick_soft_annulus_commutes {c : Constants} (A : Shear c)
    (S : Sectors H) (B : WhiteBasis) {η : ℝ} (hη : 0 < η) :
    ∃ e > (0:ℝ), e ≤ η ∧ ∀ {δ : ℝ}, 0 < δ →
      ∃ ε > (0:ℝ), ∀ {V : Set Space3}, (∀ k, -k ∈ V ↔ k ∈ V) →
        (∀ k : Space3, ε ≤ ‖k‖ ∧ ‖k‖ ≤ η → k ∈ V) →
        ∀ {f g : Amp}, Amplitude f → Amplitude g →
        (∀ᵐ k ∂volume, k ∉ {k : Space3 | δ ≤ ‖k‖ ∧ ‖k‖ < e} → f k = 0) →
        (∀ᵐ k ∂volume, k ∉ V → f k = 0) →
        (∀ᵐ k ∂volume, k ∈ V → g k = 0) →
        ∀ v, A.W S B f (S.displacement g v) = S.displacement g (A.W S B f v) := by
  obtain ⟨e,he,hband⟩ := sharpReturn_shear_soft_annulus A hη
  refine ⟨min e η,lt_min he hη,min_le_right _ _,fun {δ} hδ => ?_⟩
  obtain ⟨ε,hε,hAnn⟩ := hband hδ
  refine ⟨ε,hε,fun {V} hSym hAnnV {f g} hf hg hfδ hfV hgV v => ?_⟩
  have hsδ : ∀ k : Space3, -k ∈ {k : Space3 | k ∉ {u : Space3 | δ ≤ ‖u‖ ∧ ‖u‖ < e}} ↔
      k ∈ {k : Space3 | k ∉ {u : Space3 | δ ≤ ‖u‖ ∧ ‖u‖ < e}} := by simp
  have hd := shift_preserves_zeros hf hsδ
    (hfδ.mono fun k hk hout => hk (fun hin => hout ⟨hin.1,hin.2.trans_le (min_le_left _ _)⟩))
  have hgShift := (shift_preserves_zeros hg hSym hgV).mono fun k hk hann => hk (hAnnV k hann)
  exact shearKick_commutes_of_support hf hg hfV hgV (fun u => hAnn _ _ u hd hgShift) v

/-- The band count after a local unitary has the same law for every
normalized exterior incident vector as it does for the vacuum. -/
theorem sharpReturn_localKick_bandLaw (S : Sectors H) {V : Set Space3} (hV : MeasurableSet V)
    (U : Unitary H H)
    (hU : ∀ g : Amp, Amplitude g → (∀ᵐ k ∂volume, k ∈ V → g k = 0) →
      ∀ v, U (S.displacement g v) = S.displacement g (U v))
    {v : H.E} (hvN : ‖v‖ = 1) (hv : v ∈ sharpOffBand S V) :
    ((sharpBandCount V hV).spectral S).law (U v) =
      ((sharpBandCount V hV).spectral S).law (U S.vac) := by
  let A := (sharpBandCount V hV).spectral S
  let := A.finite (U v)
  let := A.finite (U S.vac)
  apply Measure.ext_of_charFun
  funext t
  simp only [← waveChar, ← boundedDiag _ (waveBB t)]
  let T : Op H := unitaryOp U.symm * A.bounded (wave t) * unitaryOp U
  have hT (w : H.E) : T w = U.symm (A.bounded (wave t) (U w)) := rfl
  have hTg (g : Amp) (hg : Amplitude g) (hgV : ∀ᵐ k ∂volume, k ∈ V → g k = 0)
      (w : H.E) : T (S.displacement g w) = S.displacement g (T w) := by
    have hsym (u : H.E) : U.symm (S.displacement g u) = S.displacement g (U.symm u) := by
      apply U.injective
      rw [U.apply_symm_apply,hU g hg hgV,U.apply_symm_apply]
    have hA (u : H.E) : A.bounded (wave t) (S.displacement g u) =
        S.displacement g (A.bounded (wave t) u) := by
      let m (k : Space3) : ℝ := if k ∈ V then 1 else 0
      have hm : Measurable m := measurable_const.indicator hV
      have hzero : ∀ᵐ k ∂volume, m k ≠ 0 → g k = 0 := hgV.mono fun k hk h => by
        by_cases hkV : k ∈ V
        · exact hk hkV
        · exact (h (by simp [m,hkV])).elim
      exact sharpAdditiveObservable_displacement_wait S hm t hg hzero u
    rw [hT,hT,hU g hg hgV,hA,hsym]
  have h := sharpReturn_offBand_commutant_expect S T hTg hv
  rw [hvN,Complex.ofReal_one,one_pow,mul_one] at h
  have hread (w : H.E) : ⟪w,T w⟫_ℂ = ⟪U w,A.bounded (wave t) (U w)⟫_ℂ := by
    rw [hT,← U.inner_map_map w, U.apply_symm_apply]
  rwa [hread,hread] at h

end QG.Scalar.Fields
