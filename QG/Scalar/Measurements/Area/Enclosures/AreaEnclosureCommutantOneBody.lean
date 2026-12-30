import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTomitaSpectrum
import QG.Spectral.Compact

/-! The complementary one-particle Tomita graph and its positive weights. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Recognition QG.Spectral
open scoped ClosedSubmodule ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory.Enlargement

open private graphReal graphImag mem_tomitaGraph_iff
  from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureStandardSum
open private anti_inner from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTomitaSpectrum

/-- The real symplectic complement is exactly the antiadjoint Tomita graph. -/
theorem complementary_tomitaGraph_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S : ClosedSubmodule ℝ E) (w b : E) :
    (w, b) ∈ tomitaGraph S.symplComp.toSubmodule ↔
      ∀ v a : E, (v, a) ∈ tomitaGraph S.toSubmodule → ⟪a, w⟫_ℂ = ⟪b, v⟫_ℂ := by
  constructor
  · rintro ⟨f, hf, g, hg, rfl, rfl⟩ _ _ ⟨u, hu, v, hv, rfl, rfl⟩
    have hSwap {x y : E} (hx : x ∈ S) (hy : y ∈ S.symplComp) :
        ⟪x, y⟫_ℂ = ⟪y, x⟫_ℂ := by
      have him := ClosedSubmodule.mem_symplComp_iff.mp hy x hx
      calc
        _ = conj ⟪x, y⟫_ℂ :=
          Complex.ext (Complex.conj_re _).symm (by rw [Complex.conj_im, him, neg_zero])
        _ = _ := inner_conj_symm y x
    simp only [inner_sub_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_I, hSwap hu hf, hSwap hu hg, hSwap hv hf, hSwap hv hg]
    ring
  · intro h
    rw [mem_tomitaGraph_iff]
    constructor
    · apply ClosedSubmodule.mem_symplComp_iff.mpr
      intro v hv
      have hPair := h v v ⟨v,hv,0,S.zero_mem,by simp,by simp⟩
      rw [← inner_conj_symm b v] at hPair
      have hIm := congrArg Complex.im hPair
      rw [Complex.conj_im] at hIm
      change (⟪v, (2 : ℂ)⁻¹ • (w + b)⟫_ℂ).im = 0
      rw [inner_smul_right, inner_add_right, show (2 : ℂ)⁻¹ = (↑(2⁻¹ : ℝ) : ℂ) by norm_num,
        Complex.im_ofReal_mul, Complex.add_im, hIm, neg_add_cancel, mul_zero]
    · apply ClosedSubmodule.mem_symplComp_iff.mpr
      intro v hv
      have hPair := h v v ⟨v,hv,0,S.zero_mem,by simp,by simp⟩
      rw [← inner_conj_symm b v] at hPair
      have hRe := congrArg Complex.re hPair
      rw [Complex.conj_re] at hRe
      change (⟪v, (-Complex.I / 2) • (w - b)⟫_ℂ).im = 0
      rw [inner_smul_right, inner_sub_right, Complex.mul_im, Complex.sub_re, hRe, sub_self,
        mul_zero, add_zero, show (-Complex.I / 2).re = 0 by norm_num [Complex.div_re],
        zero_mul]

/-- The one-particle exponential multiplier with the displayed real slope. -/
def enclosureExpSymbol (p : ℝ) (k : ℝ) : ℂ := Real.exp (p * k)

theorem enclosureExpSymbol_measurable (p : ℝ) : Measurable (enclosureExpSymbol p) := by
  unfold enclosureExpSymbol
  fun_prop

private theorem enclosureExpSymbol_mul (p q : ℝ) :
    enclosureExpSymbol p * enclosureExpSymbol q = enclosureExpSymbol (p + q) := by
  ext k
  change ((Real.exp (p * k) : ℝ) : ℂ) * (Real.exp (q * k) : ℂ) = (Real.exp ((p + q) * k) : ℂ)
  rw [← Complex.ofReal_mul, ← Real.exp_add, add_mul]

private theorem enclosureExpSymbol_zero : enclosureExpSymbol 0 = 1 := by
  ext k
  simp [enclosureExpSymbol]

private theorem enclosureExp_selfAdjoint {H : Hilbert} (KR : Spectrum H) (p : ℝ) :
    IsSelfAdjoint (KR.mult (enclosureExpSymbol p)) :=
  KR.real _ (by fun_prop)

private theorem enclosureExp_reverse {H : Hilbert} (KR : Spectrum H) (p : ℝ) (v w : H.E) :
    Graph (KR.mult (enclosureExpSymbol p)) v w ↔
      Graph (KR.mult (enclosureExpSymbol (-p))) w v := by
  have step (r : ℝ) (x y : H.E) (h : Graph (KR.mult (enclosureExpSymbol r)) x y) :
      Graph (KR.mult (enclosureExpSymbol (-r))) y x := by
    apply (graphProduct (enclosureExpSymbol_measurable _) (enclosureExpSymbol_measurable _) h).mpr
    rw [enclosureExpSymbol_mul, neg_add_cancel, enclosureExpSymbol_zero]
    exact graphOne KR x
  exact ⟨step p v w, fun h => by simpa only [neg_neg] using step (-p) w v h⟩

/-- A polar graph for the enlarged space gives the exact inverse
half-power graph of its symplectic complement. -/
theorem complementary_tomita_polar {H : Hilbert}
    (S : ClosedSubmodule ℝ H.E) (KR : Spectrum H) (J : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E)
    (hPolar : ∀ v a : H.E, (v, a) ∈ tomitaGraph S.toSubmodule ↔
      Graph (KR.mult (enclosureExpSymbol (-(1 / 2)))) v (J.symm a)) (w b : H.E) :
    (w, b) ∈ tomitaGraph S.symplComp.toSubmodule ↔
      Graph (KR.mult (enclosureExpSymbol (1 / 2))) w (J.symm b) := by
  rw [enclosureExp_reverse KR (1 / 2) w (J.symm b)]
  -- Test the reversed half-power graph using self-adjointness.
  have hTest :
      (∀ v a : H.E, (v,a) ∈ tomitaGraph S.toSubmodule → ⟪a,w⟫_ℂ = ⟪b,v⟫_ℂ) ↔
      (∀ u r : H.E, Graph (KR.mult (enclosureExpSymbol (-(1 / 2)))) u r →
        ⟪w,u⟫_ℂ = ⟪J.symm b,r⟫_ℂ) := by
    have hInner (r : H.E) : ⟪b,J r⟫_ℂ = ⟪r,J.symm b⟫_ℂ := by
      have he := anti_inner J (J.symm b) r
      rw [J.apply_symm_apply, inner_conj_symm] at he
      exact he
    constructor
    · intro h u r hr
      have hu : (u,J r) ∈ tomitaGraph S.toSubmodule :=
        (hPolar u (J r)).2 (by simpa only [J.symm_apply_apply] using hr)
      have he := h (J r) u (tomitaGraph_involution hu)
      rw [hInner] at he
      simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) he
    · intro h v a hva
      have hr := (hPolar a v).1 (tomitaGraph_involution hva)
      have he := h a (J.symm v) hr
      have he' : ⟪a,w⟫_ℂ = ⟪J.symm v,J.symm b⟫_ℂ := by
        simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) he
      rwa [← hInner, J.apply_symm_apply] at he'
  exact (complementary_tomitaGraph_iff S w b).trans
    (hTest.trans (selfAdjointGraph (enclosureExp_selfAdjoint KR (-(1 / 2))) _ _).symm)

private theorem expQuarter_graph_of_half {H : Hilbert} (KR : Spectrum H) {v r : H.E}
    (h : Graph (KR.mult (enclosureExpSymbol (1 / 2))) v r) :
    ∃ q : H.E, Graph (KR.mult (enclosureExpSymbol (1 / 4))) v q ∧
      Graph (KR.mult (enclosureExpSymbol (1 / 4))) q r := by
  have hv : v ∈ (KR.mult (enclosureExpSymbol (1 / 4))).domain := by
    rw [KR.domain _ (enclosureExpSymbol_measurable _)]
    let := KR.finite v
    apply ((integrable_const (1 : ℝ)).add
      ((KR.domain _ (enclosureExpSymbol_measurable _ ) v).mp h.choose)).mono'
    · exact (enclosureExpSymbol_measurable _).norm.pow_const 2 |>.aestronglyMeasurable
    · apply ae_of_all
      intro k
      simp only [enclosureExpSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      rw [pow_two (Real.exp ((1 / 4 : ℝ) * k)), ← Real.exp_add]
      rw [show (1 / 4 : ℝ) * k + (1 / 4 : ℝ) * k = (1 / 2 : ℝ) * k by ring]
      change ‖Real.exp ((1 / 2 : ℝ) * k)‖ ≤ 1 + Real.exp ((1 / 2 : ℝ) * k) ^ 2
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      by_cases hk : 0 ≤ k
      · have he : Real.exp ((1 / 2 : ℝ) * k) ≤ Real.exp ((1 / 2 : ℝ) * k) ^ 2 := by
          have hOne := Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) hk :
            0 ≤ (1 / 2 : ℝ) * k)
          nlinarith only [hOne, mul_nonneg (sub_nonneg.mpr hOne) (Real.exp_nonneg ((1 / 2 : ℝ) * k))]
        linarith
      · have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
          (le_of_not_ge hk) : (1 / 2 : ℝ) * k ≤ 0)
        linarith only [he, sq_nonneg (Real.exp ((1 / 2 : ℝ) * k))]
  obtain ⟨q,hq⟩ := graphExists.mp hv
  refine ⟨q, hq, (graphProduct (enclosureExpSymbol_measurable _) (enclosureExpSymbol_measurable _) hq).mpr ?_⟩
  rwa [enclosureExpSymbol_mul, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num]

/-- Polarized positive fourth-root form on the maximal half-power graph. -/
theorem expQuarter_pair_of_half {H : Hilbert} (KR : Spectrum H) {v w q r s : H.E}
    (hv : Graph (KR.mult (enclosureExpSymbol (1 / 4))) v q)
    (hw : Graph (KR.mult (enclosureExpSymbol (1 / 4))) w r)
    (hHalf : Graph (KR.mult (enclosureExpSymbol (1 / 2))) w s) :
    ⟪q,r⟫_ℂ = ⟪v,s⟫_ℂ := by
  obtain ⟨r', hr', hs⟩ := expQuarter_graph_of_half KR hHalf
  rw [graphUnique hw hr']
  exact symmetricPair (symmetricOfSelfAdjoint (enclosureExp_selfAdjoint KR (1 / 4))) hv hs

/-- The quarter weights of the two Tomita coordinates have conjugate
Gram matrices. This is the left-leg identity for coherent contractions. -/
theorem complementary_tomita_quarter_pair {H : Hilbert}
    (S : ClosedSubmodule ℝ H.E) (KR : Spectrum H) (J : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E)
    (hPolar : ∀ v a : H.E, (v, a) ∈ tomitaGraph S.toSubmodule ↔
      Graph (KR.mult (enclosureExpSymbol (-(1 / 2)))) v (J.symm a))
    (hJ : Function.Involutive J)
    {v a w b v' a' w' b' : H.E}
    (hv : (v, a) ∈ tomitaGraph S.symplComp.toSubmodule)
    (hw : (w, b) ∈ tomitaGraph S.symplComp.toSubmodule)
    (hv' : Graph (KR.mult (enclosureExpSymbol (1 / 4))) v v')
    (ha' : Graph (KR.mult (enclosureExpSymbol (1 / 4))) a a')
    (hw' : Graph (KR.mult (enclosureExpSymbol (1 / 4))) w w')
    (hb' : Graph (KR.mult (enclosureExpSymbol (1 / 4))) b b') :
    ⟪a',b'⟫_ℂ = conj ⟪v',w'⟫_ℂ := by
  have hHalfW := (complementary_tomita_polar S KR J hPolar w b).1 hw
  have hHalfB := (complementary_tomita_polar S KR J hPolar b w).1 (tomitaGraph_involution hw)
  have hSymm (z : H.E) : J.symm z = J z := J.injective
    ((J.apply_symm_apply z).trans (hJ z).symm)
  calc
    _ = ⟪a,J.symm w⟫_ℂ := expQuarter_pair_of_half KR ha' hb' hHalfB
    _ = conj ⟪J.symm a,w⟫_ℂ := by rw [hSymm w, ← anti_inner J, J.apply_symm_apply]
    _ = conj ⟪v,J.symm b⟫_ℂ := congrArg (starRingEnd ℂ) (symmetricPair
      (symmetricOfSelfAdjoint (enclosureExp_selfAdjoint KR (1 / 2)))
      ((complementary_tomita_polar S KR J hPolar v a).1 hv) hHalfW)
    _ = _ := congrArg (starRingEnd ℂ) (expQuarter_pair_of_half KR hv' hw' hHalfW).symm

end QG.Scalar.Laboratory.Enlargement
