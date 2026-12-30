import QG.Scalar.Scattering.Products.SingleOperator

/-! The pole residue error is quadratic in the two vacuum column errors. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition

/-- A real residue preserving bounded momentum multipliers has quadratic
error on a band whenever the original and transported columns are both
close to the injected single. -/
theorem residue_quadratic {c : Constants} {x : Realized c}
    (p : Packets x) (U : Unitary x.H x.H) (d : Amp → x.H.E) (z : Amp → Amp)
    (hz : ∀ g, Amplitude g → Amplitude (z g))
    (hl : ∀ g h, Amplitude g → Amplitude h → ∀ a : ℂ,
      z (a • g + h) =ᵐ[volume] a • z g + z h)
    (hm : ∀ g, Amplitude g → ∀ χ : Space3 → ℂ, IsBoundedBorel χ →
      z (fun k => χ k • g k) =ᵐ[volume] fun k => χ k • z g k)
    (hc : ∀ g h, Amplitude g → Amplitude h → g =ᵐ[volume] h → z g =ᵐ[volume] z h)
    (hr : ∀ g, Amplitude g → (pairAmp g (z g)).im = 0)
    (h0 : ∀ g, Amplitude g → x.F.number.P {1} (d g) = p.single g)
    (hp : ∀ g, Amplitude g → x.F.number.P {1} (U (d g)) = p.single (z g))
    {a b δ : ℝ} (hb : ∀ g, Amplitude g → inBand a b g →
      ‖d g - p.single g‖ ≤ δ * normAmp g ∧ ‖U (d g) - p.single g‖ ≤ δ * normAmp g) :
    ∀ g, Amplitude g → inBand a b g → normAmp (z g - g) ≤ δ^2 * normAmp g := by
  intro g hg hgBand
  let h := z g - g
  have hh : Amplitude h := amplitude_sub (hz g hg) hg
  have hhBand : inBand a b h := by
    let s := {k : Space3 | ‖k‖ ∈ Set.Icc a b}
    let χ := ind s
    let gχ : Amp := fun k => χ k • g k
    have hχ : IsBoundedBorel χ := indBB (measurable_norm measurableSet_Icc)
    have hgχ : Amplitude gχ :=
      ⟨fun i => bbTimes hχ (hg.1 i), hg.2.mono fun k hk => screen_smul (χ k) hk⟩
    have hcut : gχ =ᵐ[volume] g := by
      filter_upwards [hgBand] with k hk
      by_cases hs : k ∈ s
      · simp [gχ, χ, ind, hs]
      · have he := hk hs
        simp [gχ, he]
    have hm' := (hc gχ g hgχ hg hcut).symm.trans (hm g hg χ hχ)
    filter_upwards [hm', hgBand] with k hk hk' hout
    change z g k - g k = 0
    have hχzero : χ k = 0 := Set.indicator_of_notMem (show k ∉ s from hout) _
    rw [hk, hχzero, zero_smul, hk' hout, sub_zero]
  change normAmp h ≤ _
  by_cases hzero : normAmp h = 0
  · rw [hzero]
    exact mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  have hpos : 0 < normAmp h := (show 0 ≤ normAmp h from Real.sqrt_nonneg _).lt_of_ne' hzero
  have hSym : (pairAmp h (z g)).re = (pairAmp g (z h)).re := by
    let t := Complex.I • h + g
    have ht : Amplitude t := amplitude_add (amplitude_smul _ hh) hg
    have hzt : Amplitude (Complex.I • z h + z g) :=
      amplitude_add (amplitude_smul _ (hz h hh)) (hz g hg)
    have hzt' : p.single (z t) = Complex.I • p.single (z h) + p.single (z g) :=
      ((single_eq_iff p (hz t ht) hzt).mpr (hl h g hh hg Complex.I)).trans
        (single_linear p (hz h hh) (hz g hg) Complex.I)
    have ht' : p.single t = Complex.I • p.single h + p.single g := single_linear p hh hg _
    have him := hr t ht
    rw [← single_inner p ht (hz t ht), ht', hzt'] at him
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_I, single_inner p hh (hz h hh), single_inner p hh (hz g hg),
      single_inner p hg (hz h hh), single_inner p hg (hz g hg)] at him
    simp only [Complex.add_im, neg_mul, Complex.neg_im, Complex.I_mul_im,
      Complex.add_re, Complex.neg_re, Complex.I_mul_re, neg_neg] at him
    linarith only [him, hr g hg, hr h hh]
  let P := x.F.number.P {1}
  let r (f : Amp) := d f - p.single f
  let e (f : Amp) := U (d f) - p.single f
  have hSelf (v w : x.H.E) : ⟪v, P w⟫_ℂ = ⟪P v, w⟫_ℂ := by
    have he := ContinuousLinearMap.adjoint_inner_right P v w
    rw [(x.F.number.symm _ (measurableSet_singleton 1)).adjoint_eq] at he
    exact he
  have hFix (f : Amp) (hf : Amplitude f) : P (p.single f) = p.single f :=
    (single_range p _).mpr ⟨f, hf, rfl⟩
  have hRight (f : Amp) (hf : Amplitude f) (v : x.H.E) :
      ⟪p.single f, v⟫_ℂ = ⟪p.single f, P v⟫_ℂ := by rw [hSelf, hFix f hf]
  have hLeft (f : Amp) (hf : Amplitude f) (v : x.H.E) :
      ⟪v, p.single f⟫_ℂ = ⟪P v, p.single f⟫_ℂ := by rw [← hSelf, hFix f hf]
  have hPr (f : Amp) (hf : Amplitude f) : P (r f) = 0 := by
    change x.F.number.P {1} (d f - p.single f) = _
    rw [map_sub, h0 f hf]
    rw [hFix f hf]
    exact sub_self _
  have hPe (f : Amp) (hf : Amplitude f) : P (e f) = p.single (z f - f) := by
    change x.F.number.P {1} (U (d f) - p.single f) = _
    rw [map_sub, hp f hf, hFix f hf, single_sub p (hz f hf) hf]
  have hR₁ : ⟪p.single h, r g⟫_ℂ = 0 := by rw [hRight h hh, hPr g hg, inner_zero_right]
  have hR₂ : ⟪r h, p.single g⟫_ℂ = 0 := by rw [hLeft g hg, hPr h hh, inner_zero_left]
  have hE₁ : (⟪p.single h, e g⟫_ℂ).re = normAmp h ^ 2 := by
    rw [hRight h hh, hPe g hg]
    change (⟪p.single h, p.single h⟫_ℂ).re = _
    rw [single_inner p hh hh, pair_norm_sq hh]
    norm_cast
  have hE₂ : (⟪e h, p.single g⟫_ℂ).re = (⟪p.single h, e g⟫_ℂ).re := by
    have hRightDefect (f : Amp) (hf : Amplitude f) :
        (⟪p.single f, p.single (z g - g)⟫_ℂ).re = (pairAmp f (z g)).re - (pairAmp f g).re := by
      rw [single_sub p (hz g hg) hg, inner_sub_right, Complex.sub_re,
        single_inner p hf (hz g hg), single_inner p hf hg]
    rw [hLeft g hg, hRight h hh, hPe h hh, hPe g hg, hRightDefect h hh,
      single_sub p (hz h hh) hh, inner_sub_left, Complex.sub_re,
      single_inner p (hz h hh) hg, single_inner p hh hg, ← pair_conj g (z h), Complex.conj_re, hSym]
  have hde (f : Amp) : p.single f + e f = U (d f) := by dsimp only [e]; abel
  have hdr (f : Amp) : p.single f + r f = d f := by dsimp only [r]; abel
  have hEq : 2 * normAmp h ^ 2 = (⟪r h, r g⟫_ℂ).re - (⟪e h, e g⟫_ℂ).re := by
    have he : ⟪p.single h + e h, p.single g + e g⟫_ℂ =
        ⟪p.single h + r h, p.single g + r g⟫_ℂ := by
      simpa only [hde, hdr] using U.inner_map_map (d h) (d g)
    have hre := congrArg Complex.re he
    simp only [inner_add_left, inner_add_right, Complex.add_re, hR₁, hR₂,
      zero_add, add_zero, hE₂, hE₁] at hre
    linarith only [hre]
  obtain ⟨hgr, hge⟩ := hb g hg hgBand
  obtain ⟨hhr, hhe⟩ := hb h hh hhBand
  have hhr' : 0 ≤ δ * normAmp h := (norm_nonneg _).trans hhr
  have hrBound : (⟪r h, r g⟫_ℂ).re ≤ (δ * normAmp h) * (δ * normAmp g) :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
      ((norm_inner_le_norm _ _).trans (mul_le_mul hhr hgr (norm_nonneg _) hhr')))
  have heBound : -(⟪e h, e g⟫_ℂ).re ≤ (δ * normAmp h) * (δ * normAmp g) :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans
      ((norm_inner_le_norm _ _).trans (mul_le_mul hhe hge (norm_nonneg _) hhr')))
  apply (mul_le_mul_iff_right₀ hpos).mp
  nlinarith only [hEq, hrBound, heBound]

end QG.Scalar.Scattering
