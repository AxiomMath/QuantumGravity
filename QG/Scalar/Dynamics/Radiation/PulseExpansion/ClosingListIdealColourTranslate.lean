import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourTranslatePolynomial
import QG.Scalar.Fields.Operators.Ordinary

/-! Weyl translation and cancellation for the fixed uncompressed colour prefix. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering QG.Scalar.Fields
open private idealColourContact_selfAdjoint from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourSymbolBlocks

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {N : ℕ} {H : Hilbert}

/-- The coherent matrix of a graph action with its overlap divided out. -/
def IdealColourCoherentSymbol (S : Sectors H) {E : PartialOp H}
    (T : E.domain →ₗ[ℂ] H.E) (R : Op H) : Prop :=
  ∀ {a b : Amp}, Amplitude a → Amplitude b → ∀ hb : S.expVec b ∈ E.domain,
    ⟪S.expVec a, T ⟨S.expVec b, hb⟩⟫_ℂ / ⟪S.expVec a, S.expVec b⟫_ℂ =
      idealColourSymbol S R a b

/-- The fixed-prefix graph limit uses the sum of the original physically
projected zero-spectator contact operators. -/
theorem idealColourUncut_prefix_coherentSymbol
    (P : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (V : ℕ → ℕ → Op H)
    (hV : ∀ k n : ℕ, let d := (2*w.C₁+1)*((k : ℝ)+1)
      IdealColourCutRow P R ρ w S d n (idealColourCutReferenceCap w d n)
        (idealColourCutReferenceProfile w d n) (V k n)) (i : Fin 2) (M : ℕ)
    (T : (((S.fock c.hbar).energy).power 253).domain →ₗ[ℂ] H.E)
    (hT : ∀ v : (((S.fock c.hbar).energy).power 253).domain,
      Tendsto (fun k => idealColourCutReferencePrefix w S V i M k (v : H.E)) atTop (𝓝 (T v))) :
    ∃ B : ℕ → Op H,
      (∀ n (x y : H.E), ⟪x, B n y⟫_ℂ = (Real.sqrt (idealColourCutRadius w n) : ℂ) *
        (idealColourContact P R ρ w S 0 n x y + conj (idealColourContact P R ρ w S 0 n y x))) ∧
      let L := ∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M, wickVertexDyadic_physicalSymmetry S (B n)
      IsSelfAdjoint L ∧ IdealColourCoherentSymbol S T L := by
  obtain ⟨B, hB, hSym⟩ := idealColourUncut_prefix_symbol P R hρ hρ₀ hρ₁ w S V hV i M T hT
  refine ⟨B, hB, ?_, ?_⟩
  · apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro u v
    change ⟪(∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M,
      wickVertexDyadic_physicalSymmetry S (B n)) u, v⟫_ℂ =
      ⟪u, (∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M,
        wickVertexDyadic_physicalSymmetry S (B n)) v⟫_ℂ
    simp only [sum_apply, sum_inner, inner_sum]
    apply Finset.sum_congr rfl
    intro n _
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (wickVertexDyadic_physicalSymmetry_selfAdjoint S _
        (idealColourContact_selfAdjoint _ _ _ (hB n))) u v
  · intro a b ha hb hd
    simpa only [idealColourSymbol, sum_apply, inner_sum, Finset.sum_add_distrib] using hSym ha hb hd

/-- Hermiticity supplies the real scalar removed by the moving frame. -/
theorem idealColourSymbol_self_real (S : Sectors H) {R : Op H} (hR : IsSelfAdjoint R) (X : Amp) :
    ((idealColourSymbol S R X X).re : ℂ) = idealColourSymbol S R X X := by
  let u := datedGapPower S 1 X
  let p := datedGapPower S 2 X
  have h : conj ⟪p, R u⟫_ℂ = ⟪u, R p⟫_ℂ := by
    rw [inner_conj_symm]
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hR u p
  change ((⟪p, R u⟫_ℂ + ⟪u, R p⟫_ℂ).re : ℂ) = ⟪p, R u⟫_ℂ + ⟪u, R p⟫_ℂ
  rw [← h]
  exact Complex.ext (by simp only [Complex.ofReal_re])
    (by simp only [Complex.ofReal_im, Complex.add_im, Complex.conj_im, add_neg_cancel])

private theorem idealColour_overlap_ne (S : Sectors H) {a b : Amp} (ha : Amplitude a)
    (hb : Amplitude b) : ⟪S.expVec a, S.expVec b⟫_ℂ ≠ 0 := by
  rw [S.coherent_pair ha hb]
  exact Complex.exp_ne_zero _

private theorem idealColourSymbol_conjugate (S : Sectors H) {E : PartialOp H}
    {T : E.domain →ₗ[ℂ] H.E} {R : Op H} (hSymbol : IdealColourCoherentSymbol S T R)
    {X a b : Amp} (hX : Amplitude X) (ha : Amplitude a) (hb : Amplitude b)
    (hw : S.displacement X (S.expVec b) ∈ E.domain) :
    ⟪S.expVec a, (S.displacement X).symm (T ⟨S.displacement X (S.expVec b), hw⟩)⟫_ℂ =
      idealColourSymbol S R (a + X) (b + X) * ⟪S.expVec a, S.expVec b⟫_ℂ := by
  let D := S.displacement X
  let z (g : Amp) := shiftCoeff X g
  have hz : z b ≠ 0 := Complex.exp_ne_zero _
  have hD (f : Amp) (hf : Amplitude f) : D (S.expVec f) = z f • S.expVec (f + X) := by
    simpa only [D, z, add_comm X f] using S.ordinary hX hf
  have hShift : S.expVec (b + X) ∈ E.domain := by
    have h := E.domain.smul_mem (z b)⁻¹ hw
    change (z b)⁻¹ • D (S.expVec b) ∈ E.domain at h
    rwa [hD b hb, smul_smul, inv_mul_cancel₀ hz, one_smul] at h
  have hKet : (⟨D (S.expVec b), hw⟩ : E.domain) = z b • (⟨S.expVec (b + X), hShift⟩ : E.domain) :=
    Subtype.ext (hD b hb)
  have hOverlap : (conj (z a) * z b) * ⟪S.expVec (a + X), S.expVec (b + X)⟫_ℂ =
      ⟪S.expVec a, S.expVec b⟫_ℂ := by
    have h := D.inner_map_map (S.expVec a) (S.expVec b)
    rwa [hD a ha, hD b hb, inner_smul_left, inner_smul_right, ← mul_assoc] at h
  have hMat := (div_eq_iff (idealColour_overlap_ne S (amplitude_add ha hX) (amplitude_add hb hX))).mp
    (hSymbol (amplitude_add ha hX) (amplitude_add hb hX) hShift)
  change ⟪S.expVec a, D.symm (T ⟨D (S.expVec b), hw⟩)⟫_ℂ = _
  rw [← D.inner_map_map, D.apply_symm_apply, hD a ha, hKet, map_smul,
    inner_smul_left, inner_smul_right, hMat, ← hOverlap]
  ring

/-- Exact overlap-normalized commutator of the uncut graph action with a
Weyl displacement. Both prepared vectors use the original coherent overlap. -/
theorem idealColourSymbol_displacement (S : Sectors H) {E : PartialOp H}
    {T : E.domain →ₗ[ℂ] H.E} {R : Op H} (hSymbol : IdealColourCoherentSymbol S T R)
    {X a b : Amp} (hX : Amplitude X) (ha : Amplitude a) (hb : Amplitude b)
    (hv : S.expVec b ∈ E.domain) (hw : S.displacement X (S.expVec b) ∈ E.domain) :
    ⟪S.expVec a, (S.displacement X).symm (T ⟨S.displacement X (S.expVec b), hw⟩) -
        T ⟨S.expVec b, hv⟩⟫_ℂ / ⟪S.expVec a, S.expVec b⟫_ℂ =
      idealColourSymbol S R X X + idealColourLinearSymbol S R X a b +
        idealColourQuadraticSymbol S R X a b := by
  rw [inner_sub_right, ← div_sub_div_same, idealColourSymbol_conjugate S hSymbol hX ha hb hw,
    mul_div_cancel_right₀ _ (idealColour_overlap_ne S ha hb), hSymbol ha hb hv]
  exact idealColourSymbol_translate S R hX ha hb

/-- The linear symbol of the Stone graph after multiplying by the inverse
of the signed colour time scale. -/
def idealColourStoneSymbol (c : Constants) (g a b : Amp) : ℂ :=
  (((-1 / c.hbar : ℝ)⁻¹ : ℝ) : ℂ) * (-Complex.I) * (pairAmp a g - pairAmp g b)

/-- Weyl differentiation identifies the ordinary Stone graph on the same
off-diagonal exponential probes. The sign uses `dD/dt = i A`. -/
theorem idealColourStone_symbol (S : Sectors H) (c : Constants)
    {g a b : Amp} (hg : Amplitude g) (ha : Amplitude a) (hb : Amplitude b)
    {A : Spectrum H} (hA : Stone A (fun t => S.displacement (t • g)))
    {y : H.E} (hy : Graph A.operator (S.expVec b) y) :
    ⟪S.expVec a, (-1 / c.hbar : ℝ)⁻¹ • y⟫_ℂ / ⟪S.expVec a, S.expVec b⟫_ℂ =
      idealColourStoneSymbol c g a b := by
  have hStrong := (hA.2 _ _).mpr hy
  have hTest := ((innerSL ℂ (S.expVec a)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hStrong
  change HasDerivAt (fun t => ⟪S.expVec a, S.displacement (t • g) (S.expVec b)⟫_ℂ)
    ⟪S.expVec a, Complex.I • y⟫_ℂ 0 at hTest
  simp only [inner_smul_right] at hTest
  have hEq := hTest.unique (S.displacement_derivative hg hb ha)
  have hMat : ⟪S.expVec a, y⟫_ℂ =
      (-Complex.I) * (pairAmp a g - pairAmp g b) * Complex.exp (pairAmp a b) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    rw [hEq]
    linear_combination (pairAmp a g - pairAmp g b) * Complex.exp (pairAmp a b) * Complex.I_sq
  rw [S.coherent_pair ha hb, ← Complex.coe_smul, inner_smul_right, hMat,
    ← mul_assoc, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  unfold idealColourStoneSymbol
  ring

/-- The scalar and the signed ordinary Stone column cancel exactly when
their symbols are the constant and linear coefficients of the translation.
The vector under the matrix element is the comoving form of the residual
used in `PulseWickShift`. -/
theorem idealColourSymbol_cancel (S : Sectors H) (c : Constants) {E : PartialOp H}
    {T : E.domain →ₗ[ℂ] H.E} {R : Op H} (hSymbol : IdealColourCoherentSymbol S T R)
    {X a b g : Amp} (hX : Amplitude X) (ha : Amplitude a) (hb : Amplitude b) (hg : Amplitude g)
    (hv : S.expVec b ∈ E.domain) (hw : S.displacement X (S.expVec b) ∈ E.domain)
    {A : Spectrum H} (hA : Stone A (fun t => S.displacement (t • g)))
    {y : H.E} (hy : Graph A.operator (S.expVec b) y)
    {r : ℝ} (hScalar : (r : ℂ) = idealColourSymbol S R X X)
    (hLinear : idealColourLinearSymbol S R X a b = idealColourStoneSymbol c g a b) :
    let D := S.displacement X
    let v := S.expVec b
    let κ : ℝ := -1 / c.hbar
    ⟪S.expVec a, D.symm (T ⟨D v, hw⟩ - D (T ⟨v, hv⟩) -
      D (κ⁻¹ • y + r • v))⟫_ℂ / ⟪S.expVec a, v⟫_ℂ =
      idealColourQuadraticSymbol S R X a b := by
  intro D v κ
  have hR : ⟪S.expVec a, r • v⟫_ℂ / ⟪S.expVec a, v⟫_ℂ = (r : ℂ) := by
    rw [← Complex.coe_smul, inner_smul_right, mul_div_cancel_right₀ _ (idealColour_overlap_ne S ha hb)]
  simp only [map_sub, D.symm_apply_apply, inner_sub_right, inner_add_right, ← div_sub_div_same,
    add_div]
  change (⟪S.expVec a, (S.displacement X).symm (T ⟨D v, hw⟩)⟫_ℂ /
    ⟪S.expVec a, v⟫_ℂ - ⟪S.expVec a, T ⟨v, hv⟩⟫_ℂ / ⟪S.expVec a, v⟫_ℂ) -
      (⟪S.expVec a, (-1 / c.hbar : ℝ)⁻¹ • y⟫_ℂ / ⟪S.expVec a, v⟫_ℂ +
        ⟪S.expVec a, r • v⟫_ℂ / ⟪S.expVec a, v⟫_ℂ) = _
  rw [div_sub_div_same, ← inner_sub_right, idealColourSymbol_displacement S hSymbol hX ha hb hv hw,
    idealColourStone_symbol S c hg ha hb hA hy, hR, hScalar, hLinear]
  ring

end QG.Scalar.Dynamics.Radiation
