import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexShellFrame
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexShellTransfer
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexShellNormalization

/-! Finite assembly of the actual cut shell and its original framed contact. -/

noncomputable section

open Set MeasureTheory
open scoped Classical ContDiff InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition

open private wickShellSeriesAverage wickShellSeriesAverage_apply
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSeries

/-- Every cube triple carries its three frame and three Cartesian labels. -/
abbrev WickVertexShellIndex {N : ℕ} (I : Finset (WickVertexShellCell N)) :=
  (Fin 3 → I) × (Fin 3 → Option Bool) × (Fin 3 → Component)

/-- The common operator-norm price of the scaled ordered cube, with the
coefficient majorant and the two original outer mode suprema separated. -/
def wickVertexShellCubePrice (s : ℝ) (m cap : ℕ) (A Mf Mg : ℝ) : ℝ :=
  (s * Real.sqrt s) * (∫ t, ‖wickVertexPlateauWindow t‖)^2 *
    (2 * |s⁻¹| * A * (Real.sqrt ((cap : ℝ)+1) * ((m : ℝ)+2) *
      ((Fintype.card (Spins 1) : ℝ) * |Mf| * |Mg|))) *
      (∑' n : Fin 9 → ℕ, ∏ j, relativeEntry_wickShellCosineWeight (n j))

private def wickVertexShellAverage {H : Hilbert} (S : Sectors H)
    (ħ wE wSq : ℝ) : Op H →L[ℂ] Op H :=
  (wickShellSeriesAverage ((relativeEntry_countSquareEnergy ħ).spectral S) wSq
    wickVertexPlateauWindow_integrable).comp
    (wickShellSeriesAverage (S.fock ħ).energy wE wickVertexPlateauWindow_integrable)

private theorem wickVertexShellAverage_apply {H : Hilbert} (S : Sectors H)
    (ħ wE wSq : ℝ) (T : Op H) :
    wickVertexShellAverage S ħ wE wSq T = relativeEntry_countOrderedAverages
      (S.fock ħ).energy ((relativeEntry_countSquareEnergy ħ).spectral S) wE wSq T
      wickVertexPlateauWindow_integrable := by
  unfold wickVertexShellAverage relativeEntry_countOrderedAverages
  rw [ContinuousLinearMap.comp_apply, wickShellSeriesAverage_apply, wickShellSeriesAverage_apply]

/-- On the physical finite cover, assemble the original profile in each
normalized translated mode. The correction vanishes on the common low
band projections, and all cube costs appear with the original `s⁻¹`
unit-frequency price and translation normalization. -/
theorem wickVertexPhysicalShell_assembled {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    (hCover : ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell s ℓ →
      ∃! t, t ∈ I ∧ k ∈ t.region)
    {H : Hilbert} (S : Sectors H) (m cap : ℕ) (F : ℕ → ℝ)
    (hF : ∀ a, |F a| ≤ 1) (hCap : ∀ a, cap < a → F a = 0)
    (threshold : ℝ) (hOne : ∀ a : ℕ, (a : ℝ) < threshold → F a = 1)
    {C₁ C₂ : ℝ} (hC₁ : 2 * c.hbar ≤ C₁) (hC₂ : 2 * c.hbar^2 ≤ C₂) :
    let τ := WickVertexShellIndex I
    let d (t : τ) (j : Fin 3) := (t.1 j).val.1
    let i (t : τ) (j : Fin 3) := (t.1 j).val.2
    let b (t : τ) := t.2.1
    let a (t : τ) := t.2.2
    let G (t : τ) := wickVertexPlateauPhysicalSymbol c (a t 0) (a t 1) (a t 2) R ρ ℓ s (d t) (i t)
      (wickVertexShellFrameMultiplier C (i t) (b t) (a t))
    let w (t : τ) := wickVertexCubeWidths (fun j => (2 : ℝ)^d t j * (1 / (N : ℝ)))
    let l (t : τ) := wickVertexCubeCoefficientLabels (d t) (i t) (b t)
    let coeff (t : τ) := relativeEntry_wickShell_normalizedCoeff (w t) (G t)
    let ann := {k : Space3 | ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s)}
    let ha : MeasurableSet ann := measurableSet_Icc.preimage continuous_norm.measurable
    let Q := ((relativeEntry_countBandNumber ann ha).spectral S).P (Iio (threshold + 1))
    let E := (S.fock c.hbar).energy
    let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral S
    let e := c.hbar / (24*s*ℓ)
    let avg (T : Op H) := relativeEntry_countOrderedAverages E Sq (C₁/s) (C₂/s^2) T
      wickVertexPlateauWindow_integrable
    let scale : ℂ := ((s * Real.sqrt s : ℝ) : ℂ)
    ∃ B : τ → (Fin 9 → ℕ) → Op H, ∃ U : τ → Op H, ∃ A Mf Mg : τ → ℝ,
      (∀ t, 0 ≤ A t) ∧
      (∀ t n, ‖coeff t n‖ ≤ A t * ∏ j, relativeEntry_wickShellCosineWeight (n j)) ∧
      (∀ t n u v, ⟪u, B t n v⟫_ℂ = wickVertexCubeTranslatedForm C (l t n) S c.hbar m cap F u v) ∧
      (∀ t u v, ⟪u, U t v⟫_ℂ = ∫ p, wickVertexCubeSymbolKernel C (d t) (i t) (b t) (G t)
        (S.wave (2+m) u) (S.wave (1+m) v) p ∂relativeEntry_wickShellMeasure m) ∧
      let row (t : τ) (n : Fin 9 → ℕ) := (((s⁻¹ : ℝ) : ℂ) * coeff t n) • B t n +
        ((((s⁻¹ : ℝ) : ℂ) * coeff t n) • B t n).adjoint
      let T (t : τ) := ((s⁻¹ : ℝ) : ℂ) • U t + (((s⁻¹ : ℝ) : ℂ) • U t).adjoint
      let M := avg (scale • (∑ t, ∑' n, row t n))
      let L := scale • (∑ t, T t)
      let D := M - L
      (∀ t, HasSum (fun n => scale • avg (row t n)) (scale • avg (∑' n, row t n))) ∧
      ‖M‖ ≤ ∑ t, wickVertexShellCubePrice s m cap (A t) (Mf t) (Mg t) ∧
      D.comp Q = 0 ∧ Q.comp D = 0 ∧
      D.comp (E.P (Iio (e * (threshold + 1)))) = 0 ∧
      D.comp (Sq.P (Iio (e^2 * (threshold + 1)))) = 0 ∧
      (∀ {p q : Set ℝ}, MeasurableSet p → MeasurableSet q →
        (∀ x ∈ p, ∀ y ∈ q, 2*(C₁/s) ≤ |x-y|) → (E.P p).comp (M.comp (E.P q)) = 0) ∧
      (∀ {p q : Set ℝ}, MeasurableSet p → MeasurableSet q →
        (∀ x ∈ p, ∀ y ∈ q, 2*(C₂/s^2) ≤ |x-y|) → (Sq.P p).comp (M.comp (Sq.P q)) = 0) ∧
      (∀ᵐ p ∂relativeEntry_wickShellMeasure m,
        (∀ j, wickVertexMomenta (wickVertexContactMomenta p) j ∈ wickVertexPhysicalShell s ℓ) →
        ∃! z : Fin 3 → I, ∀ j, wickVertexMomenta (wickVertexContactMomenta p) j ∈ (z j).val.region) := by
  intro τ d i b a G w l coeff ann ha Q E Sq e avg scale
  obtain ⟨J, hJ, hJets⟩ := wickVertexShellFrameMultiplier_jets C
  have hMeet (t : τ) (j : Fin 3) := hI (t.1 j).val (t.1 j).property
  have hPa (t : τ) := wickVertexShellFrameMultiplier_smooth C (i t) (b t) (a t)
  have hMajor (t : τ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ n,
      ‖coeff t n‖ ≤ A * ∏ j, relativeEntry_wickShellCosineWeight (n j) := by
    have hW : 0 ≤ (1 / (N : ℝ)) := by positivity
    obtain ⟨C', hC', hBound⟩ := wickVertexPlateauPhysicalCoeff_bound C.positive c
      (a t 0) (a t 1) (a t 2) R hρ hρ₀ hρ₁ hW
    have hWidth (j : Fin 3) : s * ((2 : ℝ)^d t j * (1 / (N : ℝ))) ≤ 1 / (N : ℝ) := by
      obtain ⟨k, hk, hNorm⟩ := hMeet t j
      exact wickVertexPlateauPhysical_width C.positive hs (d t j) (i t j) hk hNorm.2
    refine ⟨C' * J * ℓ^111 * (∏ j, Real.sqrt (w t j)), by positivity, ?_⟩
    intro n
    exact hBound hℓ hs (d t) (i t) hWidth (zero_le_one.trans hJ) (hPa t)
      (a := 0) (by simpa using hJets (i t) (b t) (a t)) n
  choose A hA hCoeff using hMajor
  have hC (t : τ) := wickVertexPlateauPhysicalSeries_lowBand C c (a t 0) (a t 1) (a t 2)
    R hρ hρ₀ hρ₁ hℓ hs (d t) (i t) (hMeet t) (b t)
    (wickVertexShellFrameMultiplier C (i t) (b t) (a t)) (hPa t).continuous
    S m cap F hF hCap threshold hOne hC₁ hC₂ (hA t) (hCoeff t)
  choose B U hB hU hCut using hC
  let row (t : τ) (n : Fin 9 → ℕ) := (((s⁻¹ : ℝ) : ℂ) * coeff t n) • B t n +
    ((((s⁻¹ : ℝ) : ℂ) * coeff t n) • B t n).adjoint
  let T (t : τ) := ((s⁻¹ : ℝ) : ℂ) • U t + (((s⁻¹ : ℝ) : ℂ) • U t).adjoint
  have hPrice (t : τ) : ∃ Mf Mg : ℝ, ‖scale • avg (∑' n, row t n)‖ ≤
      wickVertexShellCubePrice s m cap (A t) Mf Mg := by
    obtain ⟨Mf, Mg, _, _, _, _, B', _, hB', _, hNorm⟩ := wickVertexCubeOrdered C (d t) (i t)
      (b t) S c.quantum.ne' m cap F hF (C₁/s) (C₂/s^2) wickVertexPlateauWindow_integrable s⁻¹
      (G t) (hA t) (hCoeff t)
    have hEq : B' = B t := by
      funext n
      ext v
      apply ext_inner_left ℂ
      intro u
      exact (hB' n u v).trans (hB t n u v).symm
    subst B'
    refine ⟨Mf, Mg, ?_⟩
    have hScaled : ‖scale‖ = s*Real.sqrt s := by
      exact Complex.norm_of_nonneg (by positivity)
    rw [norm_smul, hScaled, wickVertexShellCubePrice]
    exact (mul_le_mul_of_nonneg_left hNorm (by positivity : 0 ≤ s * Real.sqrt s)).trans_eq (by ring)
  choose Mf Mg hPrice using hPrice
  refine ⟨B, U, A, Mf, Mg, hA, hCoeff, hB, hU, ?_⟩
  let AA := wickVertexShellAverage S c.hbar (C₁/s) (C₂/s^2)
  have hAA (D : Op H) : AA D = avg D := wickVertexShellAverage_apply S _ _ _ D
  have hM : avg (scale • (∑ t, ∑' n, row t n)) = ∑ t, scale • avg (∑' n, row t n) := by
    simp_rw [← hAA, map_smul, map_sum, Finset.smul_sum]
  have hD : avg (scale • (∑ t, ∑' n, row t n)) - scale • (∑ t, T t) =
      ∑ t, scale • (avg (∑' n, row t n) - T t) := by
    rw [hM, Finset.smul_sum, ← Finset.sum_sub_distrib]
    simp only [smul_sub]
  have hR (Y : Op H) (hY : ∀ t, (avg (∑' n, row t n) - T t).comp Y = 0) :
      (avg (scale • (∑ t, ∑' n, row t n)) - scale • (∑ t, T t)).comp Y = 0 := by
    rw [hD]
    let comp := (ContinuousLinearMap.compL ℂ H.E H.E H.E).flip Y
    change comp (∑ t, scale • (avg (∑' n, row t n) - T t)) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun t _ => by
      change (scale • (avg (∑' n, row t n) - T t)).comp Y = 0
      rw [ContinuousLinearMap.smul_comp, hY t, smul_zero]
  have hL : Q.comp (avg (scale • (∑ t, ∑' n, row t n)) - scale • (∑ t, T t)) = 0 := by
    have h (t : τ) : Q.comp (avg (∑' n, row t n) - T t) = 0 := (hCut t).2.2.1
    rw [hD]
    let comp := ContinuousLinearMap.compL ℂ H.E H.E H.E Q
    change comp (∑ t, scale • (avg (∑' n, row t n) - T t)) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun t _ => by
      change Q.comp (scale • (avg (∑' n, row t n) - T t)) = 0
      rw [ContinuousLinearMap.comp_smul, h t, smul_zero]
  have hWidth₁ : 0 < C₁/s := div_pos ((mul_pos (by norm_num) c.quantum).trans_le hC₁) hs
  have hWidth₂ : 0 < C₂/s^2 := div_pos ((mul_pos (by norm_num) (sq_pos_of_pos c.quantum)).trans_le hC₂)
    (sq_pos_of_pos hs)
  have hTransfer := wickVertexShellOrdered_transfer S c.hbar hWidth₁ hWidth₂ (scale • (∑ t, ∑' n, row t n))
  refine ⟨fun t => (hCut t).1.const_smul scale, ?_, hR Q (fun t => (hCut t).2.1), hL,
    hR _ (fun t => (hCut t).2.2.2.1), hR _ (fun t => (hCut t).2.2.2.2),
    hTransfer.1, hTransfer.2, wickVertexShellContactCover I hCover m⟩
  rw [hM]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => hPrice t)

end QG.Scalar.Fields
