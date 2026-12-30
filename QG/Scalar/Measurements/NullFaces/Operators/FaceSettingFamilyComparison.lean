import QG.Scalar.Measurements.NullFaces.Operators.FaceSystemSettingProduct
import QG.Scalar.Measurements.NullFaces.Operators.FaceSettingQuadratureRows
import QG.Scalar.Measurements.NullFaces.Operators.FaceReplacingComparison

/-! The original and projected physical products are compared on the
original combined dyadic cut, with a uniform weighted family estimate. -/

noncomputable section
open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson QG.Boson.Removal QG.Recognition QG.Spectral QG.Witness

open private faceCubicSelected_nonneg from QG.Scalar.Measurements.NullFaces.Operators.FaceCubicSelectedCut

private theorem faceWeighted_sub (w : Space3 → ℝ) (f g : Amp) :
    weightAmp w (f-g) = weightAmp w f - weightAmp w g := by
  funext k
  exact smul_sub (w k : ℂ) (f k) (g k)

set_option maxHeartbeats 2400000 in
/-- The ordinary and replacing products of one quadrature orientation
have graph representatives on the same combined cut. Their finite sum
cost uses the Hilbert–Schmidt row norm of the actual replacement profiles. -/
theorem faceProjectedSystem_setting_family {H Y : Hilbert} {c : Constants}
    {ι : Type} {u : ι → Amp} {s : Finset ι}
    (F : Fock H c.hbar) (hu : ∀ i, Amplitude (u i))
    (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
    (J : Split H (faceSelectedFock F u s) Y)
    (B : Spectrum (faceSelectedFock F u s)) (w : s → ℝ) (hw : ∀ i, 0 < w i)
    (hB : ∀ t z, B.bounded (wave t) (faceSelectedExp F u s z) =
      faceSelectedExp F u s (faceStepCoordinates w t z))
    {R L D C Green : ℝ} (hR : 1 ≤ R) (hL : 1 ≤ L) (hD : 0 ≤ D) (hGreen : 0 ≤ Green)
    (hSmall : ∀ i : s, w i ≤ R) (A : Shear c) (white : WhiteBasis)
    {K : Shell 3 → Spins 3 → ℂ} (hKm : ∀ a, Measurable fun k => K k a)
    (hKb : ∀ k a, ‖K k a‖ ≤ C * resetCutRatio A.cut k)
    (hK : ∀ u v w, A.A u v w = (∑ a : Spins 3, ∫ p,
      spinTriple (a 0) (a 1) (a 2) (fun k => K k a)
        (frameRep u) (frameRep v) (frameRep w) p).re)
    (a : FaceWickCubic)
    (ha : ∀ u v w,
      let h := fun k : Space3 => c.hbar * ‖k‖
      let hm : Measurable h := by dsimp [h]; fun_prop
      let he : ∀ k, h (-k) = h k := by simp [h]
      let V := fun z => resetDilateReal (zero_lt_one.trans_le hL) (faceHighBandWhite hm he R z)
      a.A u v w = A.A (V u) (V v) (V w))
    (f g : s → Amp) (hf : ∀ i, Amplitude (f i)) (hg : ∀ i, Amplitude (g i))
    (hfW : ∀ i, Amplitude (weightAmp (fun k => 1 + (Real.sqrt (faceDyadicSymbol c.hbar R k))⁻¹) (f i)))
    (hgW : ∀ i, Amplitude (weightAmp (fun k => 1 + (Real.sqrt (faceDyadicSymbol c.hbar R k))⁻¹) (g i)))
    (hLow : ∀ i, ∀ᵐ k ∂volume, R < c.hbar * ‖k‖ → f i k = 0)
    (hRows : ∑ i, (1 + (Real.sqrt (w i))⁻¹)^2 *
      normAmp (weightAmp (fun k => 1 + (Real.sqrt (faceDyadicSymbol c.hbar R k))⁻¹) (g i - f i))^2 ≤ Green^2)
    (E : Spectrum Y) (hE : ∀ x y,
      E.law (J.pair x y) = faceCombinedLaw (faceStepEnergy F (faceDyadicSymbol_measurable c.hbar R)) B x y)
    (O : s → Spectrum H) (hO : ∀ i, Stone (O i) (fun t : ℝ => (faceFockSectors F).displacement (t • f i)))
    (q : ℂ) :
    let Q := fun i => a.spectrum c.hbar (faceFockSectors F) white (hg i)
    let Product := fun (M : Spectrum H) (i : s) =>
      (faceJointQuadratureSpectrum J M (faceAuxiliarySpectrum F hu i q)).mult faceQuadratureProduct
    ∃ T X : s → Op Y,
      (∀ i v, E.P (Iic D) v = v → Graph (Product (O i) i) v (T i v) ∧
        Graph (Product (Q i) i) v (X i v)) ∧
      ‖(∑ i, (T i - X i)) * E.P (Iic D)‖ ≤
        (2 + 8 * ‖1 / (2 * (c.hbar : ℂ))‖ * faceQuadratureRowFibre C) *
          ‖q‖ * faceQuadratureRowEnergy D R * Green := by
  intro Q Product
  let W (k : Space3) := 1 + (Real.sqrt (faceDyadicSymbol c.hbar R k))⁻¹
  let plus (i : s) := g i - f i
  let minus (i : s) := f i - g i
  have hplus (i : s) : Amplitude (plus i) := amplitude_sub (hg i) (hf i)
  have hminus (i : s) : Amplitude (minus i) := amplitude_sub (hf i) (hg i)
  have hplusW (i : s) : Amplitude (weightAmp W (plus i)) := by
    dsimp only [plus]
    rw [faceWeighted_sub]
    exact amplitude_sub (hgW i) (hfW i)
  have hminusW (i : s) : Amplitude (weightAmp W (minus i)) := by
    dsimp only [minus]
    rw [faceWeighted_sub]
    exact amplitude_sub (hfW i) (hgW i)
  have hNorm (i : s) : normAmp (weightAmp W (minus i)) = normAmp (weightAmp W (plus i)) := by
    rw [← ampLp_norm (hminusW i), ← ampLp_norm (hplusW i)]
    dsimp only [minus, plus]
    rw [faceWeighted_sub, faceWeighted_sub, ampLp_sub (hfW i) (hgW i),
      ampLp_sub (hgW i) (hfW i), norm_sub_rev]
  have hRowsMinus : ∑ i, (1 + (Real.sqrt (w i))⁻¹)^2 *
      normAmp (weightAmp W (minus i))^2 ≤ Green^2 := by simpa only [hNorm] using hRows
  let S := faceFockSectors F
  let P := (faceStepEnergy F (faceDyadicSymbol_measurable c.hbar R)).P (Iic D)
  let Z := fun i => faceAuxiliaryQuadratureCut (faceAuxiliaryOccupationBasis F hu hOrtho) w hw D R i q
  have hSpec (i : s) := stone_exists _ (QG.Scalar.Fields.ordinary_line S (hminus i))
    (QG.Scalar.Fields.ordinary_continuous S (hminus i))
  choose U hU using hSpec
  have hOne (i : s) := faceProjectedSystem_setting_product F hu hOrtho J B w hw hB hR hL D A white
    hKm hKb hK a ha (hf i) (hg i) (hfW i) (hgW i) (hLow i) E hE (O i) (U i) (hO i) (hU i)
  choose T₀ X₀ V₀ hV₀ hProduct hExact using hOne
  let T (i : s) : Op Y := J.left.pull (T₀ i) * J.right.pull (Z i)
  let X (i : s) : Op Y := J.left.pull (X₀ i) * J.right.pull (Z i)
  let M : Op Y := ∑ i, (T i - X i)
  refine ⟨T, X, fun i v hv => ⟨(hProduct i i (hSmall i) q v hv).1,
    (hProduct i i (hSmall i) q v hv).2.1⟩, ?_⟩
  obtain ⟨N₁, hN₁, n₁⟩ := faceOrdinaryCorrection_quadrature_rows F hu hOrtho J E w hw hD hR
    minus hminus hminusW hGreen hRowsMinus q
  obtain ⟨N₂, hN₂, n₂⟩ := faceWickCorrection_quadrature_rows F hu hOrtho J E w hw hD hR
    plus hplus hplusW hL hGreen A.cut hKm hKb hRows q
  have hOrd (i : s) := faceOrdinaryCut_normal F (zero_lt_one.trans_le hR) D (hminus i) (hminusW i)
  choose N hN using hOrd
  have hV (i : s) (x : H.E) (hx : P x = x) : V₀ i x = N i x :=
    graphUnique (hV₀ i x hx) ((hN i x hx).1 (U i) (hU i))
  have hp (x : H.E) (v : (faceSelectedFock F u s).E) (hx : P x = x)
      (_ : B.P (Iic D) v = v) (z : H.E) (b : (faceSelectedFock F u s).E) :
      ⟪J.pair z b,M (J.pair x v)⟫_ℂ = ⟪J.pair z b,(N₁ + N₂) (J.pair x v)⟫_ℂ := by
    rw [add_apply, inner_add_right, hN₁ x z v b hx, hN₂ x z v b hx, ← Finset.sum_add_distrib]
    simp only [M, T, X, sum_apply, sub_apply, mul_apply_eq_comp, J.second, J.first, inner_sub_right,
      inner_sum, J.inner]
    apply Finset.sum_congr rfl
    intro i _
    have hh := hExact i i q x z hx v b
    simp only [mul_apply_eq_comp, J.second, J.first, J.inner, sub_apply, inner_sub_right, sub_mul] at hh
    rw [hV i x hx, (hN i x hx).2 z] at hh
    dsimp only [Z, S, plus, minus] at hh ⊢
    linear_combination hh
  have hω (k : Space3) : 0 ≤ faceDyadicSymbol c.hbar R k :=
    (mul_nonneg c.quantum.le (norm_nonneg _)).trans ((faceDyadicRound_bounds
      (zero_lt_one.trans_le hR) (mul_nonneg c.quantum.le (norm_nonneg k))).1)
  have hEq : M * E.P (Iic D) = (N₁ + N₂) * E.P (Iic D) := by
    ext v
    exact faceCombined_cut_eq_of_pair J (faceStepEnergy F (faceDyadicSymbol_measurable c.hbar R)) B E hE
      (faceStepLaw_nonneg F _ hω) (faceCubicSelected_nonneg F hu hOrtho B w hB hw) D M (N₁ + N₂) hp _
      (faceProjection_idem E measurableSet_Iic v)
  change ‖M * E.P (Iic D)‖ ≤ _
  rw [hEq, add_mul]
  exact (norm_add_le _ _).trans ((add_le_add n₁ n₂).trans_eq (by ring))

end QG.Scalar.Laboratory
