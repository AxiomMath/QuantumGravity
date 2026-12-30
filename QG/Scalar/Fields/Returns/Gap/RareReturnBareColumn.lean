import QG.Scalar.Fields.Returns.Gap.RareReturnBareSymbol
import QG.Scalar.Fields.Returns.Closing.RareReturnWickPairDilation
import QG.Scalar.Fields.Returns.Closing.RareReturnOpeningColumn

/-! Linking the scalar derivative of the cut primitive to the vacuum Stone column. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral WhiteSymbol
open private scalarPerturb matterFactor cubicKernel_scalarPerturb
  from QG.Scalar.Fields.Returns.Gap.RareReturnBareSymbol
open private quadratic_vacuum_graph_two from QG.Scalar.Fields.Returns.Closing.RareReturnOpeningColumn
open private config_total from QG.Boson.Removal.Extension
open private matterFactor_swapScalar planeTriple_swapScalar swapScalarLegs
  from QG.Scalar.Fields.Returns.Gap.RareReturnBareSymbol
open private cutoff_weight_permute from QG.Scalar.Fields.Returns.Sharp.SharpReturnSupportedSymbol
open private norm_matterCoefficient_le matterCoefficient measurable_matterCoefficient
  measurable_radiusProduct radiusProduct symbolPrefactor from QG.Boson.Symbol
open private legScale from QG.Boson.WhiteSymbol.Scaling

private def scalarIncident (c : Constants) (f : Amp) (k : Space3) : ℂ :=
  (Real.sqrt (c.hbar * ‖k‖ / 2) : ℂ) * (f k sc + conj (f (-k) sc))

private theorem white_frame_scalarPerturb (c : Constants) (u : realFrameSpace)
    {f : Amp} (hf : Amplitude f) (hs : ScalarOnly f) (t : ℝ) :
    white c.hbar (frameRep (u + t • shift f)) =ᵐ[volume]
      scalarPerturb (white c.hbar (frameRep u)) (scalarIncident c f) t := by
  filter_upwards [frameRep_add u (t • shift f), frameRep_real_smul t (shift f),
    rareReturn_scalar_whiteShift hf, rareReturn_scalar_whiteShift_tensor hf hs]
    with k hAdd hMul hScalar hTensor
  funext a
  have h (b : Component) : frameRep (u + t • shift f) k b =
      frameRep u k b + (t : ℂ) * frameRep (shift f) k b := by
    rw [hAdd, Pi.add_apply]
    change frameRep u k b + frameRep (t • shift f : realFrameSpace) k b = _
    rw [hMul]
    rfl
  rcases a with ⟨i, j⟩ | a
  · change white c.hbar (frameRep (u + t • shift f)) k (tt i j) = _
    rw [white, h]
    rw [hTensor i j]
    simp [scalarPerturb, tt, sc, white]
  · cases a
    change white c.hbar (frameRep (u + t • shift f)) k sc = _
    rw [white, h sc, hScalar]
    change _ = scalarPerturb _ _ _ k sc
    simp only [scalarPerturb, ite_true, scalarIncident, white]
    ring

private def barePlacement (c : Constants) (cut : ShearCut) (v : Amp)
    (b : Space3 → ℂ) (q : Space3 × Space3) : ℂ :=
  (cut.weight (planeTriple q) : ℂ) * matterFactor c v (planeTriple q) *
    (b (-q.1-q.2) * v q.2 sc)

private theorem scalarPerturb_difference (c : Constants) (cut : ShearCut) (v : Amp)
    (b : Space3 → ℂ) (q : Space3 × Space3) :
    cutDensity c cut (scalarPerturb v b 1) q - cutDensity c cut (scalarPerturb v b (-1)) q =
      2 * ((cut.weight (planeTriple q) : ℂ) * matterFactor c v (planeTriple q) *
        (b (planeTriple q 1) * v (planeTriple q 2) sc + v (planeTriple q 1) sc * b (planeTriple q 2))) := by
  change (cut.weight (planeTriple q) : ℂ) * cubicKernel c (scalarPerturb v b 1) (planeTriple q) -
      (cut.weight (planeTriple q) : ℂ) * cubicKernel c (scalarPerturb v b (-1)) (planeTriple q) = _
  rw [cubicKernel_scalarPerturb, cubicKernel_scalarPerturb]
  push_cast
  ring

private theorem scalar_shift_cubic_zero {c : Constants} (A : Shear c)
    {f : Amp} (hf : Amplitude f) (hs : ScalarOnly f) :
    A.A (shift f) (shift f) (shift f) = 0 := by
  rw [← A.diagonal, primitive]
  have hz : cutDensity c A.cut (white c.hbar (frameRep (shift f))) =ᵐ[volume] 0 := by
    let v := white c.hbar (frameRep (shift f))
    have hv : ∀ᵐ k ∂volume, ∀ i j, v k (tt i j) = 0 := by
      filter_upwards [rareReturn_scalar_whiteShift_tensor hf hs] with k hk
      intro i j
      simp [v, white, hk i j]
    filter_upwards [(plane_leg_quasiMeasurePreserving 0).ae hv,
      (plane_leg_quasiMeasurePreserving 1).ae hv, (plane_leg_quasiMeasurePreserving 2).ae hv]
      with p h₀ h₁ h₂
    change (A.cut.weight (planeTriple p) : ℂ) * cubicKernel c v (planeTriple p) = 0
    have h (i : Fin 3) : ∀ a b, v (planeTriple p i) (tt a b) = 0 := by
      fin_cases i
      · exact h₀
      · exact h₁
      · exact h₂
    have hw (i : Fin 3) : waveTensor v (planeTriple p i) = 0 := by
      funext x i' j
      change Complex.exp (Complex.I * ⟪planeTriple p i, x⟫_ℝ) *
        v (planeTriple p i) (tt i' j) = 0
      rw [h i i' j, mul_zero]
    have ht : tensorCubic 0 0 = 0 := by simp [tensorCubic, iteratedDeriv_const]
    simp only [cubicKernel, hw, smul_zero, Finset.sum_const_zero, ht, mul_zero,
      zero_div, h, zero_mul, add_zero]
  rw [integral_congr_ae hz]
  simp

private def matterRow (c : Constants) (i j : Axis) (k : Shell 3) : ℂ :=
  symbolPrefactor c * (((∑ t, ‖k t‖) / radiusProduct k : ℝ) : ℂ) *
    (matterCoefficient k i j / 2)

private theorem measurable_matterRow (c : Constants) (i j : Axis) :
    Measurable (matterRow c i j) :=
  (measurable_const.mul ((measurable_momentumRadius.div measurable_radiusProduct).complex_ofReal)).mul
      ((measurable_matterCoefficient i j).div_const 2)

private theorem matterRow_bound (c : Constants) (i j : Axis) (k : Shell 3)
    (hk : ∀ t, k t ≠ 0) :
    ‖matterRow c i j k‖ ≤ (‖symbolPrefactor c‖ + 1) * (∑ t, ‖k t‖) / ∏ t, ‖k t‖ := by
  have hpos : 0 < momentumRadius k := momentumRadius_pos hk
  have hP : 0 ≤ radiusProduct k := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hb := norm_matterCoefficient_le hpos i j
  have hR : 0 ≤ ((∑ t, ‖k t‖) / radiusProduct k : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hP
  rw [matterRow, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR, norm_div,
    Complex.norm_ofNat]
  calc
    _ ≤ ‖symbolPrefactor c‖ * ((∑ t, ‖k t‖) / radiusProduct k) :=
      mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) hR) (by linarith)
    _ ≤ _ := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ => norm_nonneg _)) hP

private theorem matterRow_eq (c : Constants) (i j : Axis) (k : Shell 3) :
    matterRow c i j k = symbolPrefactor c * (k 1 i * k 2 j : ℝ) /
      (2 * (∏ t, ‖k t‖ : ℝ)) / (∑ t, ‖k t‖ : ℝ) := by
  by_cases h : (∑ t, ‖k t‖) = 0
  · simp [matterRow, h]
  have hh : ((∑ t, ‖k t‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
  simp only [matterRow, matterCoefficient, momentumRadius, radiusProduct, Complex.ofReal_mul,
    Complex.ofReal_div]
  simp only [div_eq_mul_inv]
  calc
    _ = symbolPrefactor c * (k 1 i : ℂ) * (k 2 j : ℂ) *
        ((∏ t, ‖k t‖ : ℝ) : ℂ)⁻¹ * (2 : ℂ)⁻¹ *
        (((∑ t, ‖k t‖ : ℝ) : ℂ) * ((∑ t, ‖k t‖ : ℝ) : ℂ)⁻¹) *
        ((∑ t, ‖k t‖ : ℝ) : ℂ)⁻¹ := by ring
    _ = _ := by rw [mul_inv_cancel₀ hh, mul_one, mul_inv_rev]; ring

private theorem barePlacement_integrable {c : Constants} (cut : ShearCut) (u : realFrameSpace)
    {f : Amp} (hf : Amplitude f) :
    let v := white c.hbar (frameRep u)
    let b := scalarIncident c f
    Integrable (fun q => (cut.weight (planeTriple q) : ℂ) * matterFactor c v (planeTriple q) *
      (b (planeTriple q 1) * v (planeTriple q 2) sc)) := by
  intro v b
  obtain ⟨D, hD, hdyadic⟩ := dyadic_bound
  let T (k : Shell 3) (_ : Spins 3) (i j : Axis) := matterRow c i j k
  let K (i j : Axis) (k : Shell 3) := scaledSymbol c cut (fun k a => T k a i j) k (fun _ => sc)
  have hI (i j : Axis) : Integrable (spinTriple (tt i j) sc sc (K i j)
      (frameRep u) (frameRep (shift f)) (frameRep u)) := by
    obtain ⟨C, _, hC⟩ := scaledSymbol_bound c (C := ‖symbolPrefactor c‖ + 1)
      (T := fun k a => T k a i j) (by positivity) hD
      (fun k hk _ => matterRow_bound c i j k hk) hdyadic
    exact spinTriple_integrable (tt i j) sc sc
      (measurable_scaledSymbol c cut (fun _ => measurable_matterRow c i j) (fun _ => sc))
      ((shellMajorant_mem cut.first).const_mul C) (fun k => hC cut k (fun _ => sc) 1)
      (frameRep_real u).1 (frameRep_real (shift f)).1 (frameRep_real u).1
  have hSum := integrable_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ => hI i j
  refine hSum.congr ?_
  filter_upwards [plane_leg_congr (rareReturn_scalar_whiteShift hf) 1] with q hq
  have hq' : frameRep (shift f) q.2 sc = f q.2 sc + conj (f (-q.2) sc) := hq
  simp only [spinTriple, K, scaledSymbol, T, Complex.ofReal_mul, matterRow_eq,
    v, b, matterFactor, scalarIncident, white, legScale, Fin.prod_univ_three,
    symbolPrefactor, hq']
  simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [show planeTriple q 0 = q.1 from rfl, show planeTriple q 1 = q.2 from rfl,
    show planeTriple q 2 = -q.1 - q.2 from rfl]
  ring

set_option maxHeartbeats 1200000 in
private theorem scalar_quadratic_form {c : Constants} (A : Shear c)
    {f : Amp} (hf : Amplitude f) (hs : ScalarOnly f) (u : realFrameSpace) :
    let v := white c.hbar (frameRep u)
    let b := scalarIncident c f
    ((A.form (shift f)).quadraticPart).B u u = (2 * ∫ q, barePlacement c A.cut v b q).re := by
  intro v b
  let d := shift f
  let P (t : ℝ) := cutDensity c A.cut (scalarPerturb v b t)
  have hP (t : ℝ) : Integrable (P t) :=
    (A.integrable _ (frameRep_real (u + t • d)).1).congr
      (cutDensity_congr c A.cut (white_frame_scalarPerturb c u hf hs t))
  have hd (t : ℝ) : (∫ q, P t q).re = A.A (u + t • d) (u + t • d) (u + t • d) :=
    A.diag_of_ae (white_frame_scalarPerturb c u hf hs t)
  let F (q : Space3 × Space3) := (A.cut.weight (planeTriple q) : ℂ) *
    matterFactor c v (planeTriple q) * (b (planeTriple q 1) * v (planeTriple q 2) sc)
  have hF : Integrable F := barePlacement_integrable A.cut u hf
  have hSym : ∀ᵐ k ∂volume, ∀ i j, v k (tt i j) = v k (tt j i) := by
    filter_upwards [(frameRep_real u).1.2] with k hk
    intro i j
    simp [v, white, hk.1 i j]
  have hInt := rareReturn_cutCubic_scalarPlacements c A.cut v b hSym hF
  let flip (q : Space3 × Space3) := (q.1, -q.1 - q.2)
  have hFlip : MeasurePreserving flip volume volume := plane_pair 0 2 (by decide)
  have hPlacement : (∫ q, F q) = ∫ q, barePlacement c A.cut v b q := by
    rw [← plane_integral_comp (G := F) hFlip hF.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hSym] with q hq
    change (A.cut.weight (planeTriple (q.1, -q.1 - q.2)) : ℂ) *
      matterFactor c v (planeTriple (q.1, -q.1 - q.2)) *
        (b (planeTriple (q.1, -q.1 - q.2) 1) * v (planeTriple (q.1, -q.1 - q.2) 2) sc) = _
    have hq' : ∀ i j, v (planeTriple q 0) (tt i j) = v (planeTriple q 0) (tt j i) := hq
    rw [planeTriple_swapScalar q, cutoff_weight_permute A.cut (planeTriple q) swapScalarLegs,
      matterFactor_swapScalar c v (planeTriple q) hq']
    rfl
  have hDiff : (∫ q, P 1 q) - (∫ q, P (-1) q) = 2 * (2 * ∫ q, barePlacement c A.cut v b q) := by
    rw [← integral_sub (hP 1) (hP (-1))]
    have hp (q : Space3 × Space3) := scalarPerturb_difference c A.cut v b q
    rw [integral_congr_ae (ae_of_all volume hp), integral_const_mul, hInt, hPlacement]
  have hPlus := A.expand u d
  have hMinus := A.expand u (-d)
  have hReal := congrArg Complex.re hDiff
  rw [Complex.sub_re, hd 1, hd (-1), one_smul, show (-1 : ℝ) • d = -d from neg_one_smul ℝ d, hPlus, hMinus] at hReal
  simp only [map_neg, neg_apply, neg_neg, mul_neg] at hReal
  rw [show A.A d d d = 0 from scalar_shift_cubic_zero A hf hs] at hReal
  have hTwo (z : ℂ) : (2 * z).re = 2 * z.re := by norm_num [Complex.mul_re]
  simp only [hTwo] at hReal
  change 3 * A.A d u u = _
  rw [hTwo]
  linarith

/-- The vacuum Stone graph of the actual cut cubic, paired with a comoving
coherent vector. The scalar shift enters through the sum of both frequency
signs and the two scalar placements contribute equally. -/
theorem rareReturn_scalar_bare_column_coherent {H : Hilbert} {c : Constants}
    (A : Shear c) (S : Sectors H) (B : WhiteBasis) {L : ℝ} (hL : 0 < L)
    {f : Amp} (hf : Amplitude f) (hs : ScalarOnly f) {q : H.E}
    (hq : Graph (((A.form (shift f)).quadraticPart).stoneSpectrum S B).operator S.vac q)
    (u : realFrameSpace) :
    let v := white c.hbar (frameRep (dilationFrame hL u))
    let b := scalarIncident c f
    ⟪S.expVec (configuration u), (S.scaling L).symm q⟫_ℂ =
      -((2 * ∫ k, barePlacement c A.cut v b k).re : ℂ) := by
  intro v b
  have hScale : S.scaling L (S.expVec (configuration u)) =
      S.expVec (configuration (dilationFrame hL u)) := by
    rw [S.scalingLaw L hL _ (config_valid u)]
    exact S.expVec_congr (dilate_valid hL (config_valid u)) (config_valid _)
      (dilationFrame_configuration hL u).symm
  obtain ⟨q', hq', hCoef, _⟩ := quadratic_vacuum_graph_two S B
    (A.form (shift f)).quadraticPart rfl rfl
  rw [← (S.scaling L).inner_map_map, LinearIsometryEquiv.apply_symm_apply, hScale,
    graphUnique hq hq', hCoef, scalar_quadratic_form A hf hs]

end QG.Scalar.Fields
