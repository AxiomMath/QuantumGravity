import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickAttainedProductPhysical

/-! Real compact labels for the conjugated white readout convention. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Boson.Labels
open scoped ComplexConjugate InnerProductSpace
open QG.Scalar.Evaporation.TerminalCompactLabels
open QG.Scalar.Evaporation.TerminalContractedShellMembership

namespace QG.Scalar.Laboratory

set_option maxHeartbeats 800000

open private multiplicationTest_zero rotate_multiplicationTest
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalContractedShellMembership
open private transform_conj_neg from QG.Boson.Labels.Fourier
open private kCoord tensorPart from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalCottonInverse

/-- The algebraic span before taking the closure in `multiplicationSpace`. -/
def whiteWickCompactRows (c : Constants) (region : Set Space3) : Submodule ℝ realFrameSpace :=
  Submodule.span ℝ {u : realFrameSpace | ∃ l : Label,
    SliceSupport l.1 region ∧ SliceSupport l.2 region ∧
    shift (amplitude c.hbar l) = 0 ∧ configuration u =ᵐ[volume] amplitude c.hbar l}

private def reflectTest (f : Test) : Test :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (LinearIsometryEquiv.neg ℝ (E := Space3)) f

private theorem transform_reflect (f : Test) (q : Space3) :
    transformSchwartz (reflectTest f) q = transformSchwartz f (-q) := by
  simp only [transformSchwartz_apply, transform]
  congr 1
  let G (x : Space3) := Complex.exp (-Complex.I * (⟪-q,x⟫_ℝ : ℂ)) * (f x : ℂ)
  change _ = ∫ x, G x
  rw [← (Measure.measurePreserving_neg (volume : Measure Space3)).integral_comp
    (MeasurableEquiv.neg Space3).measurableEmbedding G]
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  change Complex.exp (-Complex.I * (⟪q,x⟫_ℝ : ℂ)) * (f (-x) : ℂ) = G (-x)
  simp only [G, inner_neg_left, inner_neg_right, neg_neg]

/-- Spatial reflection of the scalar test and odd reflection of the Cotton
potential implement the pointwise conjugation of the installed white spectra. -/
def whiteWickReflectTests (X : CauchyTests) : CauchyTests where
  scalar := reflectTest X.scalar
  potential i j := -(reflectTest (X.potential i j))
  symmetric i j := by rw [X.symmetric i j]

private theorem cross_reflect_arg (k : Space3) (V : Axis → Axis → ℂ) (i j : Axis) :
    crossColumn (kCoord (-k)) V i j = crossColumn (kCoord k) (fun a b => - V a b) i j := by
  fin_cases i <;> simp [crossColumn, kCoord]

private theorem whiteReadout_reflectInput (h : ℝ) (k : Space3) (V : Fibre) (a : Component) :
    whiteWickCauchyReadout h k (fun r => Sum.elim (fun ij => -V (Sum.inl ij))
      (fun b => V (Sum.inr b)) r) a = whiteWickCauchyReadout h (-k) V a := by
  rcases a with ⟨i,j⟩ | ⟨⟩
  · change whiteWickCauchyReadout h k _ (tt i j) = whiteWickCauchyReadout h (-k) V (tt i j)
    simp only [whiteWickCauchyReadout_tt, positionWeight, norm_neg]
    congr 1
    change cottonSymbol (kCoord k) (fun a b => - V (tt a b)) i j =
      cottonSymbol (kCoord (-k)) (fun a b => V (tt a b)) i j
    simp only [cottonSymbol, cross_reflect_arg, kCoord, PiLp.neg_apply, Complex.ofReal_neg,
      neg_pow_two, mul_neg, Finset.sum_neg_distrib, neg_mul, neg_neg]
  · rename_i a
    cases a
    have h₁ := whiteWickCauchyReadout_sc h k (fun r => Sum.elim (fun ij => -V (Sum.inl ij))
        (fun b => V (Sum.inr b)) r)
    have h₂ := whiteWickCauchyReadout_sc h (-k) V
    change whiteWickCauchyReadout h k _ sc = whiteWickCauchyReadout h (-k) V sc
    rw [h₁, h₂]
    simp only [momentumWeight, positionWeight, norm_neg]
    rfl

theorem whiteWickReflectTests_spectrum (h : ℝ) (X : CauchyTests) (q : Space3) (a : Component) :
    whiteTestSpectrum h (whiteWickReflectTests X) q a = conj (whiteTestSpectrum h X q a) := by
  rw [← whiteWickCauchyReadout_whiteTestSpectrum, ← whiteWickCauchyReadout_whiteTestSpectrum]
  have hTest : whiteWickCauchyPotentialSpectrum (whiteWickReflectTests X) q =
      fun r => Sum.elim (fun ij => -whiteWickCauchyPotentialSpectrum X (-q) (Sum.inl ij))
        (fun b => whiteWickCauchyPotentialSpectrum X (-q) (Sum.inr b)) r := by
    funext r
    cases r <;> simp [whiteWickCauchyPotentialSpectrum, whiteWickReflectTests, transform_reflect]
  change whiteWickCauchyReadout h q (whiteWickCauchyPotentialSpectrum (whiteWickReflectTests X) q) a = _
  rw [hTest, whiteReadout_reflectInput]
  have hReflect := whiteWickCauchyReadout_reflect h (-q) (whiteWickCauchyPotentialSpectrum X q) a
  rw [neg_neg] at hReflect
  change _ = conj (whiteWickCauchyReadout h q (whiteWickCauchyPotentialSpectrum X q) a)
  rw [hReflect]
  apply congrArg (fun V => whiteWickCauchyReadout h (-q) V a)
  funext r
  have hF (f : Test) : transformSchwartz f (-q) = conj (transformSchwartz f q) := by
    simp only [transformSchwartz_apply]
    rw [← transform_conj_neg f q, starRingEnd_self_apply]
  cases r <;> simp only [whiteWickCauchyPotentialSpectrum, Sum.elim_inl, Sum.elim_inr, hF]

private theorem reflectTest_support {region : Set Space3}
    (hregion : ∀ x ∈ region, -x ∈ region) {f : Test} (hf : tsupport (f : Space3 → ℝ) ⊆ region) :
    tsupport (reflectTest f : Space3 → ℝ) ⊆ region := by
  have hEq : (reflectTest f : Space3 → ℝ) = (f : Space3 → ℝ) ∘ (Homeomorph.neg Space3) := rfl
  rw [hEq, tsupport_comp_eq_preimage]
  intro x hx
  have hh : -x ∈ tsupport (f : Space3 → ℝ) := hx
  simpa only [neg_neg] using hregion _ (hf hh)

/-- Reflected samples are zero-shift labels with support in the same region. -/
theorem whiteWickReflectTests_compactRows (c : Constants) (region : Set Space3)
    (hregion : ∀ x ∈ region, -x ∈ region) (X : CauchyTests)
    (hX : tsupport (X.scalar : Space3 → ℝ) ⊆ region)
    (hP : ∀ i j, tsupport (X.potential i j : Space3 → ℝ) ⊆ region) :
    whiteTestRow c (whiteWickReflectTests X) ∈ whiteWickCompactRows c region := by
  let v := whiteWickReflectTests X
  have ht (i j : Axis) : tsupport (v.slice.1.val i j) ⊆ region := by
    apply cottonTest_support
    intro i j
    change tsupport (-(reflectTest (X.potential i j) : Space3 → ℝ)) ⊆ region
    rw [tsupport_neg]
    exact reflectTest_support hregion (hP i j)
  apply Submodule.subset_span
  refine ⟨multiplicationTest v, ⟨by simp [multiplicationTest], ht⟩,
    ⟨?_, by simp [multiplicationTest]⟩, multiplicationTest_zero c v, ?_⟩
  · change tsupport (-(reflectTest X.scalar : Space3 → ℝ)) ⊆ region
    rw [tsupport_neg]
    exact reflectTest_support hregion hX
  · apply (undo_congr (whiteTestRow_rep c v)).trans
    exact EventuallyEq.of_eq (by rw [← rotate_multiplicationTest c v, undo_rotate])

end QG.Scalar.Laboratory
