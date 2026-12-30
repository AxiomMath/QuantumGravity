import QG.Scalar.Integration.Operations.Admission
import QG.Spectral.Translations
import QG.Recognition.Operators

/-! Spectral sum on an actual system/auxiliary tensor split. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Integration
variable {H K Y : Hilbert}

private def faceEnergyPhase (A : Spectrum H) (t : ℝ) : Unitary H H :=
  QG.Spectral.unitaryPhase A (waveBB t) (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])

private theorem faceEnergyPhase_add (A : Spectrum H) (t q : ℝ) (v : H.E) :
    faceEnergyPhase A t (faceEnergyPhase A q v) = faceEnergyPhase A (t + q) v := by
  change A.bounded (wave t) (A.bounded (wave q) v) = A.bounded (wave (t + q)) v
  rw [boundedMul A (waveBB _) (waveBB _), waveAdd]

def faceCombinedLaw (A : Spectrum H) (B : Spectrum K) (v : H.E) (a : K.E) :
    Measure ℝ :=
  Measure.map (fun p : ℝ × ℝ => p.1 + p.2) ((A.law v).prod (B.law a))

private theorem faceCombinedLaw_finite (A : Spectrum H) (B : Spectrum K) (v : H.E) (a : K.E) :
    IsFiniteMeasure (faceCombinedLaw A B v a) := by
  let := A.finite v
  let := B.finite a
  exact Measure.isFiniteMeasure_map _ _

/-- The combined energy has the convolution of the two original laws on
simple tensors and the tensor product of the two characteristic groups. -/
theorem faceCombinedEnergy_exists (J : Split H K Y) (A : Spectrum H) (B : Spectrum K) :
    ∃ C : Spectrum Y, (∀ v a, C.law (J.pair v a) = faceCombinedLaw A B v a) ∧
      ∀ t v a, C.bounded (wave t) (J.pair v a) =
        J.pair (A.bounded (wave t) v) (B.bounded (wave t) a) := by
  let U (t : ℝ) := splitUnitary J (faceEnergyPhase A t) (faceEnergyPhase B t)
  have hGroup (t q : ℝ) (v : Y.E) : U t (U q v) = U (t + q) v := by
    have h : (U q).trans (U t) = U (t + q) := by
      apply unitaryOnTotal (pairTotal J)
      rintro ⟨x,b⟩
      simp only [U, LinearIsometryEquiv.trans_apply, splitUnitary_pair, faceEnergyPhase_add]
    exact DFunLike.congr_fun h v
  have hChar (p : H.E × K.E) (t : ℝ) :
      ⟪J.pair p.1 p.2, U t (J.pair p.1 p.2)⟫_ℂ =
        ∫ x, wave t x ∂faceCombinedLaw A B p.1 p.2 := by
    let := A.finite p.1
    let := B.finite p.2
    have hm : Measurable (fun x : ℝ × ℝ => x.1 + x.2) := by fun_prop
    have hMul (x : ℝ × ℝ) : wave t (x.1 + x.2) = wave t x.1 * wave t x.2 := by
      simp only [wave, mul_add, Complex.ofReal_add, ← Complex.exp_add]
    rw [show U t (J.pair p.1 p.2) =
      J.pair (A.bounded (wave t) p.1) (B.bounded (wave t) p.2) from splitUnitary_pair J _ _ _ _,
      J.inner, boundedDiag A (waveBB _), boundedDiag B (waveBB _), faceCombinedLaw,
      integral_map_of_stronglyMeasurable hm (waveBB t).1.stronglyMeasurable]
    simp_rw [hMul]
    rw [integral_prod_mul]
  obtain ⟨C,hLaw,hWave⟩ := spectralOfCharacters wave waveBB waveZero waveAdd waveNeg
    waveDetermines U hGroup (pairTotal J) (fun p => faceCombinedLaw_finite A B p.1 p.2) hChar
  exact ⟨C, fun v a => hLaw (v,a), fun t v a =>
    (hWave t (J.pair v a)).symm.trans (splitUnitary_pair J _ _ v a)⟩

/-- Commutation with the characteristic group transports the complete
spectral measure, including sharp cuts at atoms. -/
theorem faceEnergy_commute_of_character (C : Spectrum Y) (U : Unitary Y Y)
    (h : ∀ t v, C.bounded (wave t) (U v) = U (C.bounded (wave t) v))
    {E : Set ℝ} (hE : MeasurableSet E) (v : Y.E) :
    C.P E (U v) = U (C.P E v) := by
  have hl (z : Y.E) : C.law (U z) = C.law z := by
    let := C.finite z
    let := C.finite (U z)
    apply Measure.ext_of_charFun
    ext t
    rw [← waveChar, ← waveChar, ← boundedDiag C (waveBB t), ← boundedDiag C (waveBB t),
      h, U.inner_map_map]
  simpa only [boundedInd C hE] using
    transferBounded (B := C) (L := C) (U := U) hl (indBB hE) v

theorem faceEnergy_law_of_projection_commutation (C : Spectrum Y) (U : Unitary Y Y)
    (h : ∀ E, MeasurableSet E → ∀ v, C.P E (U v) = U (C.P E v)) (v : Y.E) :
    C.law (U v) = C.law v := by
  let := C.finite (U v)
  let := C.finite v
  apply finiteMeasureExt
  intro E hE
  rw [C.mass _ _ hE, C.mass _ _ hE, h E hE, U.norm_map]

theorem faceEnergy_graph_of_projection_commutation (C : Spectrum Y) (U : Unitary Y Y)
    (h : ∀ E, MeasurableSet E → ∀ v, C.P E (U v) = U (C.P E v))
    {f : ℝ → ℂ} (hf : Measurable f) (v w : Y.E) :
    Graph (C.mult f) (U v) (U w) ↔ Graph (C.mult f) v w :=
  (transferGraph (faceEnergy_law_of_projection_commutation C U h) hf v w).symm

end QG.Scalar.Laboratory
