import QG.Scalar.Measurements.NullFaces.Operators.FaceSplitStepSpectra
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
import QG.Spectral.Diagonal

/-! The copied selected carrier has the ordinary occupation coordinates,
with the actual selected dyadic step values on those coordinates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace ENNReal

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral

open private occupationCoefficient finiteOccupation_hasSum finiteOccupation_separating
  from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot

variable {H : Hilbert} {hbar : ℝ} {ι : Type} {u : ι → Amp} {s : Finset ι}

private abbrev FaceOccupationSpace (s : Finset ι) := lp (fun _ : s → ℕ => ℂ) 2

private def faceOccupationExp (c : s → ℂ) : FaceOccupationSpace s :=
  ⟨fun a => ∏ i, occupationCoefficient (c i) (a i), memℓp_gen (by
    have hh : HasSum (fun a : s → ℕ => conj (∏ i, occupationCoefficient (c i) (a i)) *
        (∏ i, occupationCoefficient (c i) (a i))) (Complex.exp (∑ i, conj (c i) * c i)) := by
      apply (finiteOccupation_hasSum c c).congr_fun
      intro a
      rw [map_prod, Finset.prod_mul_distrib]
    have h := Complex.reCLM.hasSum hh
    simpa only [Complex.reCLM_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
      ENNReal.toReal_ofNat, Real.rpow_two] using h.summable)⟩

private theorem faceOccupationExp_inner (c d : s → ℂ) :
    ⟪faceOccupationExp c,faceOccupationExp d⟫_ℂ = Complex.exp (∑ i, conj (c i) * d i) := by
  apply (lp.hasSum_inner (𝕜 := ℂ) _ _).unique
  apply (finiteOccupation_hasSum c d).congr_fun
  intro a
  change ⟪(∏ i, occupationCoefficient (c i) (a i)),(∏ i, occupationCoefficient (d i) (a i))⟫_ℂ = _
  rw [RCLike.inner_apply, mul_comm, map_prod, Finset.prod_mul_distrib]

private theorem faceOccupationExp_total (s : Finset ι) :
    Total (faceOccupationExp (s := s)) := by
  rw [totalSpan, Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff]
  apply (Submodule.eq_bot_iff _).mpr
  intro a ha
  have hz (c : s → ℂ) : ⟪a,faceOccupationExp c⟫_ℂ = 0 := by
    rw [← inner_conj_symm]
    have he := (Submodule.mem_orthogonal _ _).mp ha (faceOccupationExp c)
      (Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self c)))
    rw [he, map_zero]
  have h (c : s → ℂ) : HasSum (fun m : s → ℕ => conj (a m) * ∏ i, occupationCoefficient (c i) (m i)) 0 := by
    have hs := lp.hasSum_inner (𝕜 := ℂ) a (faceOccupationExp c)
    rw [hz] at hs
    apply hs.congr_fun
    intro m
    change conj (a m) * (∏ i, occupationCoefficient (c i) (m i)) =
      ⟪a m,(∏ i, occupationCoefficient (c i) (m i))⟫_ℂ
    rw [RCLike.inner_apply, mul_comm]
  apply lp.ext
  funext m
  have hm := congrFun (finiteOccupation_separating (fun m => conj (a m)) h) m
  change conj (a m) = (0 : ℂ) at hm
  have he := congrArg conj hm
  change a m = (0 : ℂ)
  simpa only [map_zero, Complex.conj_conj] using he

variable (F : Fock H hbar) (hu : ∀ i, Amplitude (u i))
  (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)

include hu hOrtho in
private theorem faceAuxiliaryCoordinates_exists :
    ∃ V : (faceSelectedFock F u s).E ≃ₗᵢ[ℂ] FaceOccupationSpace s,
      ∀ c, V (faceSelectedExp F u s c) = faceOccupationExp c := by
  apply totalEquiv (faceSelectedExp_total F u s) (faceOccupationExp_total s)
  ext c d
  simp only [Matrix.gram_apply, faceSelectedExp_inner F hu hOrtho, faceOccupationExp_inner]

def faceAuxiliaryOccupationBasis : HilbertBasis (s → ℕ) ℂ (faceSelectedFock F u s).E :=
  HilbertBasis.ofRepr (faceAuxiliaryCoordinates_exists F hu hOrtho).choose

private theorem faceAuxiliaryOccupationBasis_exp (c : s → ℂ) (a : s → ℕ) :
    (faceAuxiliaryOccupationBasis F hu hOrtho).repr (faceSelectedExp F u s c) a =
      ∏ i, occupationCoefficient (c i) (a i) := by
  change ((faceAuxiliaryCoordinates_exists F hu hOrtho).choose (faceSelectedExp F u s c)) a = _
  rw [(faceAuxiliaryCoordinates_exists F hu hOrtho).choose_spec]
  rfl

def faceAuxiliaryOccupationEnergy (w : s → ℝ) (a : s → ℕ) : ℝ :=
  ∑ i, w i * (a i : ℝ)

private theorem faceOccupationCoefficient_phase (t x : ℝ) (c : ℂ) (n : ℕ) :
    occupationCoefficient (wave t x * c) n = wave t (x * n) * occupationCoefficient c n := by
  simp only [occupationCoefficient, mul_pow, mul_div_assoc, wave]
  congr 1
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem faceOccupationWave_sum (w : s → ℝ) (t : ℝ) (a : s → ℕ) :
    wave t (faceAuxiliaryOccupationEnergy w a) = ∏ i, wave t (w i * a i) := by
  simp only [wave, faceAuxiliaryOccupationEnergy, Finset.mul_sum, Complex.ofReal_sum, ← Complex.exp_sum]

theorem faceAuxiliaryOccupation_cut (B : Spectrum (faceSelectedFock F u s)) {w : s → ℝ}
    (hB : ∀ t c, B.bounded (wave t) (faceSelectedExp F u s c) =
      faceSelectedExp F u s (faceStepCoordinates w t c))
    {E : Set ℝ} (hE : MeasurableSet E) (v : (faceSelectedFock F u s).E) (a : s → ℕ) :
    (faceAuxiliaryOccupationBasis F hu hOrtho).repr (B.P E v) a =
      if faceAuxiliaryOccupationEnergy w a ∈ E then
        (faceAuxiliaryOccupationBasis F hu hOrtho).repr v a else 0 := by
  let b := faceAuxiliaryOccupationBasis (s := s) F hu hOrtho
  let C := basisResolution b (faceAuxiliaryOccupationEnergy w)
  have hDiag := basisDiagonal b (faceAuxiliaryOccupationEnergy w)
  have hExp (c : s → ℂ) (m : s → ℕ) : b.repr (faceSelectedExp F u s c) m =
      ∏ i, occupationCoefficient (c i) (m i) := faceAuxiliaryOccupationBasis_exp F hu hOrtho c m
  have hSame (t : ℝ) : B.bounded (wave t) = C.bounded (wave t) := by
    apply onTotal (faceSelectedExp_total F u s)
    intro c
    rw [hB]
    apply b.repr.injective
    apply lp.ext
    funext j
    have hCoeff := hDiag.boundedCoeff (waveBB t) (faceSelectedExp F u s c) j
    simp only [← b.repr_apply_apply] at hCoeff
    change b.repr (faceSelectedExp F u s (faceStepCoordinates w t c)) j =
      b.repr (C.bounded (wave t) (faceSelectedExp F u s c)) j
    rw [hCoeff, hExp, hExp]
    simp only [faceStepCoordinates,
      faceOccupationCoefficient_phase, Finset.prod_mul_distrib, faceOccupationWave_sum]
  rw [faceProjection_eq_of_wave (fun t z => DFunLike.congr_fun (hSame t) z) hE, ← boundedInd C hE]
  have hCoeff := hDiag.boundedCoeff (indBB hE) v a
  simp only [← b.repr_apply_apply] at hCoeff
  change b.repr (C.bounded (ind E) v) a = _
  rw [hCoeff]
  by_cases ha : faceAuxiliaryOccupationEnergy w a ∈ E <;> simp [ind, ha, b]

end QG.Scalar.Laboratory
