import QG.Scalar.Measurements.NullFaces.Operators.FaceOrdinarySpectrum
import QG.Recognition.Stone
import QG.Scalar.Measurements.NullFaces.Operators.FaceClippedSwapComparison
import QG.Scalar.Measurements.NullFaces.Operators.FacePassiveDyadic

/-! The bounded representative of the ordinary generator on the actual
combined cutoff, with its derivative at every angle. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson QG.Recognition

variable {H Y : Hilbert} {hbar : ℝ} {ι : Type} {u : ι → Amp} {s : Finset ι}
  {e : Space3 → ℝ} {w : s → ℝ}

private theorem faceOrdinary_cut_graph (S : Spectrum Y) {M : ℝ} (hM : 0 ≤ M) :
    ∃ T : Op Y, IsSelfAdjoint T ∧ ‖T‖ ≤ M ∧
      ∀ v, (∀ᵐ a ∂S.law v, a ∈ Icc (-M) M) → Graph S.operator v (T v) := by
  let f := (Icc (-M) M).indicator freq
  have hb (a : ℝ) : ‖f a‖ ≤ M := by
    by_cases ha : a ∈ Icc (-M) M
    · dsimp only [f]
      rw [indicator_of_mem ha, freq, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr ha
    · dsimp only [f]
      rw [indicator_of_notMem ha, norm_zero]
      exact hM
  have hf : IsBoundedBorel f := ⟨freqMeas.indicator measurableSet_Icc, M, hb⟩
  have hReal : star f = f := by
    funext a
    by_cases ha : a ∈ Icc (-M) M
    · change conj (f a) = f a
      dsimp only [f]
      rw [indicator_of_mem ha, freq, Complex.conj_ofReal]
    · change conj (f a) = f a
      dsimp only [f]
      rw [indicator_of_notMem ha, map_zero]
  refine ⟨S.bounded f, ?_, boundedNorm S hf hM hb, fun v hv => ?_⟩
  · change star (S.bounded f) = S.bounded f
    rw [ContinuousLinearMap.star_eq_adjoint, boundedAdj S hf, hReal]
  · change Graph (S.mult freq) v (S.bounded f v)
    let := S.finite v
    have he : f =ᵐ[S.law v] freq := hv.mono fun a ha => indicator_of_mem ha _
    have hg : MemLp f 2 (S.law v) := bbLp _ hf
    have hd : MemLp freq 2 (S.law v) := (memLp_congr_ae he).mp hg
    apply (graphSpectral S freqMeas).mpr
    refine ⟨hd, ?_⟩
    rw [boundedEval S hf]
    have hRep : sqRep (S.law v) f = sqRep (S.law v) freq := by
      rw [sqRepEq hg, sqRepEq hd]
      exact hg.toLp_congr hd he
    change ((fromSpectral S).repr v).iso (sqRep (S.law v) freq) =
      ((fromSpectral S).repr v).iso (sqRep (S.law v) f)
    rw [hRep]

variable (F : Fock H hbar) (hu : ∀ i, Amplitude (u i))
  (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
  (J : Split H (faceSelectedFock F u s) Y)

/-- The ordinary generator is the circular occupation difference restricted
to the original combined energy cut. Its bounded representative differentiates
the original passive path in the full Hilbert norm. -/
theorem facePassiveOrdinaryGenerator_exists (he : Measurable e) (he₀ : ∀ k, 0 ≤ e k)
    (hSupport : ∀ i : s, ∀ᵐ k ∂volume, e k ≠ w i → u i k = 0)
    (B : Spectrum (faceSelectedFock F u s)) (C : Spectrum Y)
    (hB : ∀ t c, B.bounded (wave t) (faceSelectedExp F u s c) =
      faceSelectedExp F u s (faceStepCoordinates w t c))
    (hB₀ : ∀ v, ∀ᵐ b ∂B.law v, 0 ≤ b)
    (hC : ∀ v a, C.law (J.pair v a) = faceCombinedLaw (faceStepEnergy F he) B v a)
    (hWave : ∀ t v a, C.bounded (wave t) (J.pair v a) =
      J.pair ((faceStepEnergy F he).bounded (wave t) v) (B.bounded (wave t) a))
    {ε d : ℝ} (hε : 0 < ε) (hw : ∀ i, ε ≤ w i) (hd : 0 ≤ d)
    (hComm : ∀ t v, C.P (Iic d) (facePassivePath F hu hOrtho J t v) =
      facePassivePath F hu hOrtho J t (C.P (Iic d) v)) :
    ∃ O : Op Y, IsSelfAdjoint O ∧ ‖O‖ ≤ 2 * (d / ε) ∧
      ∀ v, C.P (Iic d) v = v → ∀ t,
        HasDerivAt (fun q => facePassivePath F hu hOrtho J q v)
          (Complex.I • O (facePassivePath F hu hOrtho J t v)) t := by
  obtain ⟨S, hU, hS⟩ := facePassiveOrdinarySpectrum_exists F hu hOrtho J he he₀ hSupport
    B C hB hB₀ hC hWave hε hw (d := d)
  obtain ⟨O, hO, hNorm, hGraph⟩ := faceOrdinary_cut_graph S (show 0 ≤ 2 * (d / ε) by positivity)
  refine ⟨O, hO, hNorm, fun v hv t => ?_⟩
  let U := facePassivePath F hu hOrtho J
  have ht : C.P (Iic d) (U t v) = U t v := (hComm t v).trans (congrArg (U t) hv)
  have hDeriv := derivGraph S hU (U t v) (O (U t v)) (hGraph _ (hS _ ht))
  have hDiff : HasDerivAt (fun q : ℝ => q - t) 1 t := (hasDerivAt_id t).sub_const t
  have hShift := hDeriv.scomp_of_eq t hDiff (sub_self t).symm
  have hPoint (q : ℝ) : U (q - t) (U t v) = U q v := by
    have h := DFunLike.congr_fun (facePassivePath_add F hu hOrtho J (q - t) t) v
    simpa only [LinearIsometryEquiv.trans_apply, sub_add_cancel] using h
  have hEq : ((fun q => U q (U t v)) ∘ fun q : ℝ => q - t) = fun q => U q v := funext hPoint
  change HasDerivAt ((fun q => U q (U t v)) ∘ fun q : ℝ => q - t)
    ((1 : ℝ) • (Complex.I • O (U t v))) t at hShift
  rwa [hEq, one_smul] at hShift

/-- Attach the ordinary representative and its derivative to the existing
clipped-comparison input. The replacement estimates are explicit inputs. -/
def faceFixedCutSwapGenerator_of_ordinary {U : ℝ → Unitary Y Y} {P : Op Y} {K : ℕ → Op Y}
    {η : ℝ} (O T : Op Y) (hO : IsSelfAdjoint O)
    (hDeriv : ∀ v, P v = v → ∀ t, HasDerivAt (fun q => U q v) (Complex.I • O (U t v)) t)
    (hError : ∀ v, P v = v → ‖O v - T v‖ ≤ η * ‖v‖)
    (hLimit : ∀ v, P v = v → Tendsto (fun n => K n v) atTop (𝓝 (T v)))
    (hBound : ∃ M ≥ 0, ∀ n v, P v = v → ‖K n v - T v‖ ≤ M * ‖v‖) :
    FaceFixedCutSwapGenerator U P K η where
  ordinary := O
  ordinarySelfAdjoint := hO
  replacement := T
  derivative := hDeriv
  weightedError := hError
  clipLimit := hLimit
  clipBound := hBound

end QG.Scalar.Laboratory
