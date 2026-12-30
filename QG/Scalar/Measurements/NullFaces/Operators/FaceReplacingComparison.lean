import QG.Scalar.Measurements.NullFaces.Operators.FaceDyadicOrdinary
import QG.Scalar.Measurements.NullFaces.Operators.FaceReplacingProduct
import QG.Scalar.Measurements.NullFaces.Operators.FaceClippedWriter

/-! Use the actual separated products to supply both clipping premises
on the same conserved cut as the ordinary passive generator. -/

noncomputable section
open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson QG.Recognition QG.Witness

variable {H K Y : Hilbert} {μ : Type}

/-- The uniform vector estimate on the cut is exactly the operator-norm
bound after composing with the cut projection. -/
theorem faceWeightedCut_error_iff (P O T : Op Y) (hP : IsStarProjection P) {η : ℝ} (hη : 0 ≤ η) :
    (∀ v, P v = v → ‖O v - T v‖ ≤ η * ‖v‖) ↔ ‖(O - T) * P‖ ≤ η := by
  constructor
  · intro h
    apply ContinuousLinearMap.opNorm_le_bound _ hη
    intro v
    rw [mul_apply_eq_comp, sub_apply]
    have hv : P (P v) = P v := DFunLike.congr_fun hP.1 v
    have hp : ‖P v‖ ≤ ‖v‖ := (P.le_opNorm v).trans
      (mul_le_of_le_one_left (norm_nonneg v) (hP.norm_le _))
    exact (h (P v) hv).trans (mul_le_mul_of_nonneg_left hp hη)
  · intro h v hv
    have he := (((O - T) * P).le_opNorm v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg v))
    rwa [mul_apply_eq_comp, hv, sub_apply] at he

/-- The weighted comparison is stated for the graph output of each physical
unclipped quadrature product. The clipping premises follow from those
graphs and their fixed-family cut bounds. -/
def faceFixedCutSwapGenerator_of_productGraphs (J : Split H K Y)
    (terms : Finset μ) (left : μ → Spectrum H) (right : μ → Spectrum K) (coeff : μ → ℝ)
    (U : ℝ → Unitary Y Y) (P : Op Y) (hP : P * P = P) (O : Op Y) (hO : IsSelfAdjoint O)
    (hDerivative : ∀ v, P v = v → ∀ t, HasDerivAt (fun q => U q v) (Complex.I • O (U t v)) t)
    (hProducts : ∀ i : terms, ∃ M ≥ 0, ∀ v, P v = v →
      ∃ z, ScalarModel.Graph ((faceJointQuadratureSpectrum J (left i) (right i)).mult faceQuadratureProduct) v z ∧
        ‖z‖ ≤ M * ‖v‖)
    {η : ℝ} (hWeighted : ∀ v, P v = v → ∀ z : terms → Y.E,
      (∀ i : terms, ScalarModel.Graph ((faceJointQuadratureSpectrum J (left i) (right i)).mult
        faceQuadratureProduct) v (z i)) →
      ‖O v - ∑ i : terms, (coeff i : ℂ) • z i‖ ≤ η * ‖v‖) :
    FaceFixedCutSwapGenerator U P (fun n => faceClippedGenerator J terms left right coeff n) η := by
  let witness := faceClippedGenerator_of_productGraphs J terms left right coeff P hP hProducts
  let W := witness.choose
  let T : Op Y := ∑ i : terms, (coeff i : ℂ) • W i
  have h := witness.choose_spec
  have hError (v : Y.E) (hv : P v = v) : ‖O v - T v‖ ≤ η * ‖v‖ := by
    simpa only [T, sum_apply, smul_apply] using hWeighted v hv (fun i => W i v) (fun i => h.1 i v hv)
  exact faceFixedCutSwapGenerator_of_ordinary O T hO hDerivative hError h.2.1 h.2.2

variable {hbar : ℝ} {ι : Type} {u : ι → Amp} {s : Finset ι}

/-- When the supplied replacing spectra are the physical Weyl quadratures,
the separated product estimates give the native writer comparison on the
same combined `2D` cut used for the ordinary derivative. -/
def facePassiveUnusedMode_of_replacingProducts
    (F : Fock H hbar) (hu : ∀ i, Amplitude (u i))
    (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
    (J : Split H (faceSelectedFock F u s) Y) (A₀ : Between H (joint H ℕ)) (hA₀ : ‖A₀‖ ≤ 1)
    (C : Spectrum Y) {D : ℝ} (hD : 0 ≤ D) (v : (joint H ℕ).E) (hv : ‖v‖ ≤ 1)
    (terms : Finset μ) (left : μ → Spectrum H) (right : μ → Spectrum (faceSelectedFock F u s))
    (coeff : μ → ℝ) (W : Set (Unitary H H))
    (hEntries : ∀ j, faceWriterEntry A₀ j ∈ generated (unitaryOp '' W))
    (hWeyl : ∀ i ∈ terms, ∀ U ∈ W, ∀ t, Commute ((left i).bounded (wave t)) (unitaryOp U))
    (hComm : ∀ θ E, MeasurableSet E → ∀ v : Y.E,
      C.P E (facePassivePath F hu hOrtho J θ v) = facePassivePath F hu hOrtho J θ (C.P E v))
    (hEntry : ∀ θ D' (x : H.E),
      let z := faceAuxiliaryInput F J (F.energy.P (Iic D') x)
      C.P (Iic (2 * D')) (facePassivePath F hu hOrtho J θ z) =
        facePassivePath F hu hOrtho J θ z)
    (O : Op Y) (hO : IsSelfAdjoint O)
    (hDerivative : ∀ x, C.P (Iic (2 * D)) x = x → ∀ t,
      HasDerivAt (fun q => facePassivePath F hu hOrtho J q x)
        (Complex.I • O (facePassivePath F hu hOrtho J t x)) t)
    (hProducts : ∀ i : terms, ∃ M ≥ 0, ∀ x, C.P (Iic (2 * D)) x = x →
      ∃ z, ScalarModel.Graph ((faceJointQuadratureSpectrum J (left i) (right i)).mult faceQuadratureProduct) x z ∧
        ‖z‖ ≤ M * ‖x‖)
    {η : ℝ} (hη : 0 ≤ η)
    (hWeighted : ∀ x, C.P (Iic (2 * D)) x = x → ∀ z : terms → Y.E,
      (∀ i : terms, ScalarModel.Graph ((faceJointQuadratureSpectrum J (left i) (right i)).mult
        faceQuadratureProduct) x (z i)) →
      ‖O x - ∑ i : terms, (coeff i : ℂ) • z i‖ ≤ η * ‖x‖) :
    FaceUnusedModeComparison (H := H) (K := joint H ℕ) A₀ F.o (amplify ℕ (F.energy.P (Iic D)) v)
      (amplify ℕ (faceFamilyOccupation F u s)) ((Real.pi / 2) * η) := by
  let P := C.P (Iic (2 * D))
  have hP : P * P = P := by
    change C.P (Iic (2 * D)) * C.P (Iic (2 * D)) = C.P (Iic (2 * D))
    simpa only [inter_self] using (C.inter (Iic (2 * D)) (Iic (2 * D)) measurableSet_Iic measurableSet_Iic).symm
  let G := faceFixedCutSwapGenerator_of_productGraphs J terms left right coeff
    (facePassivePath F hu hOrtho J) P hP O hO hDerivative hProducts hWeighted
  exact facePassiveUnusedMode_of_clippedGenerator F hu hOrtho J A₀ hA₀ C hD v hv
    terms left right coeff W hEntries hWeyl hComm hEntry hη G

end QG.Scalar.Laboratory
