import QG.Scalar.Measurements.NullFaces.Operators.FaceCombinedEnergy
import QG.Scalar.Measurements.NullFaces.Operators.FaceAuxiliaryWriter
import QG.Scalar.Measurements.NullFaces.Operators.FaceExteriorWriter
import QG.Scalar.Fields.Occupation.LocalizerSum
import QG.Witness.MatrixEntries

/-! Finite sums of separately clipped system and auxiliary quadratures. -/

noncomputable section

open MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Recognition QG.Witness

variable {H A Y : Hilbert} {ι : Type}

def faceSignedClamp (L x : ℝ) : ℂ :=
  (max (-L) (min L x) : ℝ)

theorem faceSignedClamp_borel {L : ℝ} (hL : 0 ≤ L) : IsBoundedBorel (faceSignedClamp L) := by
  refine ⟨by unfold faceSignedClamp; fun_prop, L, fun x => ?_⟩
  rw [faceSignedClamp, Complex.norm_real, Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left .., max_le (by linarith) (min_le_left ..)⟩

def faceSpectralClamp (S : Spectrum H) (L : ℝ) : Op H :=
  S.bounded (faceSignedClamp L)

theorem faceSpectralClamp_selfAdjoint (S : Spectrum H) {L : ℝ} (hL : 0 ≤ L) :
    IsSelfAdjoint (faceSpectralClamp S L) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', faceSpectralClamp, boundedAdj S (faceSignedClamp_borel hL)]
  congr 1
  funext x
  exact Complex.conj_ofReal _

private theorem faceTensorLegs_commute (J : Split H A Y) (P : Op H) (Q : Op A) :
    Commute (J.left.pull P) (J.right.pull Q) := by
  apply onTotal (pairTotal J)
  rintro ⟨x,a⟩
  simp only [mul_apply_eq_comp, J.first, J.second]

/-- Each summand multiplies one clipped system quadrature and one clipped
auxiliary quadrature, then applies its real coefficient. -/
def faceClippedGenerator (J : Split H A Y) (s : Finset ι)
    (P : ι → Spectrum H) (Q : ι → Spectrum A) (r : ι → ℝ) (L : ℝ) : Op Y :=
  ∑ i ∈ s, (r i : ℂ) •
    (J.left.pull (faceSpectralClamp (P i) L) * J.right.pull (faceSpectralClamp (Q i) L))

theorem faceClippedGenerator_selfAdjoint (J : Split H A Y) (s : Finset ι)
    (P : ι → Spectrum H) (Q : ι → Spectrum A) (r : ι → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    IsSelfAdjoint (faceClippedGenerator J s P Q r L) := by
  rw [IsSelfAdjoint, faceClippedGenerator, star_sum]
  apply Finset.sum_congr rfl
  intro i hi
  let X := J.left.pull (faceSpectralClamp (P i) L)
  let Z := J.right.pull (faceSpectralClamp (Q i) L)
  have hX : X.adjoint = X := by
    change (J.left.pull _).adjoint = _
    rw [← pullAdjoint, (faceSpectralClamp_selfAdjoint (P i) hL).adjoint_eq]
  have hZ : Z.adjoint = Z := by
    change (J.right.pull _).adjoint = _
    rw [← pullAdjoint, (faceSpectralClamp_selfAdjoint (Q i) hL).adjoint_eq]
  change star ((r i : ℂ) • (X * Z)) = _
  simp only [star_smul, star_mul, Complex.star_def,
    Complex.conj_ofReal]
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint, hX, hZ,
    (faceTensorLegs_commute J (faceSpectralClamp (P i) L) (faceSpectralClamp (Q i) L)).eq]

theorem faceClippedGenerator_pair (J : Split H A Y) (s : Finset ι)
    (P : ι → Spectrum H) (Q : ι → Spectrum A) (r : ι → ℝ) (L : ℝ) (v : H.E) (a : A.E) :
    faceClippedGenerator J s P Q r L (J.pair v a) =
      ∑ i ∈ s, (r i : ℂ) • J.pair (faceSpectralClamp (P i) L v) (faceSpectralClamp (Q i) L a) := by
  simp only [faceClippedGenerator, sum_apply, smul_apply, mul_apply_eq_comp,
    J.first, J.second]

/-- Intertwining the spectral cuts of the replacing system quadratures
is sufficient for the entire amplified clipped generator to intertwine. -/
theorem faceClippedGenerator_writer (J : Split H A Y) (A₀ : Between H (joint H ℕ))
    (s : Finset ι) (P : ι → Spectrum H) (Q : ι → Spectrum A) (r : ι → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hP : ∀ i ∈ s, ∀ j E, MeasurableSet E → Commute (faceWriterEntry A₀ j) ((P i).P E)) :
    ∀ v : Y.E, amplify ℕ (faceClippedGenerator J s P Q r L) (faceAuxiliaryWriter J A₀ v) =
      faceAuxiliaryWriter J A₀ (faceClippedGenerator J s P Q r L v) := by
  let G := faceClippedGenerator J s P Q r L
  let V := faceAuxiliaryWriter J A₀
  have h : (amplify ℕ G).comp V = V.comp G := by
    apply onTotal (pairTotal J)
    rintro ⟨x,a⟩
    change amplify ℕ G (faceAuxiliaryWriter J A₀ (J.pair x a)) =
      V (faceClippedGenerator J s P Q r L (J.pair x a))
    rw [faceAuxiliaryWriter_pair, faceClippedGenerator_pair, map_sum]
    apply lp.ext
    funext j
    change G (J.pair (A₀ x j) a) = _
    simp only [G, faceClippedGenerator_pair, V, map_smul, faceAuxiliaryWriter_pair, lp.coeFn_sum,
      Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, amplifyApply]
    apply Finset.sum_congr rfl
    intro i hi
    have hEntry := QG.Scalar.Fields.bounded_commutes_of_events (P i) (faceWriterEntry A₀ j)
      (hP i hi j) (faceSignedClamp_borel hL)
    have hEq : A₀ (faceSpectralClamp (P i) L x) j = faceSpectralClamp (P i) L (A₀ x j) :=
      DFunLike.congr_fun hEntry.eq x
    rw [hEq]
    rfl
  exact DFunLike.congr_fun h

end QG.Scalar.Laboratory
