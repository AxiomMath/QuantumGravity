import QG.Scalar.Scattering.AnnularFrames.CellAnnularRegularWindows
import QG.Scalar.Scattering.AnnularFrames.CellAnnularRegularReversal
import QG.Scalar.Scattering.AnnularFrames.CellAnnularDiffuseCuts
import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleScreenClosed
import QG.Scalar.Scattering.AnnularFrames.CellAnnularBodyBoseNormalization
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Real regular copies in the physical screened rest cuts. -/

noncomputable section
open Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson QG.Scalar.Binding

open private halfTurn_sq from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleSpinChart
open private tripleSpinRotate_smul from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleScreenLp

set_option maxHeartbeats 800000

private def tripleWindowColumn (b odd : Bool) {s : Set (sortedTriplePieceLengths b)}
    (hs : MeasurableSet s) (d : sortedTriplePieceLengths b) : FixedTotalSpin 1 :=
  s.indicator (fun _ => (tripleWindowNorm b odd hs)⁻¹ • tripleBodyColumn odd) d

private theorem tripleWindowColumn_mate (b odd : Bool) {s : Set (sortedTriplePieceLengths b)}
    (hs : MeasurableSet s) (d : sortedTriplePieceLengths b) (a : ℂ) :
    tripleSpinRotate vacancyFrameHalfTurn
      (WithLp.toLp 2 (fun i => conj ((a • tripleWindowColumn b odd hs d).ofLp i))) =
      conj a • tripleWindowColumn b odd hs d := by
  have h (a : ℂ) : (WithLp.toLp 2 (fun i => conj ((a • tripleBodyColumn odd).ofLp i)) :
      FixedTotalSpin 1) = conj a • tripleBodyColumn odd := by
    apply WithLp.ofLp_injective 2
    funext i
    simp [tripleBodyColumn_reality]
  by_cases hd : d ∈ s
  · simp only [tripleWindowColumn, Set.indicator_of_mem hd, RCLike.real_smul_eq_coe_smul (K := ℂ),
      smul_smul]
    have hc (r : ℝ) : conj (RCLike.ofReal (K := ℂ) r) = RCLike.ofReal (K := ℂ) r :=
      Complex.conj_ofReal r
    rw [h, tripleSpinRotate_smul, tripleBodyColumn_halfTurn, map_mul, hc]
  · rw [tripleWindowColumn, Set.indicator_of_notMem hd, smul_zero, smul_zero]
    apply WithLp.ofLp_injective 2
    funext i
    simp [tripleSpinRotate, BindingSourceRotation.spinMix]

private theorem tripleWindowColumn_sign (b odd : Bool) {s : Set (sortedTriplePieceLengths b)}
    (hs : MeasurableSet s) (d : sortedTriplePieceLengths b) (a : ℂ) (i : Spins 3) :
    RowSign.weight i * (a • tripleWindowColumn b odd hs d).ofLp i =
      (if odd then (-1 : ℂ) else 1) * (a • tripleWindowColumn b odd hs d).ofLp i := by
  by_cases hd : d ∈ s
  · simp only [tripleWindowColumn, Set.indicator_of_mem hd, RCLike.real_smul_eq_coe_smul (K := ℂ),
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm (RowSign.weight i), mul_left_comm (if odd then (-1 : ℂ) else 1),
      mul_left_comm (RowSign.weight i), mul_left_comm (if odd then (-1 : ℂ) else 1),
      tripleBodyColumn_parity]
  · simp [tripleWindowColumn, hd]

/-- Composition with the Haar phase change puts the physical reversal
on this window in the ordinary conjugation form. -/
def tripleWindowRealEmbedding (b odd : Bool) {s : Set (sortedTriplePieceLengths b)}
    (hs : MeasurableSet s) (hp : 0 < sortedTriplePieceLengthMeasure b s) :
    RotationWaves ℂ →ₗᵢ[ℂ] TripleBodyScreenLp b :=
  (tripleWindowEmbedding b odd hs hp).comp (regularReversalPhase vacancyFrameHalfTurn halfTurn_sq).toLinearIsometry

theorem tripleWindowRealEmbedding_rotation (b odd : Bool) {s : Set (sortedTriplePieceLengths b)}
    (hs : MeasurableSet s) (hp : 0 < sortedTriplePieceLengthMeasure b s)
    (h : VacancySO3) (f : RotationWaves ℂ) :
    ⇑(tripleWindowRealEmbedding b odd hs hp (regularComplexRotation h f)).val
      =ᵐ[tripleCoefficientMeasure b] fun z =>
        (tripleWindowRealEmbedding b odd hs hp f).val (h⁻¹ * z.1, z.2) := by
  let w := regularReversalPhase vacancyFrameHalfTurn halfTurn_sq f
  have hleft := measurePreserving_mul_left vacancySO3Haar h⁻¹
  have hprod := hleft.prod (MeasurePreserving.id (sortedTriplePieceLengthMeasure b))
  change ⇑(tripleWindowEmbedding b odd hs hp
      (regularReversalPhase vacancyFrameHalfTurn halfTurn_sq (regularComplexRotation h f))).val
    =ᵐ[tripleCoefficientMeasure b] fun z => (tripleWindowEmbedding b odd hs hp w).val (h⁻¹ * z.1, z.2)
  rw [regularReversalPhase_rotation]
  filter_upwards [ae_tripleWindowEmbedding b odd hs hp (regularComplexRotation h w),
    hprod.quasiMeasurePreserving.ae (ae_tripleWindowEmbedding b odd hs hp w),
    (Measure.quasiMeasurePreserving_fst (ν := sortedTriplePieceLengthMeasure b)).ae
      (ae_regularComplexRotation h w)] with z hz hz' hr
  rw [hz]
  exact congrArg (· • tripleWindowColumn b odd hs z.2) hr |>.trans hz'.symm

theorem tripleWindowRealEmbedding_reversal (b odd : Bool) {s : Set (sortedTriplePieceLengths b)}
    (hs : MeasurableSet s) (hp : 0 < sortedTriplePieceLengthMeasure b s) (f : RotationWaves ℂ) :
    ⇑(tripleWindowRealEmbedding b odd hs hp (regularConjugation f)).val
      =ᵐ[tripleCoefficientMeasure b] fun z => tripleSpinRotate vacancyFrameHalfTurn
        (WithLp.toLp 2 (fun i => conj ((tripleWindowRealEmbedding b odd hs hp f).val
          (z.1 * vacancyFrameHalfTurn, z.2)).ofLp i)) := by
  let k := vacancyFrameHalfTurn
  let w := regularReversalPhase k halfTurn_sq f
  have hright := regularHaar_right k
  have hprod := hright.prod (MeasurePreserving.id (sortedTriplePieceLengthMeasure b))
  have hfst := Measure.quasiMeasurePreserving_fst (μ := vacancySO3Haar) (ν := sortedTriplePieceLengthMeasure b)
  change ⇑(tripleWindowEmbedding b odd hs hp (regularReversalPhase k halfTurn_sq
      (regularConjugation f))).val =ᵐ[tripleCoefficientMeasure b] _
  rw [← regularReversalPhase_conjugation]
  filter_upwards [ae_tripleWindowEmbedding b odd hs hp (regularRightInvolution k halfTurn_sq (regularConjugation w)),
    hprod.quasiMeasurePreserving.ae (ae_tripleWindowEmbedding b odd hs hp w),
    hfst.ae (ae_regularRightInvolution k halfTurn_sq (regularConjugation w)),
    hfst.ae (hright.quasiMeasurePreserving.ae (ae_regularConjugation w))]
    with z hz hz' hr hc
  change _ = tripleSpinRotate k (WithLp.toLp 2 (fun i => conj
    ((tripleWindowEmbedding b odd hs hp w).val (z.1 * k, z.2)).ofLp i))
  change (tripleWindowEmbedding b odd hs hp w).val (z.1 * k, z.2) =
    w (z.1 * k) • tripleWindowColumn b odd hs z.2 at hz'
  rw [hz, hz']
  change regularRightInvolution k halfTurn_sq (regularConjugation w) z.1 • tripleWindowColumn b odd hs z.2 = _
  rw [show regularRightInvolution k halfTurn_sq (regularConjugation w) z.1 = _ from hr,
    show regularConjugation w (z.1 * k) = _ from hc]
  exact (tripleWindowColumn_mate b odd hs z.2 (w (z.1 * k))).symm

theorem tripleWindowRealEmbedding_parity (b odd : Bool) {s : Set (sortedTriplePieceLengths b)}
    (hs : MeasurableSet s) (hp : 0 < sortedTriplePieceLengthMeasure b s) (f : RotationWaves ℂ) :
    ∀ᵐ z ∂tripleCoefficientMeasure b, ∀ i,
      RowSign.weight i * ((tripleWindowRealEmbedding b odd hs hp f).val z).ofLp i =
        (if odd then (-1 : ℂ) else 1) * ((tripleWindowRealEmbedding b odd hs hp f).val z).ofLp i := by
  let w := regularReversalPhase vacancyFrameHalfTurn halfTurn_sq f
  filter_upwards [ae_tripleWindowEmbedding b odd hs hp w] with z hz i
  change RowSign.weight i * ((tripleWindowEmbedding b odd hs hp w).val z).ofLp i =
    _ * ((tripleWindowEmbedding b odd hs hp w).val z).ofLp i
  rw [hz]
  exact tripleWindowColumn_sign b odd hs z.2 (w z.1) i

private theorem tripleWindowRealFamily (b odd : Bool)
    {s : ℕ → Set (sortedTriplePieceLengths b)} (hs : ∀ n, MeasurableSet (s n))
    (hp : ∀ n, 0 < sortedTriplePieceLengthMeasure b (s n)) (hd : Pairwise (Disjoint on s)) :
    OrthogonalFamily ℂ (fun _ : ℕ => RotationWaves ℂ)
      (fun n => tripleWindowRealEmbedding b odd (hs n) (hp n)) := by
  intro i j hij f g
  exact tripleWindowEmbedding_orthogonal b odd (hd hij) (hs i) (hs j) (hp i) (hp j) _ _

/-- Countably many real regular copies on disjoint length windows in a
fixed scalar-parity class of either cut. -/
def tripleWindowRealSumEmbedding (b odd : Bool)
    {s : ℕ → Set (sortedTriplePieceLengths b)} (hs : ∀ n, MeasurableSet (s n))
    (hp : ∀ n, 0 < sortedTriplePieceLengthMeasure b (s n)) (hd : Pairwise (Disjoint on s)) :
    lp (fun _ : ℕ => RotationWaves ℂ) 2 →ₗᵢ[ℂ] TripleBodyScreenLp b :=
  (tripleWindowRealFamily b odd hs hp hd).linearIsometry

theorem tripleWindowRealSumEmbedding_single (b odd : Bool)
    {s : ℕ → Set (sortedTriplePieceLengths b)} (hs : ∀ n, MeasurableSet (s n))
    (hp : ∀ n, 0 < sortedTriplePieceLengthMeasure b (s n)) (hd : Pairwise (Disjoint on s))
    (n : ℕ) (f : RotationWaves ℂ) :
    tripleWindowRealSumEmbedding b odd hs hp hd (lp.single 2 n f) =
      tripleWindowRealEmbedding b odd (hs n) (hp n) f :=
  (tripleWindowRealFamily b odd hs hp hd).linearIsometry_apply_single f

theorem exists_tripleWindowRealSumEmbedding (b odd : Bool) :
    ∃ s : ℕ → Set (sortedTriplePieceLengths b), ∃ hs : ∀ n, MeasurableSet (s n),
      ∃ hp : ∀ n, 0 < sortedTriplePieceLengthMeasure b (s n), ∃ _hd : Pairwise (Disjoint on s),
        ∃ J : lp (fun _ : ℕ => RotationWaves ℂ) 2 →ₗᵢ[ℂ] TripleBodyScreenLp b,
          ∀ n f, J (lp.single 2 n f) = tripleWindowRealEmbedding b odd (hs n) (hp n) f := by
  obtain ⟨s, hs, hp, hd⟩ := exists_sortedTripleLength_windows b
  exact ⟨s, hs, hp, hd, tripleWindowRealSumEmbedding b odd hs hp hd,
    tripleWindowRealSumEmbedding_single b odd hs hp hd⟩

/-- The normalized Hilbert sum, transported through all six Bose labels of
the physical cut. Scalar parity is fixed by the selected spin column. -/
def triplePhysicalRegularEmbedding (b odd : Bool)
    {s : ℕ → Set (sortedTriplePieceLengths b)} (hs : ∀ n, MeasurableSet (s n))
    (hp : ∀ n, 0 < sortedTriplePieceLengthMeasure b (s n)) (hd : Pairwise (Disjoint on s)) :
    lp (fun _ : ℕ => RotationWaves ℂ) 2 →ₗᵢ[ℂ] triplePhysicalBoseSpace b :=
  (triplePhysicalBodyEquiv b).toLinearIsometry.comp
    ((tripleBoseBodyNormalization b).comp (tripleWindowRealSumEmbedding b odd hs hp hd))

end QG.Scalar.Scattering.AnnularFrame
