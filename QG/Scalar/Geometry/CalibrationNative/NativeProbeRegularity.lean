import QG.Scalar.Geometry.CalibrationNative.NativeStageDifferentiation
import QG.Scalar.Geometry.CalibrationNative.NativePlaneLocality
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! Compact frequency support gives the native probe and mesh regularity
required for the differentiated area-six integral. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology FourierTransform ComplexConjugate
namespace QG.Scalar.Geometry.NativeProbeRegularity
open ScalarModel ScalarModel.BH Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open NativeStageDifferentiation NativePlaneLocality

open private pair_translate_fourier probe_pair_project from QG.Scalar.Geometry.Radial.Mesh.RadialStageTube
open private amplitude_translated amplitude_sum from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

private def spectralPair (f z : Amp) (k : Space3) : ℂ :=
  ∑ c : Component, conj (f k c) * z k c

theorem translatedPair_moment {f z : Amp} (hf : Amplitude f) (hz : Amplitude z)
    {B : ℝ} (hBand : ∀ k, B < ‖k‖ → f k = 0) (m : ℕ) :
    let F := fun k : Space3 => ‖k‖^m * ‖spectralPair f z k‖
    (Integrable F) ∧ (∫ k, F k) ≤ B^m * ∫ k, ‖spectralPair f z k‖ := by
  have hI : Integrable (spectralPair f z) := amplitude_integrable hf hz
  have hPt (k : Space3) : ‖k‖^m * ‖spectralPair f z k‖ ≤
      B^m * ‖spectralPair f z k‖ := by
    by_cases h : B < ‖k‖
    · simp [spectralPair, hBand k h]
    · exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg k) (le_of_not_gt h) m) (norm_nonneg _)
  have hDom := hI.norm.const_mul (B^m)
  have hInt : Integrable (fun k : Space3 => ‖k‖^m * ‖spectralPair f z k‖) := by
    apply hDom.mono' ((continuous_norm.pow m).aestronglyMeasurable.mul hI.norm.aestronglyMeasurable)
    exact ae_of_all _ fun k => by
      change ‖‖k‖^m * ‖spectralPair f z k‖‖ ≤ B^m * ‖spectralPair f z k‖
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg k) m) (norm_nonneg _))]
      exact hPt k
  exact ⟨hInt, (integral_mono hInt hDom hPt).trans_eq (integral_const_mul _ _)⟩

theorem pair_translate_contDiff_of_band {f z : Amp} (hf : Amplitude f) (hz : Amplitude z)
    {B : ℝ} (hBand : ∀ k, B < ‖k‖ → f k = 0) (k : ℕ) :
    ContDiff ℝ k (fun y => pairAmp f (DS.translate y z)) := by
  simp_rw [pair_translate_fourier]
  have hF : ContDiff ℝ k (𝓕 (spectralPair f z)) :=
    Real.contDiff_fourier fun m _ => (translatedPair_moment hf hz hBand m).1
  exact hF.comp (contDiff_id.const_smul ((2 * Real.pi)⁻¹))

private theorem pair_real_smul_right (a : ℝ) (f z : Amp) :
    pairAmp f (a • z) = a • pairAmp f z := pair_smul_right (a : ℂ) f z

private theorem scalar_affine {n : ℕ} (w : Amp) (v : Fin n → Amp) (p : Fin n → ℝ) :
    scalar (w + ∑ i, p i • v i) = scalar w + ∑ i, p i • scalar (v i) := by
  funext k c
  cases c <;> simp [scalar, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, sc]

private theorem pair_translate_affine {f w : Amp} (hf : Amplitude f) (hw : Amplitude w)
    {n : ℕ} {v : Fin n → Amp} (hv : ∀ i, Amplitude (v i)) (p : Fin n → ℝ) (a : Space3) :
    pairAmp f (DS.translate a (w + ∑ i, p i • v i)) =
      pairAmp f (DS.translate a w) + ∑ i, p i • pairAmp f (DS.translate a (v i)) := by
  have hLin : DS.translate a (w + ∑ i, p i • v i) =
      DS.translate a w + ∑ i, p i • DS.translate a (v i) := by
    funext k c
    simp only [DS.translate, Pi.smul_apply, Pi.add_apply, Finset.sum_apply,
      Complex.real_smul, smul_eq_mul, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hLin, pair_add_right (amplitude_translated hw a) _ hf]
  · congr 1
    classical
    have h (s : Finset (Fin n)) :
        pairAmp f (∑ i ∈ s, p i • DS.translate a (v i)) =
          ∑ i ∈ s, p i • pairAmp f (DS.translate a (v i)) := by
      induction s using Finset.induction_on with
      | empty => simp [pairAmp]
      | insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi, pair_add_right _ _ hf, ih, pair_real_smul_right]
          · exact amplitude_smul (p i : ℂ) (amplitude_translated (hv i) a)
          · exact amplitude_sum _ _ fun l _ =>
              amplitude_smul (p l : ℂ) (amplitude_translated (hv l) a)
    exact h _
  · exact amplitude_sum _ _ fun i _ =>
      amplitude_smul (p i : ℂ) (amplitude_translated (hv i) a)

private theorem affine_pair_translate_contDiff {f w : Amp} (hf : Amplitude f) (hw : Amplitude w)
    {B : ℝ} (hBand : ∀ k, B < ‖k‖ → f k = 0)
    {n : ℕ} {v : Fin n → Amp} (hv : ∀ i, Amplitude (v i)) (k : ℕ) :
    ContDiff ℝ k (fun p : (Fin n → ℝ) × Space3 =>
      pairAmp f (DS.translate p.2 (w + ∑ i, p.1 i • v i))) := by
  simp_rw [pair_translate_affine hf hw hv]
  have h (z : Amp) (hz : Amplitude z) : ContDiff ℝ k
      (fun p : (Fin n → ℝ) × Space3 => pairAmp f (DS.translate p.2 z)) :=
    (pair_translate_contDiff_of_band hf hz hBand k).comp contDiff_snd
  exact (h w hw).add (ContDiff.sum fun i _ =>
    ((contDiff_apply ℝ ℝ i).comp contDiff_fst).smul (h _ (hv i)))

variable {s : Schedule} {j : ℕ}

theorem affine_outerPower_contDiff (S : Stage s j) {w : Amp} (hw : Amplitude w)
    {n : ℕ} {v : Fin n → Amp} (hv : ∀ i, Amplitude (v i)) (k : ℕ) :
    ContDiff ℝ k (outerPower S (fun p : Fin n → ℝ => w + ∑ i, p i • v i)) := by
  change ContDiff ℝ k (fun p : (Fin n → ℝ) × Space3 =>
    probePower S.probe (DS.translate p.2 (w + ∑ i, p.1 i • v i)))
  simp only [probePower]
  refine ContDiff.sum fun i _ => ?_
  have hAnn := (S.probes i).1
  obtain ⟨a, b, _, _, hs⟩ := hAnn.2.2
  let E := Fin n → ℝ
  have hBand (x : Space3) (hx : b < ‖x‖) : S.probe i x = 0 :=
    hs x fun h => (not_le_of_gt hx) h.2
  have hEq (p : E × Space3) : scalar (DS.translate p.2 (w + ∑ l, p.1 l • v l)) =
      DS.translate p.2 (scalar w + ∑ l, p.1 l • scalar (v l)) := by
    rw [scalar_translate, scalar_affine]
  simp_rw [hEq]
  exact (affine_pair_translate_contDiff hAnn.1 (amplitude_scalar_part hw)
    hBand (fun l => amplitude_scalar_part (hv l)) k).norm_sq ℂ

theorem affine_projectedPower_contDiff (S : Stage s j) {w : Amp} (hw : Amplitude w)
    {n : ℕ} {v : Fin n → Amp} (hv : ∀ i, Amplitude (v i)) (k : ℕ) :
    ContDiff ℝ k (projectedPower S (fun p : Fin n → ℝ => w + ∑ i, p i • v i)) := by
  change ContDiff ℝ k (fun p : (Fin n → ℝ) × Space3 =>
    probePower S.probe (S.project (DS.translate p.2 (w + ∑ i, p.1 i • v i))))
  simp only [probePower]
  refine ContDiff.sum fun i _ => ?_
  simp_rw [probe_pair_project S (S.probe i) _ (S.probes i).1.1]
  apply ContDiff.norm_sq ℂ
  refine ContDiff.sum fun l _ =>
    (ContDiff.sum fun a _ => contDiff_const.mul ?_).mul contDiff_const
  have hBand (x : Space3) (hx : 2*s.band j < ‖x‖) : S.modes.b a x = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h => (not_le_of_gt hx) ?_
    have hBall := S.modesBand a h
    simpa using hBall
  exact affine_pair_translate_contDiff (S.modes.valid a) hw hBand hv k

/-- The translated integral has the derivative order supplied by the
regular radial ratio on this exact native annular germ. -/
theorem nativePlane_fitted_contDiffAt (S : Stage s j) {R : ℝ} (hR : 0 < R) {y : Amp}
    (hy : Amplitude (toAmp units y)) {n : ℕ} {v : Fin n → Amp}
    (hv : ∀ i, Annular (v i)) (hValid : S.valid)
    {ρ : (Fin n → ℝ) × Space3 → ℝ}
    (hRatio : ∀ᶠ p in 𝓝 (0 : Fin n → ℝ), ∀ a,
      S.edge < projectedPower S (nativePlane R j y v) (p, a) →
      let q := S.project (DS.translate a (nativePlane R j y v p))
      q ∈ S.tube ∧ ρ (p, a) = S.six q / normalization S.probe S.cutoff q)
    (k : ℕ) (hSmooth : ContDiff ℝ k ρ) :
    ContDiffAt ℝ k (fun p => S.fitted (nativePlane R j y v p)) 0 := by
  have hBase := amplitude_native hR j hy
  have hV (i : Fin n) := amplitude_native_direction hR j (hv i).1
  have hPlane : nativePlane R j y v =
      (fun p => native R j y + ∑ i, p i • native R j (toEnergy units (v i))) :=
    funext (nativePlane_eq_affine R j y v)
  apply fitted_contDiffAt S (nativePlane_amplitude hR j hy (fun i => (hv i).1) 0)
    hValid (nativePlane_scalar_L2_germ hR j hy hv) hRatio k _ _ hSmooth
  · rw [hPlane]
    exact affine_outerPower_contDiff S hBase hV k
  · rw [hPlane]
    exact affine_projectedPower_contDiff S hBase hV k

end QG.Scalar.Geometry.NativeProbeRegularity
