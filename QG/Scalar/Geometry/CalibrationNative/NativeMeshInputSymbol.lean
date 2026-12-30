import QG.Scalar.Geometry.CalibrationNative.NativeCompactSymbol
import QG.Scalar.Geometry.CalibrationNative.NativeAntiWickCoherent
import QG.Scalar.Geometry.CalibrationNative.NativeProbeJetPrice

/-! The fitted fraction symbol in the coordinates before the mesh projection. -/

noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology ContDiff NNReal
namespace QG.Scalar.Geometry.NativeMeshInputSymbol

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open NativeAperture NativeAntiWickCoherent NativePlaneLocality NativeStageDifferentiation
open NativeProbeRegularity NativeRatioExtension NativeRadialRatio

open private affine_pair_translate_contDiff pair_translate_affine
  from QG.Scalar.Geometry.CalibrationNative.NativeProbeRegularity
open private normAmp_translate_exact amplitude_translated
  from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

variable {s : Schedule} {j : ℕ}

/-- The right argument of the physical finite-mesh middle is the label before
applying the matrix of the installed stage projection. -/
def projectCoefficients (S : Stage s j) (z : MeshSpace S.modes) : Coeff S :=
  S.mesh.mulVec (WithLp.ofLp z)

theorem projectCoefficients_contDiff (S : Stage s j) (k : ℕ) :
    ContDiff ℝ k (projectCoefficients S) := by
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin S.modes.d => ℂ)
  apply contDiff_pi.mpr
  intro l
  change ContDiff ℝ k (fun z : MeshSpace S.modes => ∑ i, S.mesh l i * (e z) i)
  exact ContDiff.sum fun i _ => contDiff_const.mul
    ((contDiff_apply ℝ ℂ i).comp (e.toContinuousLinearMap.restrictScalars ℝ).contDiff)

theorem affine_label_contDiff (S : Stage s j) {w : Amp} (hw : Amplitude w)
    {n : ℕ} {v : Fin n → Amp} (hv : ∀ i, Amplitude (v i)) (k : ℕ) :
    ContDiff ℝ k (fun p : (Fin n → ℝ) × Space3 =>
      label S.modes (DS.translate p.2 (w + ∑ i, p.1 i • v i))) := by
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin S.modes.d => ℂ)
  apply (e.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp
  apply contDiff_pi.mpr
  intro i
  change ContDiff ℝ k (fun p : (Fin n → ℝ) × Space3 =>
    pairAmp (S.modes.b i) (DS.translate p.2 (w + ∑ l, p.1 l • v l)))
  refine affine_pair_translate_contDiff (S.modes.valid i) hw (B := 2 * s.band j) ?_ hv k
  intro x hx
  exact image_eq_zero_of_notMem_tsupport fun h => (not_le_of_gt hx) (S.modesBand i h)

/-- A compact set in the pre-projection mesh contains all the translated labels
on the closed affine ball. The spatial translations still range over all of ℝ³. -/
theorem affine_label_compact (S : Stage s j) {w : Amp} (hw : Amplitude w)
    {n : ℕ} {v : Fin n → Amp} (hv : ∀ i, Amplitude (v i)) {d : ℝ} (hd : 0 ≤ d) :
    ∃ K : Set (MeshSpace S.modes), IsCompact K ∧
      ∀ p ∈ closedBall (0 : Fin n → ℝ) d, ∀ a : Space3,
        label S.modes (DS.translate a (w + ∑ l, p l • v l)) ∈ K := by
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin S.modes.d => ℂ)
  let C := (∑ i, normAmp (S.modes.b i)) * (normAmp w + d * ∑ l, normAmp (v l))
  have hNonneg {z : Amp} (hz : Amplitude z) : 0 ≤ normAmp z := by
    rw [← ampLp_norm hz]
    exact norm_nonneg _
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg (Finset.sum_nonneg fun i _ => hNonneg (S.modes.valid i))
      (add_nonneg (hNonneg hw) (mul_nonneg hd (Finset.sum_nonneg fun i _ => hNonneg (hv i))))
  refine ⟨e.symm '' closedBall 0 C, (isCompact_closedBall _ _).image e.symm.continuous, ?_⟩
  intro p hp a
  let z := DS.translate a (w + ∑ l, p l • v l)
  refine ⟨e (label S.modes z), mem_closedBall_zero_iff.mpr ?_, e.symm_apply_apply _⟩
  apply (pi_norm_le_iff_of_nonneg hC).mpr
  intro i
  change ‖pairAmp (S.modes.b i) (DS.translate a (w + ∑ l, p l • v l))‖ ≤ C
  rw [pair_translate_affine (S.modes.valid i) hw hv]
  have hp' := mem_closedBall_zero_iff.mp hp
  have hPair {q : Amp} (hq : Amplitude q) :
      ‖pairAmp (S.modes.b i) (DS.translate a q)‖ ≤ normAmp (S.modes.b i) * normAmp q := by
    simpa only [normAmp_translate_exact] using pair_bound (S.modes.valid i) (amplitude_translated hq a)
  refine (norm_add_le _ _).trans ((add_le_add (hPair hw) (norm_sum_le _ _)).trans ?_)
  calc
    _ ≤ normAmp (S.modes.b i) * normAmp w +
        ∑ l, d * (normAmp (S.modes.b i) * normAmp (v l)) := by
      refine add_le_add le_rfl (Finset.sum_le_sum fun l _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ((norm_le_pi_norm p l).trans hp') (hPair (hv l)) (norm_nonneg _)
        hd
    _ = normAmp (S.modes.b i) * (normAmp w + d * ∑ l, normAmp (v l)) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ C := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun i _ => hNonneg (S.modes.valid i)) (Finset.mem_univ i))
      (add_nonneg (hNonneg hw) (mul_nonneg hd (Finset.sum_nonneg fun l _ => hNonneg (hv l))))

/-- The compact symbol for quantization is a function on the pre-projection
mesh. It agrees on the full translated native germ, even when the mesh matrix
has a kernel. -/
theorem exists_native_inputSymbol (S : Stage s j) (hValid : S.valid)
    {R : ℝ} (hR : 0 < R) {y : Amp} (hy : Amplitude (toAmp units y))
    {n : ℕ} {v : Fin n → Amp} (hv : ∀ i, Annular (v i)) {d : ℝ} (hd : 0 < d) (k : ℕ)
    (hCompact : IsCompact (closure (activeCoefficients S (R := R) y v d)))
    (hChart : ∀ c ∈ closure (activeCoefficients S (R := R) y v d), ContDiffAt ℝ k (ratio S) c)
    (hTube : ∀ c ∈ closure (activeCoefficients S (R := R) y v d),
      S.edge < probePower S.probe (amplitude S c) → amplitude S c ∈ S.tube) :
    ∃ B : MeshSpace S.modes → ℝ, ContDiff ℝ k B ∧ HasCompactSupport B ∧
      (∀ m ≤ k, ∃ D : ℝ≥0, ∀ z, ‖iteratedFDeriv ℝ m B z‖ ≤ D) ∧
      ∀ p ∈ closedBall (0 : Fin n → ℝ) d, ∀ a : Space3,
        B (label S.modes (DS.translate a (nativePlane R j y v p))) =
          S.localSymbol (S.project (DS.translate a (nativePlane R j y v p))) := by
  obtain ⟨C, hC, _, hAgree, hZero, _⟩ :=
    exists_compact_localSymbol S hValid hCompact k hChart hTube
  obtain ⟨K, hK, hLabels⟩ := affine_label_compact S (amplitude_native hR j hy)
    (fun i => amplitude_native_direction hR j (hv i).1) hd.le
  have hG := hC.comp (projectCoefficients_contDiff S k)
  obtain ⟨B, hB, hBC, hEq⟩ := compact_extension_of_compact hK k
    (f := C ∘ projectCoefficients S) (fun z _ => hG.contDiffAt)
  refine ⟨B, hB, hBC, ?_, ?_⟩
  · intro m hm
    obtain ⟨D, hD⟩ := (hB.continuous_iteratedFDeriv
      (by exact_mod_cast hm)).bounded_above_of_compact_support (hBC.iteratedFDeriv m)
    exact ⟨⟨max D 0, le_max_right _ _⟩, fun z => (hD z).trans (le_max_left _ _)⟩
  · intro p hp a
    let z := DS.translate a (nativePlane R j y v p)
    have hz : label S.modes z ∈ K := by
      simpa only [z, nativePlane_eq_affine] using hLabels p hp a
    rw [hEq hz]
    change C (coefficients S z) = S.localSymbol (amplitude S (coefficients S z))
    by_cases h : S.edge < probePower S.probe (amplitude S (coefficients S z))
    · exact hAgree _ (subset_closure ⟨p, hp, a, h, rfl⟩)
    · rw [hZero _ (le_of_not_gt h), hValid.1 _ (le_of_not_gt h)]

end QG.Scalar.Geometry.NativeMeshInputSymbol
