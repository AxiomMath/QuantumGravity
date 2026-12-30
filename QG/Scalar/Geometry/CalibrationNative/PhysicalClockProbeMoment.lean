import QG.Scalar.Geometry.CalibrationNative.NativeProbeUniformPrice
import QG.Scalar.Geometry.Radial.Mesh.RadialNativeProbeInstall
import Mathlib.Algebra.Order.Chebyshev

/-! Uniform translation moments for a common finite native probe list. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Geometry.NativeProbeRegularity

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Fields
open private normAmp_scalar_part_le
  from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

set_option synthInstance.maxSize 2048

/-- A fixed annular probe family pays the actual fourth-moment integral
by the fourth power of the full ordinary norm. The domain is the
original translation space with Lebesgue measure. -/
theorem probePower_fourth_integral_le {m : ℕ} (p : Fin m → Amp)
    (hp : ∀ i, Annular (p i)) {z : Amp} (hz : Amplitude z) :
    (∫ x : Space3, probePower p (DS.translate x z) ^ 2) ≤
      ((m : ℝ) * ∑ i, (2 * Real.pi)^3 *
        (lpNorm (fun k => p i k sc) ⊤ volume)^2 *
        (lpNorm (fun k => p i k sc) 2 volume)^2) * normAmp z ^ 4 := by
  classical
  let f (i : Fin m) (x : Space3) := ‖pairAmp (p i) (scalar (DS.translate x z))‖ ^ 2
  let W (x : Space3) := ∑ i, f i x ^ 2
  let n : ℝ := m
  have hInt (i : Fin m) : Integrable (fun x => f i x ^ 2) := by
    simpa only [f, ← pow_mul] using integrable_scalar_probe_fourth (hp i) hz
  have hW : Integrable W := integrable_finsetSum _ (fun i _ => hInt i)
  have hPoint (x : Space3) : probePower p (DS.translate x z) ^ 2 ≤ n * W x := by
    simpa only [probePower, f, W, n, Finset.card_univ, Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => f i x))
  have hPower : Integrable (fun x => probePower p (DS.translate x z) ^ 2) := by
    apply (hW.const_mul n).mono'
    · have hCont : Continuous (fun x => probePower p (DS.translate x z)) := by
        change Continuous (fun x => ∑ i, f i x)
        apply continuous_finsetSum
        intro i _
        simp only [f, scalar_translate]
        exact (pair_translate_continuous (hp i).1 (amplitude_scalar_part hz)).norm.pow 2
      exact (hCont.pow 2).aestronglyMeasurable
    · exact .of_forall fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hPoint x
  have hScalar : lpNorm (fun k => z k sc) 2 volume ≤ normAmp z := by
    rw [← normAmp_scalar_eq_lpNorm hz]
    exact normAmp_scalar_part_le hz
  have hFourth := pow_le_pow_left₀ lpNorm_nonneg hScalar 4
  calc
    _ ≤ ∫ x, n * W x := integral_mono hPower (hW.const_mul n) hPoint
    _ = n * ∑ i, ∫ x, f i x ^ 2 := by
      rw [integral_const_mul, show W = fun x => ∑ i, f i x ^ 2 from rfl]
      rw [integral_finsetSum _ (fun i _ => hInt i)]
    _ ≤ _ := by
      rw [mul_assoc, Finset.sum_mul]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro i _
      have hb := scalar_probe_fourth_integral_le (hp i) hz
      have he (x : Space3) : f i x ^ 2 = ‖pairAmp (p i) (scalar (DS.translate x z))‖ ^ 4 := by
        simp only [f, ← pow_mul]
      simp_rw [he]
      exact hb.trans (mul_le_mul_of_nonneg_left hFourth (by positivity))

/-- One common positive infrared clearance and one common moment constant
serve every stage made with the original fixed probe list. -/
theorem stageWithNativeProbes_common_band_moment {s : Schedule} {n : ℕ}
    (S : ∀ j, Stage s j) (T : Stage s 0) (p : Fin n → Amp) {e : ℝ} (he : 0 < e)
    (hp : ∀ i, Annular (p i) ∧ scalar (p i) = p i ∧ radialScalar (p i)) :
    ∃ b > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ j,
      let V := stageWithNativeProbes (S j) T p he hp
      (∀ i k, ‖k‖ ≤ b → V.probe i k = 0) ∧
      ∀ {z : Amp}, Amplitude z →
        (∫ x : Space3, probePower V.probe (DS.translate x z)^2) ≤ C * normAmp z^4 := by
  classical
  choose a q ha _ hBand using fun i => ((hp i).1).2.2
  obtain ⟨b, hb, hSmall⟩ : ∃ b > (0 : ℝ), ∀ i, b < a i := by
    cases isEmpty_or_nonempty (Fin n) with
    | inl h => exact ⟨1, zero_lt_one, fun i => (h.false i).elim⟩
    | inr h =>
      obtain ⟨i, _, hi⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n)) a Finset.univ_nonempty
      exact ⟨a i / 2, half_pos (ha i), fun k =>
        (half_lt_self (ha i)).trans_le (hi k (Finset.mem_univ k))⟩
  let C := (n : ℝ) * ∑ i : Fin n, (2 * Real.pi)^3 *
    (lpNorm (fun k => p i k sc) ⊤ volume)^2 * (lpNorm (fun k => p i k sc) 2 volume)^2
  refine ⟨b, hb, C, by dsimp only [C]; positivity, fun j => ⟨?_, ?_⟩⟩
  · intro i k hk
    exact hBand i k (fun h => (not_lt_of_ge h.1) (hk.trans_lt (hSmall i)))
  · intro z hz
    exact probePower_fourth_integral_le p (fun i => (hp i).1) hz

end QG.Scalar.Geometry.NativeProbeRegularity
