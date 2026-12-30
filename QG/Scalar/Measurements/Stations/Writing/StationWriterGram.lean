import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCompactAlphabet
import QG.Scalar.Measurements.Stations.Writing.StationWriterRows

/-! Gram operators of finitely supported writers and contractive
truncation in the original idle coordinates. -/

noncomputable section

open Filter
open scoped ENNReal Topology
open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Laboratory

namespace QG.Scalar.Measurements.Stations

open private generatedStarAlgebra generatedStarAlgebra_coe from
  QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCompactAlphabet
open private stationWriterEntry_sum stationWriterRows_adjoint_apply from
  QG.Scalar.Measurements.Stations.Writing.StationWriterRows

set_option autoImplicit false

variable {H : Hilbert}

private theorem stationWriterGram_eq_sum (T : Between H (joint H ℕ)) (s : Finset ℕ)
    (hz : ∀ i ∉ s, faceWriterEntry T i = 0) :
    T.adjoint.comp T = ∑ i ∈ s, (faceWriterEntry T i).adjoint * faceWriterEntry T i := by
  apply ContinuousLinearMap.ext
  intro x
  rw [sum_apply]
  exact (congrArg (fun V : Between H (joint H ℕ) => V.adjoint (T x))
    (stationWriterRows_eq_sum T s hz)).trans
    (stationWriterRows_adjoint_apply s (faceWriterEntry T) (T x))

/-- The Gram operator of a finitely supported writer is in the star
subalgebra containing all its entries. -/
theorem stationWriterGram_mem (S : StarSubalgebra ℂ (Op H))
    (T : Between H (joint H ℕ)) (s : Finset ℕ)
    (hT : ∀ i, faceWriterEntry T i ∈ S)
    (hz : ∀ i ∉ s, faceWriterEntry T i = 0) :
    T.adjoint.comp T ∈ S := by
  rw [stationWriterGram_eq_sum T s hz]
  exact S.sum_mem fun i _ => S.mul_mem (S.star_mem' (hT i)) (hT i)

/-- The same Gram inclusion holds in the generated algebra. -/
theorem stationWriterGram_generated (S : StarSubalgebra ℂ (Op H))
    (T : Between H (joint H ℕ)) (s : Finset ℕ)
    (hT : ∀ i, faceWriterEntry T i ∈ generated (S : Set (Op H)))
    (hz : ∀ i ∉ s, faceWriterEntry T i = 0) :
    T.adjoint.comp T ∈ generated (S : Set (Op H)) := by
  have hG := generatedStarAlgebra_coe (S : Set (Op H))
  rw [← hG] at hT ⊢
  exact stationWriterGram_mem (generatedStarAlgebra (S : Set (Op H))) T s hT hz

/-- A finite coordinate truncation keeps the original entry algebra and
operator-norm bound while approximating the writer on a fixed vector. -/
theorem stationWriterTruncation_exists (S : StarSubalgebra ℂ (Op H))
    (T : Between H (joint H ℕ))
    (hT : ∀ i, faceWriterEntry T i ∈ generated (S : Set (Op H)))
    (hNorm : ‖T‖ ≤ 1) (o : H.E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s : Finset ℕ) (U : Between H (joint H ℕ)), ‖U‖ ≤ 1 ∧
      (∀ i, faceWriterEntry U i ∈ generated (S : Set (Op H))) ∧
      (∀ i ∉ s, faceWriterEntry U i = 0) ∧ ‖U o - T o‖ < δ := by
  have hLimit : Tendsto (fun s : Finset ℕ => finitePart s (T o)) atTop (𝓝 (T o)) := by
    let _ : DecidableEq ℕ := fun i j => Classical.propDecidable (i = j)
    exact lp.hasSum_single ENNReal.ofNat_ne_top (T o)
  obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.mp hLimit δ hδ).exists
  let U : Between H (joint H ℕ) := ∑ i ∈ s, (idleAxis H i).comp (faceWriterEntry T i)
  have hU (v : H.E) : U v = finitePart s (T v) := by
    simp only [U, finitePart, sum_apply, ContinuousLinearMap.comp_apply]
    rfl
  have hEntry (i : ℕ) : faceWriterEntry U i = if i ∈ s then faceWriterEntry T i else 0 :=
    stationWriterEntry_sum s (faceWriterEntry T) i
  refine ⟨s, U, ?_, fun i => ?_, fun i hi => by rw [hEntry, ite_eq_right hi], ?_⟩
  · apply U.opNorm_le_bound zero_le_one
    intro v
    rw [hU]
    exact (finitePartBound s (T v)).trans
      ((T.le_opNorm v).trans (mul_le_mul_of_nonneg_right hNorm (norm_nonneg v)))
  · rw [hEntry]
    split_ifs
    · exact hT i
    · exact fun A _ => Commute.zero_left A
  · rw [hU]
    simpa only [dist_eq_norm] using hs

end QG.Scalar.Measurements.Stations
