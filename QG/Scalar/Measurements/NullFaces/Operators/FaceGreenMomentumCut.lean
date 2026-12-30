import QG.Scalar.Measurements.NullFaces.Operators.FaceOneBodyBand
import QG.Scalar.Measurements.NullFaces.Operators.FaceDyadicGreenWeight

/-! The low projection on the screened carrier is momentum truncation.
The continuous localized Green columns dominate the dyadic localized columns. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson

private abbrev K := ↥(faceOneBodyBand (Set.univ : Set Space3))

/-- The screened vectors supported in a momentum set, as a subspace of the
full screened Hilbert space. -/
def faceOneBodyMomentumSubspace (S : Set Space3) : Submodule ℂ K :=
  (faceOneBodyBand S).comap (faceOneBodyBand (Set.univ : Set Space3)).subtype

instance (S : Set Space3) : CompleteSpace (faceOneBodyMomentumSubspace S) :=
  ((faceOneBodyBand_closed S).preimage continuous_subtype_val).completeSpace_coe

/-- The ambient orthogonal projection onto a measurable momentum subspace
acts by the indicator on its Lebesgue representatives. -/
theorem faceOneBodyMomentumProjection_rep {S : Set Space3} (hS : MeasurableSet S) (x : K) :
    frameRep ((faceOneBodyMomentumSubspace S).starProjection x : RealFrameAmbient) =ᵐ[volume]
      S.indicator (frameRep (x : RealFrameAmbient)) := by
  let f := S.indicator (frameRep (x : RealFrameAmbient))
  have hx := faceOneBodyBand_valid x
  have hf : Amplitude f := by
    refine ⟨fun i => ?_, hx.2.mono fun k hs => ?_⟩
    · convert (hx.1 i).indicator (s := S) hS.nullMeasurableSet using 1
      funext k
      by_cases hk : k ∈ S <;> simp [f, hk]
    · by_cases hk : k ∈ S
      · simpa [f, hk] using hs
      · simpa [f, hk] using screen_zero k
  let v : K := faceAmpOfBand f hf (ae_of_all _ fun k hk => (hk (mem_univ k)).elim)
  have hv : v ∈ faceOneBodyMomentumSubspace S := by
    have hSupp : ∀ᵐ k ∂volume, k ∉ S → f k = 0 :=
      ae_of_all _ fun k hk => indicator_of_notMem hk _
    exact (faceAmpOfBand f hf hSupp).property
  have hProj : (faceOneBodyMomentumSubspace S).starProjection x = v := by
    apply (faceOneBodyMomentumSubspace S).eq_starProjection_of_mem_orthogonal hv
    apply (Submodule.mem_orthogonal' _ _).2
    intro y hy
    have hySupp := (show (y : RealFrameAmbient) ∈ faceOneBodyBand S from hy).2
    change ⟪(x : RealFrameAmbient) - ampLp f, (y : RealFrameAmbient)⟫_ℂ = 0
    rw [← ampLp_faceOneBodyBand_rep x, ← ampLp_faceOneBodyBand_rep y,
      ← ampLp_sub hx hf, ampLp_inner (amplitude_sub hx hf) (faceOneBodyBand_valid y), pairAmp]
    apply integral_eq_zero_of_ae
    filter_upwards [hySupp] with k hyk
    by_cases hk : k ∈ S
    · simp [f, hk]
    · simp [hyk hk]
  rw [hProj]
  exact frameRep_ampLp hf

/-- Applying the actual dyadic weight, then taking the low projection, costs
at most the norm of the original continuously weighted low output. -/
theorem faceDyadicGreenColumn_le {hbar R : ℝ} (hh : 0 ≤ hbar) (hR : 0 < R)
    {S : Set Space3} (hS : MeasurableSet S) {x y z : K}
    (hy : frameRep (y : RealFrameAmbient) =ᵐ[volume]
      weightAmp (fun k => 1 + (Real.sqrt (faceDyadicSymbol hbar R k))⁻¹) (frameRep (x : RealFrameAmbient)))
    (hz : frameRep (z : RealFrameAmbient) =ᵐ[volume]
      S.indicator (weightAmp (fun k => 1 + (Real.sqrt (hbar * ‖k‖))⁻¹) (frameRep (x : RealFrameAmbient)))) :
    ‖(faceOneBodyMomentumSubspace S).starProjection y‖ ≤ ‖z‖ := by
  change ‖((faceOneBodyMomentumSubspace S).starProjection y : RealFrameAmbient)‖ ≤ ‖(z : RealFrameAmbient)‖
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [faceOneBodyMomentumProjection_rep hS y, hy, hz] with k hp hyk hzk
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  change ‖frameRep ((faceOneBodyMomentumSubspace S).starProjection y : RealFrameAmbient) k i‖ ≤
    ‖frameRep (z : RealFrameAmbient) k i‖
  rw [hp, hzk]
  by_cases hk : k ∈ S
  · rw [indicator_of_mem hk, indicator_of_mem hk, hyk]
    change ‖((1 + (Real.sqrt (faceDyadicSymbol hbar R k))⁻¹ : ℝ) : ℂ) •
      frameRep (x : RealFrameAmbient) k i‖ ≤
      ‖((1 + (Real.sqrt (hbar * ‖k‖))⁻¹ : ℝ) : ℂ) • frameRep (x : RealFrameAmbient) k i‖
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (faceDyadicWeight_le hh hR k) (norm_nonneg _)
  · simp [hk]

end QG.Scalar.Laboratory
