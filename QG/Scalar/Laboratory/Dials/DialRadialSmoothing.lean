import QG.Scalar.Laboratory.Dials.FiniteRankSmoothing
import QG.Scalar.Laboratory.Dials.DialRadialPackets

/-! Bounded local smoothing on the physical amplitude space. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson

/-- A radial restriction of a test has exactly the same pairing on states
carried by the band. -/
theorem dialRadialSpace_pairAmp_eq {a b : ℝ} (e : Amp) (v : dialRadialSpace a b) :
    pairAmp ((dialRadialBand a b).indicator e) (frameRep v) = pairAmp e (frameRep v) := by
  classical
  apply integral_congr_ae
  filter_upwards [v.property.2] with k hk
  by_cases h : k ∈ dialRadialBand a b
  · simp only [indicator_of_mem h]
  · simp only [indicator_of_notMem h, hk h, Pi.zero_apply, mul_zero]

/-- Smooth finite-rank maps on a radial band preserve the exact pairings
against the restricted physical clock modes and converge strongly.
Every range vector has an annular representative with topological
support contained in the original open band. -/
theorem exists_dialRadial_smoothers (a b : ℝ) {ι : Type*} [Finite ι]
    (e : ι → Amp) (he : ∀ i, Amplitude (e i)) :
    ∃ (C : ℝ) (M : Finset (dialRadialPackets a b) →
        (dialRadialSpace a b) →L[ℂ] (dialRadialSpace a b)),
      (∀ s, ‖M s‖ ≤ C) ∧
      (∀ s, Module.Finite ℂ (LinearMap.range (M s).toLinearMap)) ∧
      (∀ s v, M s v ∈ dialRadialPackets a b) ∧
      (∀ s i v, pairAmp (e i) (frameRep (M s v)) = pairAmp (e i) (frameRep v)) ∧
      ∀ v, Tendsto (fun s => M s v) atTop (𝓝 v) := by
  let m i := dialRadialRestriction a b (e i) (he i)
  obtain ⟨C, M, hNorm, hFinite, hSmooth, hPair, hLim⟩ :=
    exists_finiteRank_smoothers (dialRadialPackets a b) (dialRadialPackets_dense a b) m
  refine ⟨C, M, hNorm, hFinite, hSmooth, ?_, hLim⟩
  intro s i v
  have hEq (w : dialRadialSpace a b) :
      ⟪m i, w⟫_ℂ = pairAmp (e i) (frameRep w) := by
    rw [← dialRadialSpace_pairAmp_eq (e i) w]
    change ⟪ampLp ((dialRadialBand a b).indicator (e i)), (w : RealFrameAmbient)⟫_ℂ = _
    have hRep : ampLp (frameRep w) = (w : RealFrameAmbient) :=
      Fields.screen_rep ⟨w, w.property.1⟩
    have h := ampLp_inner (dialRadialRestriction_valid a b (he i)) (dialRadialSpace_valid w)
    rw [hRep] at h
    exact h
  rw [← hEq, hPair, hEq]

end QG.Scalar.Laboratory
