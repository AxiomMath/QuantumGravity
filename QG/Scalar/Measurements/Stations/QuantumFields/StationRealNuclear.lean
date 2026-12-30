import QG.Scalar.Measurements.NullFaces.Operators.FaceDyadicGreenTail
import QG.Scalar.Measurements.NullFaces.Operators.FaceProjectedGreenRows

/-! The real trace estimate and a dyadic unused-mode tail for any exhaustion. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory
open private faceOneBody_ae_amplitude from QG.Scalar.Measurements.NullFaces.Operators.FaceProjectedGreenRows

set_option autoImplicit false
set_option maxHeartbeats 1800000

attribute [local instance] InnerProductSpace.complexToReal faceOneBodyRealNormed
  faceOneBodySubmoduleInner faceOneBodySubmoduleNormed faceOneBodyOpNorm

/-- A real rank-one expansion with its absolute trace budget. -/
structure StationNuclearSeries {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (T : E →L[ℝ] F) (cost : ℝ) : Prop where
  expansion : ∃ (r : ℕ → ℕ) (u : (Σ j, Fin (r j)) → F) (v : (Σ j, Fin (r j)) → E),
    (∀ i, ‖u i‖ = 1) ∧ Summable (fun i => ‖v i‖) ∧
    (∑' i, ‖v i‖) ≤ cost ∧
    HasSum (fun i => InnerProductSpace.rankOne ℝ (u i) (v i)) T

/-- The bounded full weight and an absolutely summable real rank-one
expansion of each momentum truncation, with a common polynomial bound. -/
def StationRealNuclear (c : Constants) (N : Submodule ℝ FaceOneBody) (K : ℝ) (m : ℕ) : Prop :=
  let W := fun k : Space3 => 1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹
  ∃ C : N →L[ℝ] FaceOneBody, ‖C‖ ≤ K ∧
    (∀ x : N, frameRep (C x : FaceOneBody) =ᵐ[volume] weightAmp W (frameRep (x : FaceOneBody))) ∧
    ∀ R > 0, let S := {k : Space3 | c.hbar * ‖k‖ ≤ R}
      ∃ T : N →L[ℝ] FaceOneBody,
        T = ((faceOneBodyMomentumSubspace S).starProjection.restrictScalars ℝ).comp C ∧
        (∀ x : N, frameRep (T x : FaceOneBody) =ᵐ[volume]
          S.indicator (weightAmp W (frameRep (x : FaceOneBody)))) ∧
        @StationNuclearSeries N FaceOneBody _ (faceOneBodySubmoduleInner N) _
          InnerProductSpace.complexToReal T (K * (1+R)^m)

variable {c : Constants} {N : Submodule ℝ FaceOneBody} {K : ℝ} {m : ℕ}

/-- The full weight is finite on every vector of the real input space. -/
theorem StationRealNuclear.weight (h : StationRealNuclear c N K m) (v : N) :
    let f := weightAmp (fun k => 1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹) (frameRep (v : FaceOneBody))
    Amplitude f ∧ normAmp f ≤ K * ‖v‖ := by
  intro f
  obtain ⟨C,hC,hRep,_⟩ := h
  have hv := faceOneBodyBand_valid (C v)
  have hf : Amplitude f := faceOneBody_ae_amplitude hv (hRep v)
  refine ⟨hf,?_⟩
  rw [← ampLp_norm hf, ampLp_congr hf hv (hRep v).symm, ampLp_faceOneBodyBand_rep]
  have hCv := @ContinuousLinearMap.le_opNorm ℝ ℝ N FaceOneBody _ _ _ _
    (faceOneBodySubmoduleNormed N) faceOneBodyRealNormed (RingHom.id ℝ) _ C v
  exact hCv.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg v))

/-- The energy ceiling used for the dyadic rounding may differ from the
one-body band being exhausted. One tail estimate works for every later head. -/
theorem StationRealNuclear.dyadic_tail (h : StationRealNuclear c N K m)
    (hK : 0 ≤ K) {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R')
    {κ : Type*} (basis : HilbertBasis κ ℝ N)
    (X : ℕ → Submodule ℂ FaceOneBody) [∀ n, (X n).HasOrthogonalProjection]
    [∀ n, ((faceOneBodyMomentumSubspace {k : Space3 | c.hbar * ‖k‖ ≤ R}) ⊓
      (X n)ᗮ).HasOrthogonalProjection]
    (hX : Monotone X) (hDense : (⨆ n, X n).topologicalClosure =
      faceOneBodyMomentumSubspace {k : Space3 | c.hbar * ‖k‖ ≤ R})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : N →L[ℝ] FaceOneBody, ‖C‖ ≤ K ∧
      (∀ x : N, frameRep (C x : FaceOneBody) =ᵐ[volume]
        weightAmp (fun k => 1 + (Real.sqrt (faceDyadicSymbol c.hbar R' k))⁻¹)
          (frameRep (x : FaceOneBody))) ∧
      ∀ᶠ n in atTop,
        let U := faceOneBodyMomentumSubspace {k : Space3 | c.hbar * ‖k‖ ≤ R} ⊓ (X n)ᗮ
        Summable (fun k => ‖U.starProjection (C (basis k))‖^2) ∧
          (∑' k, ‖U.starProjection (C (basis k))‖^2) ≤ ε^2 := by
  let W := fun k => 1 + (Real.sqrt (faceDyadicSymbol c.hbar R' k))⁻¹
  have hCore (x : N) : Amplitude (weightAmp W (frameRep (x : FaceOneBody))) ∧
      normAmp (weightAmp W (frameRep (x : FaceOneBody))) ≤ K * ‖x‖ := by
    obtain ⟨ha,hb⟩ := faceDyadicWeight_of_continuous c.quantum.le hR'
      (faceOneBodyBand_valid (x : FaceOneBody)) (h.weight x).1
    exact ⟨ha,hb.trans (h.weight x).2⟩
  obtain ⟨C,hC,hRep⟩ := faceOneBody_realWeight_exists N W hK hCore
  obtain ⟨_,_,_,hCut⟩ := h
  obtain ⟨T,_,hT,⟨_,u,v,hu,hv,_,hSum⟩⟩ := hCut R hR
  have hS : MeasurableSet {k : Space3 | c.hbar * ‖k‖ ≤ R} :=
    measurableSet_le (by fun_prop) measurable_const
  exact ⟨C,hC,hRep,faceDyadicGreen_tail_of_continuous (V := N) basis c.quantum.le hR' hS
    (fun x => (x : FaceOneBody)) C T hRep hT u v hu hv hSum X hX hDense hε⟩

end QG.Scalar.Measurements.Stations
