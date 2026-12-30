import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatCoordinates
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatSpace
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatLowSum
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatWeightOperators
import QG.Scalar.Measurements.Stations.Pulses.StationMomentNuclear
import QG.Scalar.Measurements.Stations.QuantumFields.StationRealNuclear

/-! Weighted nuclearity on the whole real vacuum synthesis, also after phase rotation. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory
open private flatCoreSupport flatCoreSupport_covers from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatCoreMap
open private norm_congr from QG.Scalar.Geometry.Flow.Composition

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096

attribute [local instance] InnerProductSpace.complexToReal faceOneBodyRealNormed
  faceOneBodySubmoduleInner faceOneBodySubmoduleNormed faceOneBodyOpNorm

variable {B : ℝ} {ζ : ℂ}

private theorem flatCore_weight (c : Constants) (I : Band) (hζ : ‖ζ‖ = 1)
    (F : stationFlatDomain B) {s : Finset ModeIndex} (hs : Function.support F.val ⊆ ↑s)
    (W : Space3 → ℝ) {A : ℝ}
    (hW : let f := stationFlatSum c I s F.val
          Amplitude (weightAmp W f) ∧ normAmp (weightAmp W f) ≤ A * normAmp f) :
    let v := stationFlatCoreMap c I B ζ F
    Amplitude (weightAmp W (frameRep v)) ∧ normAmp (weightAmp W (frameRep v)) ≤ A * ‖v‖ := by
  dsimp only
  rw [stationFlatCoreMap_apply c I B ζ F hs]
  have hf := stationFlatSum_amplitude c I s F.val
  obtain ⟨hv,he⟩ := stationFlatWeight_unitPhase ζ hζ hf W hW.1
  refine ⟨hv,he.trans_le ?_⟩
  rw [norm_smul, hζ, one_mul]
  change _ ≤ A * ‖ampLp (stationFlatSum c I s F.val)‖
  rw [ampLp_norm hf]
  exact hW.2

private theorem flatCore_inverse (c : Constants) (I : Band) (hB : 0 < B) (hζ : ‖ζ‖ = 1)
    (x : FaceOneBody) (hx : x ∈ (stationFlatCoreMap c I B ζ).range) :
    let W := fun k : Space3 => (Real.sqrt (c.hbar * ‖k‖))⁻¹
    Amplitude (weightAmp W (frameRep x)) ∧
      normAmp (weightAmp W (frameRep x)) ≤ Real.sqrt (8*B/c.hbar) * ‖x‖ := by
  obtain ⟨F,rfl⟩ := hx
  intro W
  apply flatCore_weight c I hζ F (flatCoreSupport_covers F) W
  obtain ⟨hA,hSq⟩ := stationFlatSum_inverseSqrt c I (flatCoreSupport F) hB
    (stationFlatDomain_mem_iff.mp F.property).1 (flatCoreSupport_covers F)
  refine ⟨hA,le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))⟩
  rw [mul_pow,Real.sq_sqrt (by positivity [c.quantum])]
  exact hSq

private theorem flatLow_indicator (h R : ℝ) (f : Amp) :
    {k : Space3 | h*‖k‖ ≤ R}.indicator
      (weightAmp (fun k => 1 + (Real.sqrt (h*‖k‖))⁻¹) f) =
      weightAmp (fun k => stationFlatLow h R ‖k‖) f := by
  funext k
  by_cases hk : h*‖k‖ ≤ R <;> simp [indicator, stationFlatLow, weightAmp, hk]

private theorem flatCore_nuclear_error (c : Constants) (hB : 0 < B) :
    ∃ D : ℝ, 0 < D ∧ ∀ (I : Band) {ζ : ℂ}, ‖ζ‖ = 1 →
      ∀ R > 0, ∀ T : stationFlatSpace c I B ζ →L[ℝ] FaceOneBody,
        (∀ x, frameRep (T x : FaceOneBody) =ᵐ[volume]
          {k : Space3 | c.hbar * ‖k‖ ≤ R}.indicator
            (weightAmp (fun k => 1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹) (frameRep (x : FaceOneBody)))) →
        ∀ n : ℕ, 0 < n → ∃ (ι : Type) (_ : Fintype ι) (M : stationFlatDomain B →ₗ[ℝ] (ι → ℝ)),
          Fintype.card ι ≤ 36*n^3 ∧ ∀ F, M F = 0 →
            let x := stationFlatLift c I B ζ F
            ‖T x‖ ≤ D * (1+R)^6 / (n : ℝ)^5 * ‖x‖ := by
  obtain ⟨D,hD,hLow⟩ := stationFlatSum_low c hB
  refine ⟨D,hD,?_⟩
  intro I ζ hζ R hR T hT n hn
  obtain ⟨ι,hi,M,hM,hMom⟩ := stationFlatCoordinates hB hn
  refine ⟨ι,hi,M,hM,?_⟩
  intro F hF x
  have hCost := hLow I (flatCoreSupport F) hR hn (stationFlatDomain_mem_iff.mp F.property).1
    (hMom F hF)
  have hBound := flatCore_weight c I hζ F (flatCoreSupport_covers F)
    (fun k => stationFlatLow c.hbar R ‖k‖) hCost
  have hRep := hT x
  rw [flatLow_indicator] at hRep
  change ‖(T x : RealFrameAmbient)‖ ≤ _
  rw [← ampLp_faceOneBodyBand_rep (T x), ampLp_norm (faceOneBodyBand_valid (T x)), norm_congr hRep]
  exact hBound.2

private theorem flatCore_mass {A D R t : ℝ} (hA : 0 ≤ A) (hR : 0 < R) (ht : t ≤ A) :
    36 * (t + 25 * (D * (1+R)^6)) ≤ 36*(A+25*D) * (1+R)^6 := by
  have hPow : 1 ≤ (1+R)^6 := one_le_pow₀ (by linarith)
  have hBase : t ≤ A * (1+R)^6 := ht.trans (le_mul_of_one_le_right hA hPow)
  linarith only [hBase]

private theorem flatCore_expand (c : Constants) {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (X : Type) [AddCommGroup X] [Module ℝ X]
    (H : X →ₗ[ℝ] E) (hH : DenseRange H)
    {D R : ℝ} (hD : 0 ≤ D) (hR : 0 < R)
    (T : E →L[ℝ] F)
    (hM : ∀ n : ℕ, 0 < n → ∃ (ι : Type) (_ : Fintype ι) (M : X →ₗ[ℝ] (ι → ℝ)),
      Fintype.card ι ≤ 36*n^3 ∧ ∀ F, M F = 0 →
        ‖T (H F)‖ ≤ D * (1+R)^6 / (n : ℝ)^5 * ‖H F‖)
    (hT : ∀ x, ‖T x‖ ≤ (1 + Real.sqrt (8*B/c.hbar)) * ‖x‖) :
    StationNuclearSeries T (36*(1 + Real.sqrt (8*B/c.hbar) + 25*D) * (1+R)^6) := by
  have hErr : 0 ≤ D * (1+R)^6 := mul_nonneg hD (by positivity)
  obtain ⟨r,u,v,hu,hv,hMass,hSum⟩ := stationMomentNuclear_of_kernel
    H hH T hErr hM
  have hBound := T.opNorm_le_bound (by positivity) hT
  exact ⟨r,u,v,hu,hv,hMass.trans (flatCore_mass (by positivity) hR hBound),hSum⟩

/-- One polynomial estimate holds on all marking bands and for every
unit phase of the vacuum core. The rank count includes all species. -/
theorem stationFlatSpace_nuclear (c : Constants) (hB : 0 < B) :
    ∃ K > (0 : ℝ), ∀ (I : Band) (ζ : ℂ), ‖ζ‖ = 1 →
      StationRealNuclear c (stationFlatSpace c I B ζ) K 6 := by
  obtain ⟨D,hD,hError⟩ := flatCore_nuclear_error c hB
  let A := 1 + Real.sqrt (8*B/c.hbar)
  have hA : 0 < A := add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)
  have hBase : A ≤ 36*(A + 25*D) := by linarith only [hA,hD]
  refine ⟨36*(A + 25*D), hA.trans_le hBase, ?_⟩
  intro I ζ hζ
  let N := stationFlatSpace c I B ζ
  let : CompleteSpace N := (stationFlatSpace_closed c I B ζ).completeSpace_coe
  have hDense : (N : Set FaceOneBody) ⊆ closure ((stationFlatCoreMap c I B ζ).range : Set FaceOneBody) :=
    fun _ hx => hx
  obtain ⟨C,hC,hRep,hCut⟩ := stationFlatWeight_operators N (stationFlatCoreMap c I B ζ).range
    hDense c.hbar (Real.sqrt_nonneg (8*B/c.hbar)) (flatCore_inverse c I hB hζ)
  refine ⟨C,hC.trans hBase,hRep,?_⟩
  intro R hR S
  obtain ⟨T,hT,hProj,hPoint⟩ := hCut R hR
  refine ⟨T,hProj,hPoint,?_⟩
  refine @flatCore_expand B c N FaceOneBody inferInstance (faceOneBodySubmoduleInner N)
    inferInstance inferInstance InnerProductSpace.complexToReal inferInstance
    (stationFlatDomain B) inferInstance inferInstance
    (stationFlatLift c I B ζ) (stationFlatLift_dense c I B ζ)
    D R hD.le hR T (hError I hζ R hR T hPoint) ?_
  intro x
  have ht := @ContinuousLinearMap.le_opNorm ℝ ℝ N FaceOneBody _ _ _ _
    (faceOneBodySubmoduleNormed N) faceOneBodyRealNormed (RingHom.id ℝ) _ T x
  exact ht.trans (mul_le_mul_of_nonneg_right hT (norm_nonneg x))

end QG.Scalar.Measurements.Stations
