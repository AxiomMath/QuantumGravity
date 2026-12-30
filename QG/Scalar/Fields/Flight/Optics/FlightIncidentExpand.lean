import QG.Scalar.Geometry.Flow.Composition
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatCoordinatesDomain
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatWeightOperators
import QG.Scalar.Measurements.Stations.Pulses.StationMomentNuclear
import QG.Scalar.Measurements.Stations.QuantumFields.StationRealNuclear

/-! Moment estimates on the incident core give a nuclear expansion of each energy cut. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory QG.Scalar.Measurements.Stations
open private norm_congr from QG.Scalar.Geometry.Flow.Composition

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096

attribute [local instance] InnerProductSpace.complexToReal faceOneBodyRealNormed
  faceOneBodySubmoduleInner faceOneBodySubmoduleNormed faceOneBodyOpNorm

theorem flight_incident_expand {c : Constants} {B : ℝ} {N : Submodule ℝ FaceOneBody}
    (A : stationFlatDomain B →ₗ[ℝ] N) (hN : IsClosed (N : Set FaceOneBody)) (hA : DenseRange A)
    {K D : ℝ} {m : ℕ} (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hFull : ∀ F,
      let f := weightAmp (fun k => (Real.sqrt (c.hbar * ‖k‖))⁻¹) (frameRep (A F : FaceOneBody))
      Amplitude f ∧ normAmp f ≤ K * ‖A F‖)
    (hCut : ∀ R > (0:ℝ), ∀ n : ℕ, 0 < n →
      ∃ (ι : Type) (_ : Fintype ι) (M : stationFlatDomain B →ₗ[ℝ] (ι → ℝ)),
        Fintype.card ι ≤ 36 * n^3 ∧ ∀ F, M F = 0 →
          let g := {k : Space3 | c.hbar * ‖k‖ ≤ R}.indicator
            (weightAmp (fun k => 1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹) (frameRep (A F : FaceOneBody)))
          normAmp g ≤ D * (1+R)^m / (n:ℝ)^5 * ‖A F‖) :
    ∃ J ≥ (0:ℝ), StationRealNuclear c N J m := by
  let : CompleteSpace N := hN.completeSpace_coe
  let core : Set FaceOneBody := Subtype.val '' Set.range A
  have hDense : (N : Set FaceOneBody) ⊆ closure core := by
    intro x hx
    exact mem_closure_image
      (continuous_subtype_val.continuousAt (x := (⟨x,hx⟩ : N))) (hA ⟨x,hx⟩)
  let W₀ (k : Space3) : ℝ := (Real.sqrt (c.hbar * ‖k‖))⁻¹
  have hCore (x : FaceOneBody) (hx : x ∈ core) :
      Amplitude (weightAmp W₀ (frameRep x)) ∧
        normAmp (weightAmp W₀ (frameRep x)) ≤ K * ‖x‖ := by
    obtain ⟨_, ⟨F, rfl⟩, rfl⟩ := hx
    exact hFull F
  obtain ⟨C, hC, hRep, hLow⟩ := stationFlatWeight_operators N core hDense c.hbar hK hCore
  let J : ℝ := 36 * (1 + K + 25 * D)
  have hBase : 1 + K ≤ J := by
    dsimp [J]
    linarith only [hK,hD]
  refine ⟨J, (by linarith only [hK,hBase]), C, hC.trans hBase, hRep, ?_⟩
  intro R hR S
  obtain ⟨T, hT, hProj, hPoint⟩ := hLow R hR
  refine ⟨T, hProj, hPoint, ⟨?_⟩⟩
  have hMoment : ∀ n : ℕ, 0 < n →
      ∃ (ι : Type) (_ : Fintype ι) (M : stationFlatDomain B →ₗ[ℝ] (ι → ℝ)),
        Fintype.card ι ≤ 36 * n^3 ∧ ∀ F, M F = 0 →
          ‖T (A F)‖ ≤ (D * (1 + R)^m) / (n : ℝ)^5 * ‖A F‖ := by
    intro n hn
    obtain ⟨ι, hι, M, hCard, hKernel⟩ := hCut R hR n hn
    refine ⟨ι, hι, M, hCard, ?_⟩
    intro F hF
    change ‖(T (A F) : RealFrameAmbient)‖ ≤ _
    rw [← ampLp_faceOneBodyBand_rep (T (A F)), ampLp_norm (faceOneBodyBand_valid (T (A F))),
      norm_congr (hPoint (A F))]
    exact hKernel F hF
  have hErr : 0 ≤ D * (1 + R)^m := mul_nonneg hD (by positivity)
  obtain ⟨r, u, v, hu, hv, hMass, hSum⟩ :=
    @stationMomentNuclear_of_kernel (stationFlatDomain B) N FaceOneBody
      inferInstance inferInstance inferInstance (faceOneBodySubmoduleInner N) inferInstance
      inferInstance InnerProductSpace.complexToReal inferInstance A hA T _ hErr hMoment
  refine ⟨r, u, v, hu, hv, hMass.trans ?_, hSum⟩
  have hPow : 1 ≤ (1 + R)^m := one_le_pow₀ (by linarith only [hR])
  have hBound : ‖T‖ ≤ (1 + K) * (1 + R)^m :=
    hT.trans (le_mul_of_one_le_right (by linarith only [hK]) hPow)
  calc
    36 * (‖T‖ + 25 * (D * (1 + R)^m)) ≤
        36 * ((1 + K) * (1 + R)^m + 25 * (D * (1 + R)^m)) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hBound _) (by norm_num)
    _ = J * (1 + R)^m := by dsimp [J]; ring

end QG.Scalar.Fields
