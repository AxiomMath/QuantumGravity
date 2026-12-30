import QG.Scalar.Fields.Flight.Optics.FlightIncidentCore
import QG.Scalar.Fields.Flight.Optics.FlightIncidentDual
import QG.Scalar.Fields.Flight.Optics.FlightIncidentExpand
import QG.Scalar.Fields.Flight.Optics.FlightIncidentFull

/-! The real trace estimate for the image of the installed positive inverse. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Canonical.Null Boson QG.Scalar.Laboratory QG.Scalar.Measurements.Stations
open private norm_congr from QG.Scalar.Geometry.Flow.Composition

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096

attribute [local instance] InnerProductSpace.complexToReal faceOneBodyRealNormed
  faceOneBodySubmoduleInner faceOneBodySubmoduleNormed faceOneBodyOpNorm

/-- The same moments work at every spectral radius. The test at n = 1
controls the low-frequency part of the uncut inverse weight. -/
theorem flight_incident_trace {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {b C : ℝ} {z : Label} {D : Diamond e b z} {H : Harmonics}
    (V : Inverse H D true C) {j : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ n : ℕ, 0 < n →
      ∃ (ι : Type) (_ : Fintype ι) (M : stationFlatDomain D.B →ₗ[ℝ] (ι → ℝ)),
        Fintype.card ι ≤ 36 * n^3 ∧ ∀ F, (n = 1 ∨ M F = 0) → ∀ w : Label,
          |(pairAmp (amplitude c.hbar w) (V.f F.val)).im| ≤
            L / (n:ℝ)^5 * halfNorm F.val * xNorm j (energyData c w)) :
    ∃ K ≥ (0:ℝ), ∃ N : Submodule ℝ FaceOneBody,
      IsClosed (N : Set FaceOneBody) ∧ StationRealNuclear c N K (j+1) ∧
        ∀ G (hG : completed D.B G), faceOneBodyOfAmp (V.f G) (V.norm G hG).1 ∈ N := by
  obtain ⟨N,A,hN,hA,hRep,hImage⟩ := flight_incident_core V
  obtain ⟨Q,hQ,hDual⟩ := flight_incident_dual c j
  have hC := zero_lt_one.trans_le V.strict.1
  let B := L * C * Q
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let f := fun F => frameRep (A F : FaceOneBody)
  have hf (F) : Amplitude (f F) := faceOneBodyBand_valid (A F : FaceOneBody)
  have hNorm (F) : normAmp (f F) = ‖A F‖ := by
    change normAmp (frameRep (A F : FaceOneBody)) = ‖((A F : FaceOneBody) : RealFrameAmbient)‖
    rw [← ampLp_norm (faceOneBodyBand_valid (A F : FaceOneBody)),ampLp_faceOneBodyBand_rep]
  have hCut (R : ℝ) (hR : 0 < R) (n : ℕ) (hn : 0 < n) :
      ∃ (ι : Type) (_ : Fintype ι) (M : stationFlatDomain D.B →ₗ[ℝ] (ι → ℝ)),
        Fintype.card ι ≤ 36 * n^3 ∧ ∀ F, (n = 1 ∨ M F = 0) →
          let g := {k : Space3 | c.hbar * ‖k‖ ≤ R}.indicator
            (weightAmp (fun k => 1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹) (f F))
          Amplitude g ∧ normAmp g ≤ B * (1+R)^(j+1) / (n:ℝ)^5 * ‖A F‖ := by
    obtain ⟨ι,hι,M,hCard,hM⟩ := h n hn
    refine ⟨ι,hι,M,hCard,?_⟩
    intro F hF
    have hComp := (faceEnergyDomain_smooth (positive := true)
      D.regular.2.2.2.2.2.2.1 (stationFlatDomain_mem_iff.mp F.property).1).1
    have hHalf : halfNorm F.val ≤ C * ‖A F‖ := by
      rw [mul_comm,← hNorm, norm_congr (hRep F)]
      exact (div_le_iff₀ hC).mp (V.norm F.val hComp).2.1
    have hTest (w : Label) : |(pairAmp (amplitude c.hbar w) (f F)).im| ≤
        L / (n:ℝ)^5 * (C * ‖A F‖) * xNorm j (energyData c w) := by
      rw [realFrame_pair_congr EventuallyEq.rfl (hRep F)]
      exact (hM F hF w).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hHalf (by positivity)) (Real.sqrt_nonneg _))
    obtain ⟨hg,hg'⟩ := hDual (hf F) (by positivity) hTest R hR
    exact ⟨hg,hg'.trans_eq (by dsimp [B]; ring)⟩
  have hFull (F) :
      let g := weightAmp (fun k => (Real.sqrt (c.hbar * ‖k‖))⁻¹) (f F)
      Amplitude g ∧ normAmp g ≤ (B * (1+1)^(j+1) + 1) * ‖A F‖ := by
    obtain ⟨_,_,_,_,hOne⟩ := hCut 1 one_pos 1 one_pos
    obtain ⟨hg,hg'⟩ := hOne F (Or.inl rfl)
    obtain ⟨hu,hu'⟩ := flight_incident_full (c := c) (hf F) hg hg'
    refine ⟨hu,hu'.trans_eq ?_⟩
    rw [hNorm]
    norm_num
    ring
  obtain ⟨K,hK,hTrace⟩ := flight_incident_expand (c := c) (m := j+1) A hN hA
    (by positivity) hB hFull (by
      intro R hR n hn
      obtain ⟨ι,hι,M,hCard,hM⟩ := hCut R hR n hn
      exact ⟨ι,hι,M,hCard,fun F hF => (hM F (Or.inr hF)).2⟩)
  exact ⟨K,hK,N,hN,hTrace,hImage⟩

end QG.Scalar.Fields
