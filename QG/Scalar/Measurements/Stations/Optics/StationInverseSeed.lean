import QG.Scalar.Measurements.Stations.Rays.StationIncidentClosure
import QG.Scalar.Measurements.Stations.Rays.StationIncidentKernel
import QG.Scalar.Measurements.Stations.Rays.StationIncidentLinearity
import QG.Scalar.Measurements.Stations.Optics.SeedVacuum

/-! The two physical inverses from estimates on individual compact Ward sources. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory QG.Boson Fields QG.Scalar.Geometry

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b τ C : ℝ} {z : Label} {positive : Bool} {H : Harmonics}
  {χ : Test} {hχ : Completion χ} {center θ : Param}

/-- The raw geometry of either marked member supplies the hypotheses of
the incident kernel at any enlargement of the common comparison constant. -/
theorem SeedBox.incident_kernel (B : SeedBox e hχ b τ center) (hC : B.C ≤ C)
    (hθ : if positive then θ ∈ Metric.closedBall center B.r else θ = (0,center.2)) :
    let D := B.D θ
    Strict D C positive ∧ (StationConeControl D →
      ∀ (U : StationEnergyFamily D positive) (J : StationCompactSource D),
      (normAmp (U.incident J) = 0 ↔ sourceZero D J.val) ∧
      (sourceZero D J.val ↔ pureGauge D.g D.field D.domain b (U.A J.slab - U.R J.slab))) := by
  cases positive with
  | true =>
    have hθ' : θ ∈ Metric.closedBall center B.r := hθ
    have hStrict := B.strict_at hC hθ'
    obtain ⟨P,hs,hP⟩ := B.raw θ (B.covers hθ')
    rw [← hP] at hStrict ⊢
    exact ⟨hStrict,stationIncident_kernel P hχ hs (Or.inr hStrict)⟩
  | false =>
    have he : θ = (0,center.2) := hθ
    subst θ
    have hv := (B.label _ B.reference).trans (seedLabel_zero_strength χ center.2)
    obtain ⟨P,hs,hP⟩ := B.raw _ B.reference
    rw [← hP]
    clear hP
    generalize B.z (0,center.2) = z' at hv P hs ⊢
    subst z'
    exact ⟨P.vacuum_strict hχ hs ((show (1:ℝ) ≤ 4 by norm_num).trans (B.strict.1.trans hC)),
      stationIncident_kernel (C := C) P hχ hs (Or.inl rfl)⟩

/-- Use the source family and cone control from prescribed_energy_boxes.
The two-sided estimates test only individual sources. No separate gauge
test, span estimate, or estimate on pairs of restored solutions is required. -/
theorem SeedBox.inverse_of_sources (B : SeedBox e hχ b τ center) (hC : B.C ≤ C)
    (hθ : if positive then θ ∈ Metric.closedBall center B.r else θ = (0,center.2)) :
    let D := B.D θ
    StationConeControl D → StationSourceKernel D → ∀ U : StationEnergyFamily D positive,
    (∀ G : Profile, (Function.support G).Finite → smoothList G (Ioo 0 D.B) →
      ∀ δ > (0:ℝ), ∃ J, completeIn D J ∧ energyForm positive D.B (U.read H J-G) < ENNReal.ofReal δ) →
    (∀ i j : StationCompactSource D, 2*c.hbar*(pairAmp (U.incident i) (U.incident j)).im =
      c.hbar*faceSigma D.B (U.read H i.val) (U.read H j.val)) →
    (∀ i : StationCompactSource D,
      halfNorm (U.read H i.val) / C ≤ normAmp (U.incident i) ∧
        normAmp (U.incident i) ≤ C * halfNorm (U.read H i.val)) →
    (∀ i : StationCompactSource D, let d := c.hbar * (energyForm positive D.B (U.read H i.val)).toReal
      d / C ≤ normAmp (U.v i.slab) ^ 2 ∧ normAmp (U.v i.slab) ^ 2 ≤ C * d) →
    ∃ V : Inverse H D positive C, V.read = U.read H ∧
      (∀ J : StationCompactSource D, V.f (V.read J.val) =ᵐ[volume] U.incident J) ∧
      (∀ F, ¬completed D.B F → V.f F = 0) := by
  intro D hc hk U hd hσ hn he
  obtain ⟨hs,hker⟩ := B.incident_kernel (positive := positive) (θ := θ) hC hθ
  have hpos : 0 < C := zero_lt_one.trans_le hs.1
  have hd' (G) (hG : energyDomain positive D.B G) (ε : ℝ) (hε : 0 < ε) :
      ∃ i : StationCompactSource D, energyForm positive D.B (U.read H i.val-G) < ENNReal.ofReal ε := by
    obtain ⟨J,hJ,h⟩ := faceEnergy_dense_of_core (D := D) (read := U.read H)
      (fun J hJ => U.read_energy H ⟨J,hJ⟩) hd G hG ε hε
    exact ⟨⟨J,hJ⟩,h⟩
  have hread := U.read_combine hd' hσ
  refine U.inverse H hpos hs hk ?_ hd hσ ?_ (fun i => (hn i).1) he ?_
  · intro i hi
    obtain ⟨h₀,h₁⟩ := hker hc U i
    apply h₁.mp
    apply h₀.mp
    have hzero := (faceHalfSq_zero_iff D.regular.2.2.2.2.2.2.1 (U.read_energy H i)).mpr hi
    have hu := (hn i).2
    simp only [halfNorm,hzero,ENNReal.toReal_zero,Real.sqrt_zero,mul_zero] at hu
    exact hu.antisymm (Real.sqrt_nonneg _)
  · intro p hp
    obtain ⟨i,rfl⟩ := U.incident_span hread p hp
    change ‖ampLp (U.incident i)‖ ≤ C * ‖faceHalf (U.read_energy H i).1‖
    rw [ampLp_norm (U.incident_valid i),faceHalf_norm]
    exact (hn i).2
  · intro i j
    have h := (he (j.combine i (-1))).2
    rw [U.restored_difference,hread,neg_one_smul,neg_add_eq_sub] at h
    exact h

end QG.Scalar.Measurements.Stations
