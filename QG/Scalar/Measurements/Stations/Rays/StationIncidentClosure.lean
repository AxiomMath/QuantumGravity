import QG.Scalar.Measurements.Stations.Rays.StationIncidentSource
import QG.Scalar.Measurements.NullFaces.Flux.FaceSourceExtensionForm

/-! Extension of one physical Green family to the canonical inverse on all profiles. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff Topology NNReal ENNReal

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b : ℝ} {z : Label} {D : Diamond e b z} {positive : Bool}

open QG.Boson QG.Scalar.Fields QG.Scalar.Geometry
open scoped InnerProductSpace Matrix.Norms.Frobenius

variable {C τ : ℝ} {χ : Test} {θ : Param} {H : Harmonics}

namespace StationEnergyFamily

variable (U : StationEnergyFamily D positive)

private theorem incident_weight_bounds (hC : 0 < C)
    (h : ∀ i : StationCompactSource D, let d := c.hbar * (energyForm positive D.B (U.read H i.val)).toReal
      d / C ≤ normAmp (U.v i.slab) ^ 2 ∧ normAmp (U.v i.slab) ^ 2 ≤ C * d)
    (i : StationCompactSource D) :
    let d := b * (energyForm positive D.B (U.read H i.val)).toReal
    d / C ≤ normAmp (faceWeight b (U.incident i)) ^ 2 ∧
      normAmp (faceWeight b (U.incident i)) ^ 2 ≤ C * d := by
  have hb : 0 < b := D.regular.2.2.2.2.1
  have hℏ := c.quantum
  have hs := div_nonneg hb.le hℏ.le
  rw [U.incident_weight_norm]
  refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_left (h i).1 hs),
    le_trans (mul_le_mul_of_nonneg_left (h i).2 hs) ?_⟩ <;>
    apply le_of_eq <;> field_simp

/-- Exact inverse on the chosen gauge and Green representatives. The approximation
test concerns just compact, smooth lists of finitely many angular modes.
The two norm estimates concern the actual restored equilibrium data. -/
theorem inverse (H : Harmonics) (hC : 0 < C) (hs : Strict D C positive)
    (hK : StationSourceKernel D)
    (hg : ∀ J : StationCompactSource D, U.read H J.val = 0 →
      pureGauge D.g D.field D.domain b (U.A J.slab - U.R J.slab))
    (hd : ∀ G : Profile, (Function.support G).Finite → smoothList G (Ioo 0 D.B) →
      ∀ δ > (0:ℝ), ∃ J, completeIn D J ∧ energyForm positive D.B (U.read H J-G) < ENNReal.ofReal δ)
    (hσ : ∀ i j : StationCompactSource D,
      2*c.hbar*(pairAmp (U.incident i) (U.incident j)).im =
        c.hbar*faceSigma D.B (U.read H i.val) (U.read H j.val))
    (hu : ∀ p ∈ faceHalfSourceSpan (U.read_energy H) U.incident, ‖p.2‖ ≤ C * ‖p.1‖)
    (hl : ∀ i : StationCompactSource D, halfNorm (U.read H i.val) / C ≤ normAmp (U.incident i))
    (he : ∀ i : StationCompactSource D, let d := c.hbar * (energyForm positive D.B (U.read H i.val)).toReal
      d / C ≤ normAmp (U.v i.slab) ^ 2 ∧ normAmp (U.v i.slab) ^ 2 ≤ C * d)
    (he' : ∀ i j : StationCompactSource D, normAmp (U.v i.slab-U.v j.slab) ^ 2 ≤
      C * (c.hbar * (energyForm positive D.B (U.read H i.val - U.read H j.val)).toReal)) :
    ∃ V : Inverse H D positive C, V.read = U.read H ∧
      (∀ J : StationCompactSource D, V.f (V.read J.val) =ᵐ[volume] U.incident J) ∧
      (∀ F, ¬completed D.B F → V.f F = 0) := by
  have hb : 0 < D.B := D.regular.2.2.2.2.2.2.1
  have hb' : 0 < b := D.regular.2.2.2.2.1
  have hDense := faceEnergy_dense_of_core (D := D) (read := U.read H)
    (fun J hJ => U.read_energy H ⟨J,hJ⟩) hd
  have hApprox (G : Profile) (hG : energyDomain positive D.B G) (ε : ℝ) (hε : 0 < ε) :
      ∃ i : StationCompactSource D, energyForm positive D.B (U.read H i.val - G) < ENNReal.ofReal ε := by
    obtain ⟨J,hJ,h⟩ := hDense G hG ε hε
    exact ⟨⟨J,hJ⟩,h⟩
  obtain ⟨f,hoff,hread,hlin,hnorm,ht⟩ := faceHalfSource_extension hb hC
    (U.read_energy H) U.incident_valid hApprox hu hl
  have hKernel (J : StationCompactSource D) := hK J.property (U.green J.slab).1
    (U.green J.slab).2.1 (U.read_energy H J) (hg J) (U.incident_valid J) (U.dual J.slab) hC (hl J)
  refine ⟨⟨hs,U.read H,f,?_,fun J hJ => (hKernel ⟨J,hJ⟩).1,hDense,hlin,hnorm,?_,?_⟩,
    rfl,hread,hoff⟩
  · intro J hJ
    let i : StationCompactSource D := ⟨J,hJ⟩
    obtain ⟨h₀,h₁⟩ := hKernel i
    exact ⟨U.read_energy H i,⟨U.R i.slab,U.A i.slab,(U.green i.slab).1,(U.green i.slab).2.1,
      ((U.trace J hJ).2 H).1,fun h => h₁.mp (h₀.mp h)⟩,U.incident_dual i (hread i)⟩
  · intro F hF
    obtain ⟨i,hi⟩ := faceEnergy_approx hb (U.read_energy H) hApprox hF
    apply faceWeight_extension hb hb' hC (U.read_energy H) U.incident_valid
      (fun j => (U.incident_weight j).1) _ (U.incident_weight_bounds hC he) hF
      (hnorm F hF.1).1 i hi (ht F hF.1 i (faceHalf_of_energy_tendsto hb hF
        (fun n => U.read_energy H (i n)) hi))
    intro j k
    rw [U.incident_weight_dist]
    have hℏ := c.quantum
    refine (mul_le_mul_of_nonneg_left (he' j k) (div_nonneg hb'.le hℏ.le)).trans_eq ?_
    field_simp
  · intro F G hF hG
    exact faceForm_extension hb (U.read_energy H) U.incident_valid hApprox hσ
      (fun F h => (hnorm F h).1) ht hF hG

end StationEnergyFamily

end QG.Scalar.Measurements.Stations
