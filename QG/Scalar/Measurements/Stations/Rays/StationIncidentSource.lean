import QG.Scalar.Measurements.Stations.Variation.StationEnergyFamily
import QG.Scalar.Measurements.NullFaces.Flux.FaceSourceExtensionWeight

/-! The incident representative and its exact energy units for each compact Ward source. -/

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

open private amplitude_congr from QG.Scalar.Geometry.Flow.Composition

abbrev StationCompactSource (D : Diamond e b z) := {J : Source // completeIn D J}

def StationCompactSource.slab (J : StationCompactSource D) : StationSlabSource D := ⟨J.val,J.property.1⟩

namespace StationEnergyFamily

variable (U : StationEnergyFamily D positive)

def incident (J : StationCompactSource D) : Amp := -toAmp c (U.v J.slab)

theorem incident_valid (J : StationCompactSource D) : Amplitude (U.incident J) :=
  amplitude_neg (U.core J.slab).2

theorem read_energy (H : Harmonics) (J : StationCompactSource D) :
    energyDomain positive D.B (U.read H J.val) :=
  ((U.trace J.val J.property).2 H).2

theorem incident_weight (J : StationCompactSource D) :
    Amplitude (faceWeight b (U.incident J)) ∧
    ampLp (faceWeight b (U.incident J)) = -Real.sqrt (b/c.hbar) • ampLp (U.v J.slab) := by
  have hb : 0 < b := D.regular.2.2.2.2.1
  have hv := X_zero_iff.mp ((U.core J.slab).1 0)
  let a := -Real.sqrt (b/c.hbar)
  have hscale : faceWeight b (U.incident J) =ᵐ[volume] (a:ℂ) • U.v J.slab := by
    filter_upwards [Measure.ae_ne volume (0 : Space3)] with k hk
    have hn : 0 < ‖k‖ := norm_pos_iff.mpr hk
    have h : Real.sqrt (b*‖k‖) * (Real.sqrt (c.hbar*‖k‖))⁻¹ = Real.sqrt (b/c.hbar) := by
      rw [← div_eq_mul_inv,← Real.sqrt_div (by positivity),mul_div_mul_right _ _ hn.ne']
    change Real.sqrt (b*‖k‖) • (-((Real.sqrt (c.hbar*‖k‖))⁻¹ • U.v J.slab k)) =
      a • U.v J.slab k
    rw [smul_neg,smul_smul,h,show a = -Real.sqrt (b/c.hbar) from rfl,neg_smul]
  have hs := amplitude_smul (a:ℂ) hv
  have hw := amplitude_congr hscale.symm hs
  exact ⟨hw,(ampLp_congr hw hs hscale).trans (ampLp_smul _ hv)⟩

theorem incident_weight_norm (J : StationCompactSource D) :
    normAmp (faceWeight b (U.incident J)) ^ 2 = (b/c.hbar) * normAmp (U.v J.slab) ^ 2 := by
  have hb : 0 < b := D.regular.2.2.2.2.1
  obtain ⟨hw,he⟩ := U.incident_weight J
  rw [← ampLp_norm hw,he,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,neg_sq,
    Real.sq_sqrt (div_nonneg hb.le c.quantum.le),ampLp_norm (X_zero_iff.mp ((U.core J.slab).1 0))]

theorem incident_weight_dist (J K : StationCompactSource D) :
    ‖ampLp (faceWeight b (U.incident J)) - ampLp (faceWeight b (U.incident K))‖ ^ 2 =
      (b/c.hbar) * normAmp (U.v J.slab - U.v K.slab) ^ 2 := by
  have hb : 0 < b := D.regular.2.2.2.2.1
  have hv (i : StationCompactSource D) := X_zero_iff.mp ((U.core i.slab).1 0)
  rw [(U.incident_weight J).2,(U.incident_weight K).2,← smul_sub,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs,neg_sq,Real.sq_sqrt (div_nonneg hb.le c.quantum.le),
    ← ampLp_sub (hv J) (hv K),ampLp_norm (amplitude_sub (hv J) (hv K))]

theorem incident_dual (J : StationCompactSource D) {g : Amp} (he : g =ᵐ[volume] U.incident J) :
    initialDual D J.val g := by
  intro v
  rw [realFrame_pair_congr (EventuallyEq.refl _ _) he]
  exact U.dual J.slab v

end StationEnergyFamily

end QG.Scalar.Measurements.Stations
