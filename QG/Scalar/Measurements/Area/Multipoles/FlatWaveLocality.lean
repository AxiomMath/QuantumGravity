import QG.Scalar.Measurements.Area.Multipoles.FlatWaveKirchhoff
import QG.Scalar.Measurements.NullFaces.Charts.FlatDiamond
import QG.Scalar.Measurements.Area.Multipoles.FlatMarkFlight
import QG.Scalar.Measurements.Survey.Apparatus.FlatAccess
import QG.Canonical.CarrierLabels

/-! Finite propagation for both original Cauchy slots at the vacuum mark. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open ScalarModel Boson QG.Boson.Labels QG.Canonical QG.Canonical.Null
open QG.Scalar.Geometry QG.Scalar.Geometry.AuxiliaryPrice
open private test_zero_off from QG.Scalar.Measurements.Survey.Apparatus.FlatAccess

private theorem sliceComponent_zero_off {O : Set Space3} {u : Slice}
    (hu : SliceSupport u O) (i : Component) {r : Space3} (hr : r ∉ O) :
    sliceComponent i u r = 0 := by
  rcases i with ⟨i,j⟩ | i
  · exact test_zero_off (hu.2 i j) hr
  · exact test_zero_off hu.1 hr

/-- Kirchhoff locality uses both real slots. The nearby sampling spheres
are needed for the derivative of the spherical mean of the position. -/
theorem flat_position_eq_zero_of_sampling {c : Constants} {z : Label} {O : Set Space3}
    (hz : pairSupport O z) (i : Component) (t : ℝ) (r : Space3)
    (h : ∀ᶠ s in 𝓝 t, ∀ᵐ ω ∂carrierKirchhoffSphere, r + s • ω ∉ O) :
    position (freeFlight t (energyData c z)) i r = 0 := by
  rw [flat_freeFlight_position_kirchhoff (CarrierLabels.smoothLabels c z) i t r]
  obtain ⟨hq,hv⟩ := CarrierLabels.readLabel c z i
  rw [hq,hv]
  have hmean : (fun s : ℝ =>
      s * ∫ ω, sliceComponent i z.1 (r + s • ω) ∂carrierKirchhoffSphere) =ᶠ[𝓝 t]
      fun _ => 0 := by
    filter_upwards [h] with s hs
    rw [integral_eq_zero_of_ae (hs.mono fun ω hω => sliceComponent_zero_off hz.1 i hω),
      mul_zero]
  rw [hmean.deriv_eq, deriv_const,
    integral_eq_zero_of_ae (h.self_of_nhds.mono fun ω hω =>
      sliceComponent_zero_off hz.2 i hω), mul_zero, add_zero]

/-- All components of the free flight of an exterior pair vanish at
every spacetime point of the original open diamond. -/
theorem flat_position_eq_zero_of_exterior {c : Constants} {z : Label} {b : ℝ}
    (hz : pairSupport {r | b < ‖r‖} z) (i : Component) {t : ℝ} {r : Space3}
    (h : ‖r‖ + |t| < b) :
    position (freeFlight t (energyData c z)) i r = 0 := by
  apply flat_position_eq_zero_of_sampling hz i
  have ht : ∀ᶠ s in 𝓝 t, ‖r‖ + |s| < b :=
    (isOpen_lt (continuous_const.add continuous_abs) continuous_const).mem_nhds h
  filter_upwards [ht] with s hs
  filter_upwards [ae_norm_le_one_carrierKirchhoffSphere] with ω hω
  have hshift : ‖s • ω‖ ≤ |s| := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg s) hω
  exact not_lt_of_ge ((norm_add_le r (s • ω)).trans (add_le_add_right hshift _)
    |>.trans hs.le)

/-- A pair supported in a ball propagates at speed one on both signed
time halves. This applies componentwise to the original TT and scalar wave. -/
theorem flat_position_eq_zero_of_interior {c : Constants} {z : Label} {b : ℝ}
    (hz : pairSupport (Metric.ball 0 b) z) (i : Component) {t : ℝ} {r : Space3}
    (h : b + |t| < ‖r‖) :
    position (freeFlight t (energyData c z)) i r = 0 := by
  apply flat_position_eq_zero_of_sampling hz i
  have ht : ∀ᶠ s in 𝓝 t, b + |s| < ‖r‖ :=
    (isOpen_lt (continuous_const.add continuous_abs) continuous_const).mem_nhds h
  filter_upwards [ht] with s hs
  filter_upwards [ae_norm_le_one_carrierKirchhoffSphere] with ω hω
  have hshift : ‖s • ω‖ ≤ |s| := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg s) hω
  rw [Metric.mem_ball, dist_zero_right]
  have hnorm := norm_sub_le (r + s • ω) (s • ω)
  rw [add_sub_cancel_right] at hnorm
  linarith

/-- The exterior premise of the canonical Ward sandwich follows on the
same stationary lift used to take the tangent. -/
theorem flatMark_outsideWard {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b : ℝ} {D : Diamond e b 0}
    (B : Dirichlet.StationaryEnergy c) (hB : e.lift = B.lift) (u : Label)
    (hu : pairSupport {r | b < ‖r‖} u) (p : Four) (hp : p ∈ D.domain) :
    deriv (fun a : ℝ => metricPath c e.lift (e.flow (energyData c (0 + a • u))) p) 0 = 0 ∧
    deriv (fun a : ℝ => scalarPath (e.flow (energyData c (0 + a • u))) p) 0 = 0 := by
  have ht : ‖p.2‖ + |p.1| < b := by
    rw [flatDiamond_domain] at hp
    exact hp
  constructor
  · have hZero : (fun i => Fin.cases (fun _ => (0 : ℝ))
        (fun i => Fin.cases 0 fun j => c.kappa * position (freeFlight p.1 (energyData c u))
          (tt i j) p.2) i) = (0 : Index → Index → ℝ) := by
      funext i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [flat_position_eq_zero_of_exterior hu _ ht]
    have hT := flatMark_metricFlight e B hB u p
    have he : (Matrix.of fun i =>
        Fin.cases (fun _ => (0 : ℝ)) (fun i => Fin.cases 0 fun j =>
          c.kappa * position (freeFlight p.1 (energyData c u)) (tt i j) p.2) i) =
        (0 : Tensor) := hZero
    rw [he] at hT
    exact hT.deriv
  · rw [(flatMark_scalarFlight e u p).deriv]
    exact flat_position_eq_zero_of_exterior hu sc ht

end QG.Scalar.Laboratory
