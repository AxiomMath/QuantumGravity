import QG.Scalar.Dynamics.Radiation.Counting.LargeBroadWaitTangent
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadCompactFlight

/-! The fitted tangent of physical free flights with converging dates. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral QG.Scalar.Dynamics.Radiation
open QG.Scalar.Geometry (amplitudeSpace amplitudePoint)
open private point_repr from QG.Scalar.Geometry.Normalization.EpochProjection
open private broadFlightEquiv broadFlightMap broadFlightMap_point flightPoint_eq_iff
  from QG.Scalar.Dynamics.Radiation.Counting.LargeBroadWaitTangent
open private compactFlight_continuous from QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadCompactFlight

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 350000

/-- Convergence of the dates gives strong convergence of the inverse
one-particle flights and preserves the exact Weyl implementation. -/
theorem high_free_tangent {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {p : ℕ → ℝ} {t : ℝ} (hp : Tendsto p atTop (𝓝 t)) :
    FittedTangentAt S (fun n => translations x.F.charge c.hbar (-(p n),0)) atTop := by
  let P (a : ℝ) := broadFlightEquiv a
  let Q (n : ℕ) := (P (p n)).toContinuousLinearEquiv.restrictScalars ℝ
  have hInv (a : ℝ) {f : Amp} (hf : Amplitude f) :
      (P a).symm (amplitudePoint hf) = amplitudePoint (freeFlight_valid (-a) hf) := by
    apply (P a).injective
    rw [(P a).apply_symm_apply]
    change amplitudePoint hf = broadFlightMap a (amplitudePoint (freeFlight_valid (-a) hf))
    rw [broadFlightMap_point]
    apply (flightPoint_eq_iff _ _).mpr
    rw [← freeFlight_add_time, neg_add_cancel, freeFlight_zero]
  refine ⟨Q, P t, 1, ?_, ?_, .of_forall (fun n => ?_), .of_forall (fun n => ?_)⟩
  · intro n u v
    change (⟪P (p n) u, P (p n) v⟫_ℂ).im = _
    rw [(P (p n)).inner_map_map]
  · intro u
    obtain ⟨f, hf, rfl⟩ := point_repr u
    change Tendsto (fun n => (P (p n)).symm (amplitudePoint hf)) atTop
      (𝓝 ((P t).symm (amplitudePoint hf)))
    simp only [hInv]
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun n => ampLp (freeFlight (-(p n)) f)) atTop (𝓝 (ampLp (freeFlight (-t) f)))
    exact (compactFlight_continuous hf).continuousAt.tendsto.comp hp.neg
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    change ‖(P (p n)).symm u‖ ≤ 1 * ‖u‖
    rw [(P (p n)).symm.norm_map, one_mul]
  · intro f g hf hg h v
    change broadFlightMap (p n) (amplitudePoint hf) = amplitudePoint hg at h
    rw [broadFlightMap_point] at h
    have hD := S.displacement_congr (freeFlight_valid (p n) hf) hg
      ((flightPoint_eq_iff _ _).mp h)
    rw [translations_time, translations_time, hF, ← hD]
    exact (S.free_displacement c.quantum (p n) hf v).symm

end QG.Scalar.Fields
