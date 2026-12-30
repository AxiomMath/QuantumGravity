import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalVarianceQuadrature
import QG.Scalar.BlackHoles.Microscopic.Emission.MainTerminalCapacityRemainder

/-! Deterministic Euler defects and terminal curvature on the fitted cut. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ENNReal Topology

namespace QG.Scalar.Microscopic.PhysicalProjectedTransport

open QG.Scalar.Evaporation AutonomousScoreLimit AutonomousScoreTransport AutonomousMomentTransport
open MainMassReference MainMassFlight PhysicalThird PhysicalVarianceQuadrature
open private physical_flights_position_eq from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalVarianceQuadrature
open private derivative_slope abs_sub_le_of_interior_derivative from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalVarianceMesh

variable {F : Barrier}

/-- The entropy reference is sampled at the same completed contacts of
the reciprocal flight, with zero entropy at the join. -/
def InstalledEntropyReference (W : Cut F) : Prop :=
  ∃ lo : ℝ, ∃ flight : RateBand (mainMassRate W.mesh F) lo (IdleLaw.mass W.setting W.initial / W.setting.2.1),
    (W.steps : ℝ) * physicalStep W.setting ≤ flight.duration ∧
    ∀ j ≤ W.steps, W.reference j 1 = flightEntropy flight ((j : ℝ) * physicalStep W.setting)

theorem installedEntropy_eq (W : Cut F) (hflow : InstalledEntropyReference W)
    {lo : ℝ} (flight : RateBand (mainMassRate W.mesh F) lo (IdleLaw.mass W.setting W.initial / W.setting.2.1))
    (hstep : 0 ≤ physicalStep W.setting) (htime : (W.steps : ℝ) * physicalStep W.setting ≤ flight.duration)
    {j : ℕ} (hj : j ≤ W.steps) :
    W.reference j 1 = flightEntropy flight ((j : ℝ) * physicalStep W.setting) := by
  obtain ⟨_, installed, htime', hinstalled⟩ := hflow
  rw [hinstalled j hj, flightEntropy, flightEntropy]
  have ht : (j : ℝ) * physicalStep W.setting ≤ (W.steps : ℝ) * physicalStep W.setting :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hstep
  have hnonneg : 0 ≤ (j : ℝ) * physicalStep W.setting := mul_nonneg (Nat.cast_nonneg _) hstep
  apply intervalIntegral.integral_congr
  intro t ht'
  rw [uIcc_of_le hnonneg] at ht'
  change mainEntropyRate W.mesh F (installed.position t) = mainEntropyRate W.mesh F (flight.position t)
  rw [physical_flights_position_eq installed flight
    ⟨ht'.1, (ht'.2.trans ht).trans htime'⟩ ⟨ht'.1, (ht'.2.trans ht).trans htime⟩]

/-- The terminal mismatch in the score is the selected center's difference from the
finite-design ODE center on the same cut. -/
theorem cutoffCenterMismatch_eq (W : Cut F) (hflow : InstalledEntropyReference W)
    {lo : ℝ} (flight : RateBand (mainMassRate W.mesh F) lo (IdleLaw.mass W.setting W.initial / W.setting.2.1))
    (hstep : 0 ≤ physicalStep W.setting) (htime : (W.steps : ℝ) * physicalStep W.setting ≤ flight.duration)
    (hR : W.radius = W.setting.2.1)
    (hmass : W.radius * W.reference W.steps 0 = W.setting.2.1 * physicalSample flight W.steps) :
    (W.radius ^ 2 * W.reference W.steps 1 - W.radius ^ 2 * W.mesh.rate * (W.reference W.steps 0) ^ 2) /
      W.radius - W.center = paperCenter W flight - W.center := by
  rw [sampledMass_eq W flight hR hmass, installedEntropy_eq W hflow flight hstep htime le_rfl, paperCenter]
  field_simp [W.radius_pos.ne']

private theorem abs_sub_drift_le (W : Cut F) {x G : ℝ}
    (hG : ∀ z ∈ Icc x 2, ∀ i, |physicalDrift W.mesh F z i| ≤ G ∧
      |physicalDriftDerivative W.mesh F z i| ≤ G ∧
      HasDerivAt (fun y => physicalDrift W.mesh F y i) (physicalDriftDerivative W.mesh F z i) z)
    (i : Fin 2) {u v : ℝ} (hu : u ∈ Icc x 2) (hv : v ∈ Icc x 2) :
    |physicalDrift W.mesh F u i - physicalDrift W.mesh F v i| ≤ G * |u - v| :=
  abs_sub_le_of_interior_derivative (fun z hz => (hG z hz i).2.2.continuousAt.continuousWithinAt)
    (fun z hz => (hG z (Ioo_subset_Icc_self hz) i).2.2)
    (fun z hz => (hG z (Ioo_subset_Icc_self hz) i).2.1) hu hv

/-- The finite-design entropy sample has the same quadratic Euler
defect order as the mass sample. Only interior derivatives of the
clamped mass flow are needed in each cell. -/
theorem flightEntropy_euler_defect (W : Cut F) {lo x G : ℝ}
    (flight : RateBand (mainMassRate W.mesh F) lo (IdleLaw.mass W.setting W.initial / W.setting.2.1))
    (hM : 0 < W.setting.2.1) (hL : 0 < length₂ W.setting) (hlo : 0 < lo)
    (hG₀ : 0 ≤ G) (hrange : ∀ t, flight.position t ∈ Icc x 2)
    (hG : ∀ z ∈ Icc x 2, ∀ i, |physicalDrift W.mesh F z i| ≤ G ∧
      |physicalDriftDerivative W.mesh F z i| ≤ G ∧
      HasDerivAt (fun y => physicalDrift W.mesh F y i) (physicalDriftDerivative W.mesh F z i) z)
    (j : ℕ) (hj : ((j + 1 : ℕ) : ℝ) * physicalStep W.setting ≤ flight.duration) :
    let dt := physicalStep W.setting
    |flightEntropy flight (((j + 1 : ℕ) : ℝ) * dt) - flightEntropy flight ((j : ℝ) * dt) -
      dt * mainEntropyRate W.mesh F (physicalSample flight j)| ≤ G ^ 2 * dt ^ 2 := by
  let dt := physicalStep W.setting
  let u := (j : ℝ) * dt
  let v := ((j + 1 : ℕ) : ℝ) * dt
  have hdt := physicalStep_pos hM hL
  have hu : 0 ≤ u := mul_nonneg (Nat.cast_nonneg _) hdt.le
  have hstep : v - u = dt := by unfold v u; rw [Nat.cast_succ]; ring
  have huv : u < v := by linarith only [hstep, hdt]
  have hv : v ≤ flight.duration := hj
  have hEntropy (t : ℝ) := flightEntropy_hasDerivAt flight hM hL hlo t
  obtain ⟨t, ht, hslope⟩ := derivative_slope huv
    (fun t _ => (hEntropy t).continuousAt.continuousWithinAt) (fun t _ => hEntropy t)
  have htm : t ∈ Icc (0 : ℝ) flight.duration := ⟨hu.trans ht.1.le, ht.2.le.trans hv⟩
  have hum : u ∈ Icc (0 : ℝ) flight.duration := ⟨hu, huv.le.trans hv⟩
  have hX (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) flight.duration) :
      |-(mainMassRate W.mesh F (flight.position y))| ≤ G := by
    change |physicalDrift W.mesh F (flight.position y) 0| ≤ G
    exact (hG _ (hrange y) 0).1
  have hXdiff := abs_sub_le_of_interior_derivative flight.position_continuous.continuousOn
    (fun y hy => flight.position_hasDerivAt hy) hX htm hum
  have hdiff : |t - u| ≤ dt := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le), ← hstep]
    exact sub_le_sub_right ht.2.le _
  have hb := abs_sub_drift_le W hG 1 (hrange t) (hrange u)
  change |mainEntropyRate W.mesh F (flight.position t) -
    mainEntropyRate W.mesh F (flight.position u)| ≤ G * |flight.position t - flight.position u| at hb
  change |flightEntropy flight v - flightEntropy flight u -
    dt * mainEntropyRate W.mesh F (flight.position u)| ≤ _
  rw [hslope, hstep, ← mul_sub, abs_mul, abs_of_pos hdt]
  exact (mul_le_mul_of_nonneg_left (hb.trans
    (mul_le_mul_of_nonneg_left (hXdiff.trans (mul_le_mul_of_nonneg_left hdiff hG₀)) hG₀)) hdt.le).trans_eq (by ring)

end QG.Scalar.Microscopic.PhysicalProjectedTransport
