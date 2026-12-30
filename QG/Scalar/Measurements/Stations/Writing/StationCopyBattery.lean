import QG.Scalar.Measurements.Stations.Pulses.StationPredictionReaderIdle
import QG.Oscillator.Dynamics
import QG.Scalar.Fields.Operators.StrongUnitaryComparison
import QG.Scalar.Scattering.Collision.Generators.StrongInteractionLimit
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedWeylDensity
import QG.Spectral.Continuous

/-! The equipment wait and the strongly continuous pulse generator in its interaction picture. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares
open private splitLeft_strong from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedWeylDensity
open private tendsto_unitary_symm_apply from QG.Scalar.Fields.Operators.StrongUnitaryComparison

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- Wait on the equipment while leaving the field leg unchanged. -/
def stationCopyBattery (lab : Apparatus x) (L a s : ℝ) : Unitary lab.H lab.H :=
  stationPrefixIdleLift (Records.swapLegs lab.split)
    (Oscillator.waitUnitary c.hbar lab.A (L*(s-a)))

theorem stationCopyBattery_op (lab : Apparatus x) (L a s : ℝ) :
    unitaryOp (stationCopyBattery lab L a s) =
      lab.split.right.pull (unitaryOp (Oscillator.waitUnitary c.hbar lab.A (L*(s-a)))) :=
  stationPrefixIdleLift_op (Records.swapLegs lab.split)
    (Oscillator.waitUnitary c.hbar lab.A (L*(s-a)))

/-- The lifted equipment wait is strongly continuous at every real time. -/
theorem stationCopyBattery_continuous (lab : Apparatus x) (L a : ℝ) (v : lab.H.E) :
    Continuous (fun s => stationCopyBattery lab L a s v) := by
  let U (s : ℝ) := Oscillator.waitUnitary c.hbar lab.A (L*(s-a))
  let J := Records.swapLegs lab.split
  have hEquipment (u : lab.equipment.E) : Continuous (fun s => unitaryOp (U s) u) := by
    change Continuous (fun s => lab.A.bounded (forward c.hbar (L*(s-a))) u)
    exact QG.Spectral.continuousBoundedOrbit lab.A u
      (by unfold Function.uncurry forward; fun_prop)
      zero_le_one (fun s e => (QG.Recognition.forwardNorm c.hbar (L*(s-a)) e).le)
  have hLift (s : ℝ) :
      J.left.pull (unitaryOp (U s)) = unitaryOp (stationCopyBattery lab L a s) :=
    (stationCopyBattery_op lab L a s).symm
  apply continuous_iff_continuousAt.mpr
  intro s
  have hStrong := splitLeft_strong J (A := fun r => unitaryOp (U r)) (T := unitaryOp (U s))
    (fun r : ℝ => (U r).toLinearIsometry.norm_toContinuousLinearMap_le)
    (fun u => (hEquipment u).continuousAt (x := s)) v
  simp only [hLift] at hStrong
  exact hStrong

/-- The pulse vanishes locally wherever the matrix continuity on the time slab is unavailable. -/
theorem stationCopyBattery_drive (lab : Apparatus x) (L a t T : ℝ)
    {h : ℝ → ℝ} {σ : ℝ} (hp : pulse h σ) (hl : 0 < t-σ) (hr : t+σ < T)
    (A : ℝ → Op lab.H) (hn : ∀ s, ‖A s‖ ≤ 1)
    (hc : ∀ v, ContinuousOn (fun s => A s v) (Set.Icc 0 T)) (v : lab.H.E) :
    Continuous fun s => ((-Complex.I * (h (s-t):ℂ)) •
      ((1 : Op lab.H) + pullOp (stationCopyBattery lab L a s) (A s))) v := by
  let B := stationCopyBattery lab L a
  have hShape : Continuous (fun s : ℝ => -Complex.I * (h (s-t):ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp
      ((hp.2.1 0).continuous.comp (continuous_id.sub continuous_const)))
  apply continuous_iff_continuousAt.mpr
  intro s
  by_cases hs : s ∈ Ioo 0 T
  · have hB (u : lab.H.E) : Tendsto (fun r => B r u) (𝓝 s) (𝓝 (B s u)) :=
      (stationCopyBattery_continuous lab L a u).continuousAt
    have hFixed : Tendsto (fun r => A r (B s v)) (𝓝 s) (𝓝 (A s (B s v))) :=
      ((hc (B s v)) s ⟨hs.1.le, hs.2.le⟩).continuousAt (Icc_mem_nhds hs.1 hs.2)
    have hReached : Tendsto (fun r => A r (B r v)) (𝓝 s) (𝓝 (A s (B s v))) :=
      Scattering.tendsto_apply_of_uniform_bound hn (hB v) hFixed
    have hPull : ContinuousAt (fun r => pullOp (B r) (A r) v) s :=
      QG.Boson.unitary_tendsto_apply (tendsto_unitary_symm_apply hB) hReached
    simp only [smul_apply, add_apply, one_apply_eq_self]
    exact hShape.continuousAt.smul (continuousAt_const.add hPull)
  · have hOutside : s - t ∉ tsupport h := by
      intro hmem
      have hBand := hp.2.2.1 hmem
      exact hs ⟨by linarith [hBand.1], by linarith [hBand.2]⟩
    have hShift : Tendsto (fun r : ℝ => r - t) (𝓝 s) (𝓝 (s-t)) :=
      (continuous_id.sub continuous_const).continuousAt
    have hZero : (fun r => h (r-t)) =ᶠ[𝓝 s] (fun _ => 0) :=
      (notMem_tsupport_iff_eventuallyEq.mp hOutside).comp_tendsto hShift
    have hConst : ContinuousAt (fun _ : ℝ => (0 : lab.H.E)) s := continuousAt_const
    apply hConst.congr_of_eventuallyEq
    filter_upwards [hZero] with r hz
    simp [hz]

end QG.Scalar.Measurements.Stations
