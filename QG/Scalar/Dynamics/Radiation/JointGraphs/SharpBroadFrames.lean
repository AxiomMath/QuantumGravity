import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadVacuumCount
import QG.Scalar.Scattering.Collision.Generators.CoreDense
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

/-! Number domains for both laboratory frames and approximation in a fixed energy cap. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Recognition Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Geometry.PhysicalNumberWeylGraph (displacement_number_graph)
open private number_nonnegative from QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow
open private broadWait_number_scaling from QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadVacuumCount
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense
open private reached_wait_capped_power
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- A fourth number moment before the frame change supplies the third
number graph for both the scaled vector and the displaced scaled vector. -/
theorem broad_frames (c : Constants) {L : ℝ} (hL : 1 ≤ L) {f : Amp} (hf : Amplitude f)
    {v : completedHilbert.E} (hN : v ∈ ((base c).F.number.power 4).domain) :
    let S := completedSectors.scaling L
    let U := (completedSectors.displacement (L • f)).trans S
    (∃ z, Graph ((base c).F.number.power 3) (S v) z) ∧
      ∃ z, Graph ((base c).F.number.power 3) (U v) z := by
  intro S U
  let N : Spectrum completedHilbert := (base c).F.number
  have hScale : Transported N N S :=
    broadWait_number_scaling (x := base c) (zero_lt_one.trans_le hL)
  obtain ⟨w, hw⟩ := graphExists.mp hN
  obtain ⟨z, hz, _⟩ := powerMono (number_nonnegative (base c).F)
    (by norm_num : (3 : ℝ) ≤ 4) hw
  have hOrder : ((3 + 1 : ℕ) : ℝ) = 4 := by norm_num
  have hLabel : Amplitude (L • f) := by
    simpa only [Complex.coe_smul] using amplitude_smul (L : ℂ) hf
  obtain ⟨q, hq, _⟩ := displacement_number_graph (base c).F hLabel 3 (hOrder.symm ▸ hw)
  refine ⟨⟨S z, (transportPower hScale 3 v z).mp hz⟩, ⟨S q, ?_⟩⟩
  change Graph (N.power 3) (S ((base c).F.D (L • f) v)) (S q)
  have hq' : Graph ((base c).F.number.power 3) ((base c).F.D (L • f) v) q := by
    simpa only [Nat.cast_ofNat] using hq
  exact (transportPower hScale 3 _ q).mp hq'

/-- Finite-count approximants preserve the original energy cap and give
columns in every integer energy and number domain. -/
theorem broad_count_core {c : Constants} {E : ℝ} {v : completedHilbert.E}
    (hE : 0 ≤ E) (hv : boundedEnergy (base c) E v) :
    ∀ ε > (0 : ℝ), ∃ u : movingEnergyCore (completedSectors.fock c.hbar).energy,
      boundedEnergy (base c) E u.1 ∧ ‖u.1‖ ≤ ‖v‖ ∧ ‖v-u.1‖ ≤ ε ∧
        ∀ m : ℕ, u.1 ∈ ((base c).F.number.power m).domain := by
  intro ε hε
  let N : Spectrum completedHilbert := (base c).F.number
  let A : Spectrum completedHilbert := (completedSectors.fock c.hbar).energy
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp (spectrum_Iic_tendsto N v) ε hε).exists
  let P : Op completedHilbert := N.P (Iic (n : ℝ))
  let x := P v
  have hx : boundedEnergy (base c) E x :=
    (DFunLike.congr_fun (number_energy_commute (base c) n E).eq.symm v).trans (congrArg P hv)
  have hxN : P x = x := by
    change (N.P (Iic (n : ℝ)) * N.P (Iic (n : ℝ))) v = N.P (Iic (n : ℝ)) v
    rw [← N.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hxCore : x ∈ movingEnergyCore A := by
    apply (Submodule.mem_iInf _).mpr
    intro m
    obtain ⟨z, hz, _⟩ := reached_wait_capped_power A
      (completedSectors.energyScale c.quantum).nonnegative hE (Nat.cast_nonneg m) hx
    exact hz.1
  refine ⟨⟨x, hxCore⟩, hx, (fromSpectral N).toEvents.contract measurableSet_Iic v, ?_, ?_⟩
  · change ‖v-x‖ ≤ ε
    rw [← dist_eq_norm, dist_comm]
    exact hn.le
  · intro m
    obtain ⟨z, hz, _⟩ := reached_wait_capped_power N
      (number_nonnegative (base c).F) (Nat.cast_nonneg n) (Nat.cast_nonneg m) hxN
    exact hz.1

end QG.Scalar.Dynamics.Radiation
