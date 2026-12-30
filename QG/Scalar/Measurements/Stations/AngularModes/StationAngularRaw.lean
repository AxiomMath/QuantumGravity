import QG.Scalar.Measurements.Stations.AngularModes.StationAngularBump
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularDifferentiate
import QG.Scalar.Measurements.Stations.AngularModes.StationOddMoment

/-! The N⁻²-scaled angular potentials, before applying the odd multiplier. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations.StationAngularCutoff

set_option autoImplicit false

variable {O : Disk} {p : ℕ} (T : StationAngularCutoff O p)

theorem bump_nonzero_first (x : Space3) (hx : x ∈ tsupport T.bump) : x 0 ≠ 0 :=
  right_ne_zero_of_mul (T.bump_chart hx).1.ne'

/-- A single real carrier on this disk, normalized before synthesis. -/
def raw (N : ℝ) (m : ℕ × ℕ) : Function3 :=
  stationAngularWave T.bump p (fun _ : Unit => m) 0 (fun _ => (N^2)⁻¹)

theorem raw_apply (N : ℝ) (m : ℕ × ℕ) (x : Space3) :
    T.raw N m x = T.bump x *
      ((N^2)⁻¹ * stationAngularOsc ((p:ℝ)*m.1) ((p:ℝ)*m.2) 0 x) := by
  simp only [raw,stationAngularWave,stationAngularPacket,Fintype.sum_unique,Pi.zero_apply]
  rfl

theorem raw_supported (N : ℝ) (m : ℕ × ℕ) :
    ContDiff ℝ ∞ (T.raw N m) ∧ HasCompactSupport (T.raw N m) ∧
      tsupport (T.raw N m) ⊆ O.region := by
  have hs : tsupport (T.raw N m) ⊆ tsupport T.bump := by
    rw [show T.raw N m = T.bump * (fun x =>
      (N^2)⁻¹ * stationAngularOsc ((p:ℝ)*m.1) ((p:ℝ)*m.2) 0 x) from funext (T.raw_apply N m)]
    exact tsupport_mul_subset_left
  exact ⟨stationAngularWave_smooth T.bump_smooth T.bump_nonzero_first _ _ _ _,
    T.bump_compact.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans T.bump_region⟩

/-- The same coefficients are used for the packet integral and every
harmonic pairing. -/
theorem raw_sum {ι : Type} [Fintype ι] (N : ℝ) (m : ι → ℕ × ℕ) (a : ι → ℝ) :
    stationPotentialSum (fun i => T.raw N (m i)) a =
      stationAngularWave T.bump p m 0 (fun i => a i / N^2) := by
  funext x
  simp only [stationPotentialSum,raw_apply,stationAngularWave,stationAngularPacket,Finset.mul_sum,
    Pi.zero_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold stationAngularPhase stationAngularOsc
  ring

end QG.Scalar.Measurements.Stations.StationAngularCutoff
