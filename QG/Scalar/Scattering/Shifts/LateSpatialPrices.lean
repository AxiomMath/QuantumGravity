import QG.Scalar.Scattering.Shifts.LateSpatialGlobal
import QG.Scalar.Scattering.Shifts.LateSpatialSpin
import QG.Scalar.Scattering.Shifts.LateSpatialSoft
import QG.Scalar.Scattering.Shifts.LateSpatialDensity
import QG.Scalar.Scattering.Shifts.LateShiftAction

/-! The complete physical shift with both spin transports at the common
measured gate. All smoothing parameters are removed in the applied
estimate on a finite count window. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.HardShift

namespace LateSpatialZone

private theorem ramp_local {c : Constants} {u : ℝ → LateSpatialArgs → ℝ}
    (hu : LateLocal (region c) u) :
    LateLocal (region c) (fun η z => lateSpatialRamp (u η z)) := by
  have h : LipschitzWith 1 lateSpatialRamp :=
    (LipschitzWith.id.max_const (0 : ℝ)).min_const (1 : ℝ)
  refine hu.contraction lateSpatialRamp fun a b => ?_
  simpa only [NNReal.coe_one,one_mul] using h.norm_sub_le a b

private theorem ramps (c : Constants) :
    LateLocal (region c) (fun η z => lateSpatialMask z.1 η z.2.1) := by
  have h := (out_total c).fst.sub (args c).fst
  have g := (cone_local c).sub LateLocal.parameter
  exact (ramp_local (h.div LateLocal.parameter LateFloor.parameter)).mul
    (ramp_local (g.div LateLocal.parameter LateFloor.parameter))

theorem formula_local (c : Constants) (B : ℝ) (i : Fin 2) (a : Spins 3) (s : Spins 2) :
    LateLocal (region c) (fun η z => lateSpatialFormula c B z.1 η i a s z.2.1 z.2.2) := by
  have hr := ((args c).snd.fst.leg 2).norm
  have h₂ := (LateLocal.const 2).mul hr
  have hf : LateFloor (region c) (fun _ z => 2 * radius z.2.1) :=
    (LateFloor.const two_pos).mul (floor c fun _ _ h => h.outgoing 2)
  have h := ((LateLocal.const (-c.vertex)).mul (mask_local c B)).div h₂ hf
  have hp := LateLocal.prod Finset.univ (fun j => spin_entry_local c j (s j) (a j.castSucc))
  have row := ((h.mul (soft_local c i (a 2))).mul hp).mul (density_local c i)
  exact ((ramps c).mul row).div (jac_local c).1 (jac_local c).2

end LateSpatialZone

theorem late_spatial_prices {c : Constants} {B : ℝ} (hB : 0 < B) (hb : B ≤ c.mass/2) :
    LateSpatialPrices c B :=
  late_spatial_global hB hb (LateSpatialZone.formula_local c B)

/-- Uniform split propagation for the gated skew shift at every physical
normalization, with one extra outgoing occupation. -/
theorem late_shift_gated {c : Constants} (x : Realized c) (ϑ : Cutoff)
    {B : ℝ} (hB : 0 < B) (hb : B ≤ c.mass/2) (N : ℕ) :
    LateManyAction x N (N+1) (hardShiftGatedSkew hB hb) :=
  late_shift_action x ϑ hB hb (late_spatial_prices hB hb) N

end QG.Scalar.Scattering
