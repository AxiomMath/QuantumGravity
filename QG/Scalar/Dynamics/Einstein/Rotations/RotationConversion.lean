import QG.Scalar.Dynamics.Einstein.Rotations.RotationCut
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadConversion
import QG.Scalar.Dynamics.Radiation.Shares.BroadExcluded

/-! The installed conversion is rapidly close to the identity at the broad moving centre. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation
open QG.Scalar.Integration.RegisteredSpeciesCompression QG.Scalar.Integration.RegisteredSpeciesBlocks QG.Scalar.Integration.RegisteredSplitting
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory (NewtonSoftLegs NewtonSoftPosition newton_soft_windows)
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private mass_mul_frequency from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredPrefix

open private broad_conversion_power from QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadConversion
open private broad_tail_absorb from QG.Scalar.Dynamics.Radiation.Shares.BroadExcluded

set_option autoImplicit false

/-- Both orientations of the installed conversion fix each joint column up to
arbitrary inverse-power accuracy at the broad moving centre. -/
theorem rotation_conversion {c : Constants} {L : ℕ → ℝ} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y) {D : PairDyads} {s : Schedule}
    {stage : ℕ → ℕ} {a : ℝ} {ha : 0 < a} {K : ℕ → Op completedHilbert} {B : ℝ}
    {first : ℕ} {V : Unitary completedHilbert completedHilbert}
    (hR : Installed D c s stage ha K B first V) (hB : 0 < B)
    (hK : NewtonSoftPosition c first K) (sign : Bool) :
    let u := fun n => L n • toAmp c (y n)
    RotationPrice c L u (fun _ w => ‖(if sign then V else V.symm) w - w‖) := by
  intro u
  let U : Unitary completedHilbert completedHilbert := if sign then V else V.symm
  refine (broadColumnPrice_of_rapid (a := u) (U := fun _ => U) hL ?_).2
  intro φ hφ R price v hv p hp
  let l := L ∘ φ
  have hl : Tendsto l atTop atTop := hL.comp hφ
  have hCentre : BroadCentre c l (u ∘ φ) := (hy.comp hφ).centre
  have hF : (base c).F = completedSectors.fock c.hbar := rfl
  have hCut := hv.cut completedSectors hF hl hCentre (p+1) (by positivity)
  have hLegRate := broad_conversion_power hl
    (show (-(57/100) : ℝ) < -1/4 by norm_num) (mass_pos c)
  have hEnergyRate := broad_conversion_power hl (show (201/200 : ℝ) < 2 by norm_num)
    (div_pos (mass_pos c) (by norm_num : (0 : ℝ) < 4))
  filter_upwards [hCut, hLegRate, hEnergyRate, hl.eventually_ge_atTop 2]
    with n hn hLegRate hEnergyRate hLarge
  obtain ⟨(z : completedHilbert.E), hzNear, hzNorm, hzLeg, hzEnergy⟩ := hn
  let w : completedHilbert.E := pulseLabFrame (base c) completedSectors (l n) (u (φ n)) (v n)
  have hPos : 0 < l n := by linarith
  have hLegScale : ((l n)^2)^(-(1/8) : ℝ) = (l n)^(-1/4 : ℝ) := by
    rw [← Real.rpow_natCast (l n) 2, ← Real.rpow_mul hPos.le]
    norm_num
  have hSoft : NewtonSoftLegs c ((l n)^2) completedSectors z := by
    intro m
    filter_upwards [hzLeg m] with k hk hNe i
    have hOne : c.hbar * ‖k i‖ ≤ (l n)^(-(57/100) : ℝ) :=
      le_of_not_gt fun hi => hNe (hk ⟨i, hi⟩)
    rw [hLegScale]
    apply (mul_lt_mul_iff_of_pos_left (mass_pos c)).mp
    rw [mass_mul_frequency]
    exact hOne.trans_lt hLegRate
  have hBound : boundedEnergy (base c) (c.mass * (l n)^2 / 4) z := by
    apply boundedEnergy_mono _ hzEnergy
    calc
      (l n)^(201/200 : ℝ) ≤ (c.mass/4)*(l n)^(2 : ℝ) := hEnergyRate.le
      _ = (c.mass/4)*(l n)^2 :=
        congrArg (fun e : ℝ => (c.mass/4)*e) (Real.rpow_natCast (l n) 2)
      _ = c.mass * (l n)^2 / 4 := by ring
  have hBoth := newton_soft_windows hR hB hK hSoft hBound
  have hFix : U z = z := by
    cases sign
    · exact hBoth.2
    · exact hBoth.1
  have hNear : ‖w - z‖ ≤ (l n)^(-(p+1))*price n := hzNear
  change ‖U w - w‖ ≤ (l n)^(-p)*price n
  calc
    _ ≤ ‖U w - U z‖ + ‖U z - w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖w - z‖ + ‖w - z‖ := by
      rw [← map_sub, LinearIsometryEquiv.norm_map, hFix, norm_sub_rev z w]
    _ ≤ (l n)^(-(p+1))*price n + (l n)^(-(p+1))*price n := add_le_add hNear hNear
    _ = 2 * ((l n)^(-(p+1)) * price n) := by rw [two_mul]
    _ ≤ _ := broad_tail_absorb hPos hLarge ((norm_nonneg _).trans hzNorm)

end QG.Scalar.Dynamics.Einstein
