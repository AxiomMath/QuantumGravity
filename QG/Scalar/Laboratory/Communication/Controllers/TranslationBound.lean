import QG.Scalar.Laboratory.Controls.LabCutoffLowWait

/-! Spatial translation on the rotated range of a sharply capped dial. -/

noncomputable section
open Set

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition Spectral QG.Scalar.Laboratory.LabTriangle QG.Scalar.Laboratory.LabTriangle.PositionPacket
open private translation translation_apply from QG.Scalar.Laboratory.Dials.LabTriangleMoved

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

private theorem spatialTranslation_difference (a b : Space3) (v : x.H.E) :
    ‖x.F.charge.bounded (character c.hbar (0, a)) v -
      x.F.charge.bounded (character c.hbar (0, b)) v‖ =
    ‖x.F.charge.bounded (character c.hbar (0, a - b)) v - v‖ := by
  have he : ((0, a) : Four) = (0, b) + (0, a - b) := by
    ext <;> simp [add_sub_cancel]
  have h := boundedMul x.F.charge (charBB c.hbar (0, b)) (charBB c.hbar (0, a - b))
  have ha : x.F.charge.bounded (character c.hbar (0, a)) v =
      translation x (0, b) (x.F.charge.bounded (character c.hbar (0, a - b)) v) := by
    rw [translation_apply, h, ← charAdd, ← he]
  rw [ha, ← translation_apply x (0, b) v, ← map_sub, LinearIsometryEquiv.norm_map]

/-- The rotated unit ball under a dial with free energy at most `D / S`
has spatial-character Lipschitz coefficient `D * ‖d‖ / (S * c.hbar)`. -/
theorem dial_translation_le_of_inverseScale_cutoff {S D : ℝ} (hS : 0 < S) (hD : 0 ≤ D)
    {d : Op x.H} (hRange : range d ⊆ range (x.F.energy.P (Iic (D / S))))
    (Y : Forty) (a b : Space3) (v : x.H.E) (hv : ‖v‖ ≤ 1) :
    ‖x.F.charge.bounded (character c.hbar (0, a)) (x.F.boost (triangle.pose Y) (d v)) -
      x.F.charge.bounded (character c.hbar (0, b)) (x.F.boost (triangle.pose Y) (d v))‖ ≤
      (D * ‖d‖ / (S * c.hbar)) * ‖a - b‖ := by
  let P := x.F.energy.P (Iic (D / S))
  let U := x.F.boost (triangle.pose Y)
  have hP : P * P = P := by
    have h := x.F.energy.inter (Iic (D / S)) (Iic (D / S)) measurableSet_Iic measurableSet_Iic
    rw [inter_self] at h
    exact h.symm
  have hFixed : P (d v) = d v := by
    obtain ⟨u, hu⟩ := hRange (mem_range_self v)
    rw [← hu]
    exact DFunLike.congr_fun hP u
  have hComm : Commute P (unitaryOp U) :=
    energyProjection_commute_restBoost x measurableSet_Iic (triangle.pose Y) (triangle.stationary Y)
  have hFixedU : P (U (d v)) = U (d v) := by
    calc
      _ = U (P (d v)) := DFunLike.congr_fun hComm.eq (d v)
      _ = _ := by rw [hFixed]
  obtain ⟨p, hp, hpLe⟩ := centeredMomentum_of_freeEnergyProjection x (div_nonneg hD hS.le) hFixedU
  have hu : ‖U (d v)‖ ≤ ‖d‖ := by
    rw [LinearIsometryEquiv.norm_map]
    exact (d.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  have hL : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hscale : c.length⁻¹ * c.length = 1 := inv_mul_cancel₀ hL.ne'
  have ht := shiftOrigin_le_raw x c.length⁻¹ (a - b) hp
  have hShift :
      ‖x.F.charge.bounded (character c.hbar (0, a - b)) (U (d v)) - U (d v)‖ ≤
        ‖a - b‖ * (c.hbar⁻¹ * ‖p‖) := by
    have hunit : |c.length⁻¹| * (c.length / c.hbar) = c.hbar⁻¹ := by
      rw [abs_of_pos (inv_pos.mpr hL), ← mul_div_assoc, hscale, one_div]
    simpa only [shiftOrigin, hscale, one_smul, hunit] using ht
  rw [spatialTranslation_difference]
  calc
    _ ≤ ‖a - b‖ * (c.hbar⁻¹ * ‖p‖) := hShift
    _ ≤ ‖a - b‖ * (c.hbar⁻¹ * ((D / S) * ‖d‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hpLe.trans (mul_le_mul_of_nonneg_left hu
          (div_nonneg hD hS.le))) (inv_nonneg.mpr c.quantum.le)) (norm_nonneg _)
    _ = _ := by ring

end QG.Scalar.Measurements.Laboratory
