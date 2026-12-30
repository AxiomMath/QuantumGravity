import QG.Scalar.Fields.Newton.Evolution.HighTimePower

/-! Difference between the pulled time action and the two retained variations. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


/-- The temporal, Taylor and joint-core errors have the same norm
after removing both laboratory unitaries. -/
theorem high_time_difference {H : Hilbert} {E : Spectrum H} (U V : Unitary H H)
    {v a err w z rows p p₀ q : H.E} {b δ : ℝ}
    (ha : Graph E.operator (V v) (V a))
    (he : Graph E.operator (U (V v)) (U (V (a+err))))
    (hw : Graph E.operator (V v) w)
    (hz : Graph E.operator (U (V v)) z)
    (hr : ‖z - U (w+rows)‖ ≤ δ)
    (hT : ‖rows - (b • V v + V (p₀+q))‖ ≤ δ)
    (hp : ‖p-p₀‖ ≤ δ) :
    ‖err - (b • v + (p+q))‖ ≤ 3*δ := by
  have h₁ : ‖V err - rows‖ ≤ δ := by
    rw [graphUnique hz he,graphUnique hw ha,← map_sub,U.norm_map,map_add,add_sub_add_left_eq_sub] at hr
    exact hr
  have h₂ : ‖(b • V v + V (p₀+q)) - (b • V v + V (p+q))‖ ≤ δ := by
    rw [add_sub_add_left_eq_sub,← map_sub,V.norm_map,add_sub_add_right_eq_sub,norm_sub_rev]
    exact hp
  rw [← V.norm_map (_ - _),map_sub,map_add,map_real_smul V V.continuous]
  calc
    _ ≤ ‖V err - rows‖ +
        (‖rows - (b • V v + V (p₀+q))‖ + ‖(b • V v + V (p₀+q)) - (b • V v + V (p+q))‖) :=
      (norm_sub_le_norm_sub_add_norm_sub _ rows _).trans
        (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _))
    _ ≤ δ + (δ+δ) := add_le_add h₁ (add_le_add hT h₂)
    _ = _ := by ring

end QG.Scalar.Fields
