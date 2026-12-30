import QG.ScalarModel.Realization
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadFarNorm

/-! Transport of far-shell norm errors and recombination of the three parts. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open QG.ScalarModel

set_option autoImplicit false

theorem broad_far_transport {H : Hilbert} :
    ∀ᶠ L : ℝ in atTop, ∀ (S U : Unitary H H) (M T : Op H),
      ‖M‖ ≤ 1 → ‖T‖ ≤ L^100 → ∀ (v u z b : H.E) {D R : ℝ}, 0 ≤ D → 1 ≤ R →
      ‖v-u‖ ≤ L^(-120 : ℝ)*D → ‖z-b‖ ≤ L^8*(L^(-18 : ℝ)*D) →
      ‖(M*T*M) (U u)-(U (S.symm (T (S u)))+U b)‖ ≤ L^(-10 : ℝ)*D →
      ‖(M*T*M) (U v)-(U (S.symm (T (S v)))+U z)‖ ≤ L^(-931/1000 : ℝ)*R^(3/2 : ℝ)*D := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), broad_far_approx (H := H)] with L hL approx
  intro S U M T hM hT v u z b D R hD hR hv hz hNear
  let F := M*T*M*unitaryOp U
  let G := unitaryOp U * pullOp S T
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hBudget : 0 ≤ L^100 := pow_nonneg hL₀.le _
  have hContract (w : H.E) : ‖M w‖ ≤ ‖w‖ := by
    simpa only [one_mul] using M.le_of_opNorm_le hM w
  have hF : ‖F‖ ≤ L^100 := by
    apply ContinuousLinearMap.opNorm_le_bound _ hBudget
    intro w
    change ‖M (T (M (U w)))‖ ≤ L^100*‖w‖
    calc
      _ ≤ ‖T (M (U w))‖ := hContract _
      _ ≤ L^100*‖M (U w)‖ := T.le_of_opNorm_le hT _
      _ ≤ _ := mul_le_mul_of_nonneg_left ((hContract _).trans_eq (U.norm_map w)) hBudget
  have hG : ‖G‖ ≤ L^100 := by
    apply ContinuousLinearMap.opNorm_le_bound _ hBudget
    intro w
    change ‖U (S.symm (T (S w)))‖ ≤ L^100*‖w‖
    rw [U.norm_map, S.symm.norm_map]
    simpa only [S.norm_map] using T.le_of_opNorm_le hT (S w)
  have hZ : ‖U z-U b‖ ≤ L^(-10 : ℝ)*D := by
    rw [← map_sub, U.norm_map]
    calc
      _ ≤ L^8*(L^(-18 : ℝ)*D) := hz
      _ = _ := by rw [← mul_assoc, ← Real.rpow_natCast L 8, ← Real.rpow_add hL₀]; norm_num
  have hFinal := approx F G hF hG v u (U z) (U b) hD hv hZ hNear
  calc
    _ ≤ L^(-931/1000 : ℝ)*D := hFinal
    _ ≤ (L^(-931/1000 : ℝ)*D)*R^(3/2 : ℝ) :=
      le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hR (by norm_num))
    _ = _ := by ring

theorem broad_three_part {H : Hilbert} (S U : Unitary H H) (x y a b c d p q : H.E)
    {ε η : ℝ} (hx : ‖x‖ ≤ ε) (hy : ‖y‖ ≤ ε) (ha : ‖a-U p‖ ≤ η)
    (hb : ‖b-(U (S.symm c)+U q)‖ ≤ η) (hd : d = x+a+b-U (S.symm (y+c))) :
    ‖d-U (p+q)‖ ≤ 2*ε+2*η := by
  have hEq : d-U (p+q) =
      (x-U (S.symm y))+((a-U p)+(b-(U (S.symm c)+U q))) := by
    rw [hd]
    simp only [map_add]
    abel
  have hLeft : ‖x-U (S.symm y)‖ ≤ ε+ε := by
    refine (norm_sub_le _ _).trans (add_le_add hx ?_)
    simpa only [U.norm_map, S.symm.norm_map] using hy
  have hRight : ‖(a-U p)+(b-(U (S.symm c)+U q))‖ ≤ η+η :=
    (norm_add_le _ _).trans (add_le_add ha hb)
  rw [hEq]
  calc
    _ ≤ ‖x-U (S.symm y)‖ + ‖(a-U p)+(b-(U (S.symm c)+U q))‖ := norm_add_le _ _
    _ ≤ (ε+ε)+(η+η) := add_le_add hLeft hRight
    _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
