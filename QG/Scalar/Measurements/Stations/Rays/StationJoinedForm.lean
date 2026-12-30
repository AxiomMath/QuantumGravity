import QG.Scalar.Measurements.Stations.Rays.StationJoinedWeak

/-! The joined cut form is skew, bilinear and determined by the compact tests. -/

noncomputable section

open QG.ScalarModel.Null
open scoped BigOperators InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open private cutList_form_zero_right from QG.Scalar.Measurements.Stations.Rays.StationJoinedWeak

set_option autoImplicit false

variable {b : ℝ} {hb : 0 < b} {a : Bool} {S : Finset ModeIndex} {P : Finset StationPolarIndex}

private theorem stationCutList_skew (x y : StationCutList b S P) : x.form y = -y.form x := by
  unfold StationCutList.form
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [StationCutMode.form, StationCutMode.form,
    real_inner_comm (x i 1) (y i 0), real_inner_comm (x i 0) (y i 1)]
  ring

theorem stationJoinedSkew (z w : StationCutJoined hb a S P) :
    stationJoinedForm z w = -stationJoinedForm w z := by
  unfold stationJoinedForm
  rw [neg_add]
  exact congrArg₂ (· + ·) (stationCutList_skew _ _) (stationCutList_skew _ _)

private def stationCutListLinear : StationCutList b S P →ₗ[ℝ] StationCutList b S P →ₗ[ℝ] ℝ := by
  refine LinearMap.mk₂ ℝ StationCutList.form ?_ ?_ ?_ ?_
  · intro x y z
    unfold StationCutList.form
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [PiLp.add_apply, StationCutMode.form, inner_add_right]
    ring
  · intro r x y
    unfold StationCutList.form
    rw [smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [PiLp.smul_apply, StationCutMode.form, real_inner_smul_right]
    ring
  · intro z x y
    unfold StationCutList.form
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [PiLp.add_apply, StationCutMode.form, inner_add_left]
    ring
  · intro r x y
    unfold StationCutList.form
    rw [smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [PiLp.smul_apply, StationCutMode.form, real_inner_smul_left]
    ring

def stationJoinedLinear (hb : 0 < b) (a : Bool) (S : Finset ModeIndex) (P : Finset StationPolarIndex) :
    StationCutJoined hb a S P →ₗ[ℝ] StationCutJoined hb a S P →ₗ[ℝ] ℝ :=
  let inside := stationCutProduct hb a S P
  let collar := stationCutProduct (b := 1) zero_lt_one false S P
  let joined := stationCutCollar hb a S P
  let p := inside.subtype.comp ((LinearMap.fst ℝ inside collar).comp joined.subtype)
  let q := collar.subtype.comp ((LinearMap.snd ℝ inside collar).comp joined.subtype)
  stationCutListLinear.compl₁₂ p p + stationCutListLinear.compl₁₂ q q

theorem stationJoinedLinear_apply (z w : StationCutJoined hb a S P) :
    stationJoinedLinear hb a S P z w = stationJoinedForm z w :=
  rfl

theorem stationJoinedRecover {z y : StationCutJoined hb a S P}
    (h : ∀ w, StationJoinedTest w → stationJoinedForm z w = stationJoinedForm y w) : z = y := by
  apply sub_eq_zero.mp
  apply stationJoinedWeak
  intro w hw
  rw [← stationJoinedLinear_apply, map_sub, LinearMap.sub_apply,
    stationJoinedLinear_apply, stationJoinedLinear_apply, h w hw, sub_self]

theorem stationJoinedInside (z w : StationCutJoined hb a S P) (hw : w.val.2 = 0) :
    stationJoinedForm z w = z.val.1.val.form w.val.1.val := by
  rw [stationJoinedForm, hw]
  change z.val.1.val.form w.val.1.val + z.val.2.val.form 0 = _
  rw [cutList_form_zero_right, add_zero]

end QG.Scalar.Measurements.Stations
