import QG.Scalar.Scattering.Shifts.HardShiftChart
import QG.Scalar.Scattering.Shifts.HardShiftScreen
import QG.Scalar.Scattering.Shifts.HardShiftTurn
import QG.Scalar.Scattering.Shifts.HardShiftGeometry
import QG.Scalar.Scattering.SoftLimits.Packets.SoftTensor

/-! Null-screen transport in the exact hard-shift chart. Each boost
preserves the transverse norm, and the central turn takes the two
opposite incoming axes to the two opposite recoiling axes. -/

noncomputable section

open Set
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

private theorem norm_hardShiftDirection (n : Angle) : ‖n.val‖ = 1 :=
  mem_sphere_zero_iff_norm.mp n.property

theorem hardShiftRestLeg_eq_nullVec (P : Four) (hP : P ∈ futureCone)
    (n : Angle) (j : Fin 2) :
    restLeg P n.val j = nullVec (opposite (invariantMass P) n.val j) := by
  have hm := invariantMass_pos_of_future P hP
  refine Prod.ext ?_ rfl
  fin_cases j
  · change invariantMass P / 2 = ‖(invariantMass P / 2) • n.val‖
    rw [norm_smul, Real.norm_of_nonneg (half_pos hm).le, norm_hardShiftDirection, mul_one]
  · change invariantMass P / 2 = ‖(-invariantMass P / 2) • n.val‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith), norm_hardShiftDirection, mul_one]
    ring

private theorem hardShiftRestLeg_spatial_ne_zero (P : Four) (hP : P ∈ futureCone)
    (n : Angle) (j : Fin 2) : (restLeg P n.val j).2 ≠ 0 := by
  have hm := invariantMass_pos_of_future P hP
  have hn : n.val ≠ 0 := by intro h; simpa [h] using norm_hardShiftDirection n
  fin_cases j
  · exact smul_ne_zero (half_pos hm).ne' hn
  · exact smul_ne_zero (by linarith : -invariantMass P / 2 ≠ 0) hn

private theorem hardShiftRestLeg_orthogonal (P : Four) (n : Angle) (j : Fin 2)
    (w : Space3) (h : ⟪n.val,w⟫_ℝ = 0) : ⟪(restLeg P n.val j).2,w⟫_ℝ = 0 := by
  fin_cases j
  · change ⟪(invariantMass P / 2) • n.val,w⟫_ℝ = 0
    simp [real_inner_smul_left, h]
  · change ⟪(-invariantMass P / 2) • n.val,w⟫_ℝ = 0
    simp [real_inner_smul_left, h]

private theorem hardShiftRestLeg_axis_orthogonal (P : Four) (hP : P ∈ futureCone)
    (n : Angle) (j : Fin 2) (w : Space3)
    (h : ⟪(restLeg P n.val j).2,w⟫_ℝ = 0) : ⟪n.val,w⟫_ℝ = 0 := by
  have hm := invariantMass_pos_of_future P hP
  fin_cases j
  · change ⟪(invariantMass P / 2) • n.val,w⟫_ℝ = 0 at h
    exact (mul_eq_zero.mp (by simpa only [real_inner_smul_left] using h)).resolve_left (half_pos hm).ne'
  · change ⟪(-invariantMass P / 2) • n.val,w⟫_ℝ = 0 at h
    exact (mul_eq_zero.mp (by simpa only [real_inner_smul_left] using h)).resolve_left (by linarith)

private theorem hardShift_turn_transverse (n₀ n : Angle) (v : Space3)
    (hc : 1 + ⟪n₀.val,n.val⟫_ℝ ≠ 0) (hv : ⟪n₀.val,v⟫_ℝ = 0) :
    ⟪n.val,turn n₀.val n.val v⟫_ℝ = 0 := by
  have he (x : Space3) : ‖turn n₀.val n.val x‖ = ‖x‖ :=
    hardShift_turn_norm _ _ x (norm_hardShiftDirection n₀) (norm_hardShiftDirection n) hc
  have ha := hardShift_turn_axis n₀.val n.val (norm_hardShiftDirection n₀)
    (norm_hardShiftDirection n) hc
  have hadd : turn n₀.val n.val (n₀.val + v) = turn n₀.val n.val n₀.val + turn n₀.val n.val v := by
    unfold turn
    simp only [inner_add_right, add_smul, add_sub_add_comm, smul_add]
    abel
  have h := he (n₀.val + v)
  rw [hadd, ha] at h
  have hsq := congrArg (fun x : ℝ => x^2) h
  rw [norm_add_sq_real, norm_add_sq_real, hv, he, norm_hardShiftDirection, norm_hardShiftDirection] at hsq
  linarith only [hsq]

def hardShiftTransport (S Q P : Four) (n₀ n : Angle) (j : Fin 2) (v : Space3) : Space3 :=
  let a := restLeg S n₀.val j
  let b := restLeg Q n.val j
  let w := screenBoost (S.1, -S.2) (boostTo S a) v
  screenBoost P (boostTo Q b) (screenBoost Q b (turn n₀.val n.val w))

set_option maxHeartbeats 1000000 in
theorem hardShift_transport_screen (S Q P : Four) (hS : S ∈ futureCone)
    (hQ : Q ∈ futureCone) (hP : P ∈ futureCone) (n₀ n : Angle) (j : Fin 2) (v : Space3)
    (hc : 1 + ⟪n₀.val,n.val⟫_ℝ ≠ 0)
    (hv : ⟪(boostTo S (restLeg S n₀.val j)).2,v⟫_ℝ = 0) :
    ‖hardShiftTransport S Q P n₀ n j v‖ = ‖v‖ ∧
      ⟪(boostTo P (boostTo Q (restLeg Q n.val j))).2,hardShiftTransport S Q P n₀ n j v⟫_ℝ = 0 := by
  let a := restLeg S n₀.val j
  let b := restLeg Q n.val j
  let Sa := boostTo S a
  let Qb := boostTo Q b
  let w := screenBoost (S.1, -S.2) Sa v
  let z := turn n₀.val n.val w
  let t := screenBoost Q b z
  have hSc : ‖S.2‖ < S.1 := hS
  have hS' : ‖-S.2‖ < S.1 := by simpa only [norm_neg] using hSc
  have haNull : a = nullVec a.2 := hardShiftRestLeg_eq_nullVec S hS n₀ j
  have hSaNull : Sa = boostTo S (nullVec a.2) := congrArg (boostTo S) haNull
  have hpSa : Sa = nullVec Sa.2 := by
    refine Prod.ext ?_ rfl
    change Sa.1 = ‖Sa.2‖
    rw [hSaNull]
    exact boostTo_null_energy S hS a.2
  have hSa : Sa.2 ≠ 0 := by
    intro hz
    have hh : Sa = 0 := by rw [hpSa, hz]; simp [nullVec]
    exact hardShiftRestLeg_spatial_ne_zero S hS n₀ j (by
      have h := congrArg (fun p => (rest S p).2) hh
      change (rest S (boostTo S a)).2 = _ at h
      rw [rest_boostTo S hS] at h
      simpa [rest, boostTo] using h)
  have hw : ⟪a.2,w⟫_ℝ = 0 := by
    have h := hardShift_screenBoost_transverse (S.1,-S.2) hS' (k := Sa.2) (v := v) hv
    change ⟪(rest S (nullVec Sa.2)).2,screenBoost _ (nullVec Sa.2) v⟫_ℝ = 0 at h
    rw [← hpSa, show rest S Sa = a from rest_boostTo S hS a] at h
    exact h
  have hwNorm : ‖w‖ = ‖v‖ := by
    rw [show w = screenBoost (S.1,-S.2) (nullVec Sa.2) v by rw [← hpSa]]
    exact hardShift_screenBoost_norm (S.1,-S.2) hS' (k := Sa.2) (v := v) hSa hv
  have hz : ⟪n.val,z⟫_ℝ = 0 :=
    hardShift_turn_transverse n₀ n w hc (hardShiftRestLeg_axis_orthogonal S hS n₀ j w hw)
  have hzn : ‖z‖ = ‖w‖ :=
    hardShift_turn_norm _ _ _ (norm_hardShiftDirection n₀) (norm_hardShiftDirection n) hc
  have hb : b = nullVec b.2 := hardShiftRestLeg_eq_nullVec Q hQ n j
  have hbt : ⟪b.2,z⟫_ℝ = 0 := hardShiftRestLeg_orthogonal Q n j z hz
  have ht : ⟪Qb.2,t⟫_ℝ = 0 := by
    have h := hardShift_screenBoost_transverse Q hQ (k := b.2) (v := z) hbt
    rw [← hb] at h
    exact h
  have htn : ‖t‖ = ‖z‖ := by
    have h := hardShift_screenBoost_norm Q hQ (k := b.2) (v := z) (hardShiftRestLeg_spatial_ne_zero Q hQ n j) hbt
    rw [← hb] at h
    exact h
  have hQbNull : Qb = boostTo Q (nullVec b.2) := congrArg (boostTo Q) hb
  have hQb : Qb = nullVec Qb.2 := by
    refine Prod.ext ?_ rfl
    change Qb.1 = ‖Qb.2‖
    rw [hQbNull]
    exact boostTo_null_energy Q hQ b.2
  have hQbn : Qb.2 ≠ 0 := by
    intro h
    have hh : Qb = 0 := by rw [hQb, h]; simp [nullVec]
    exact hardShiftRestLeg_spatial_ne_zero Q hQ n j (by
      have h' := congrArg (fun p => (rest Q p).2) hh
      change (rest Q (boostTo Q b)).2 = _ at h'
      rw [rest_boostTo Q hQ] at h'
      simpa [rest, boostTo] using h')
  change ‖screenBoost P Qb t‖ = ‖v‖ ∧
    ⟪(boostTo P Qb).2,screenBoost P Qb t⟫_ℝ = 0
  rw [hQb]
  exact ⟨(hardShift_screenBoost_norm P hP (k := Qb.2) (v := t) hQbn ht).trans (htn.trans (hzn.trans hwNorm)),
    hardShift_screenBoost_transverse P hP (k := Qb.2) (v := t) ht⟩

theorem hardShift_chart_spinVector (S P : Four) (hP : P ∈ futureCone)
    (q : Space3) (hq : P - nullVec q ∈ futureCone) (n₀ n : Angle)
    (i j : Fin 2) (c : Constants) (b : ℝ) (a : Axis)
    (hS : S = shifted c (hardShiftTriple P q n) i b) :
    spinVector c (hardShiftTriple P q n) i j b n₀ a =
      hardShiftTransport S (hardShiftComplement P q) P n₀ n j (axis a) := by
  have hp := hardShiftTriple_total hP hq n
  have hq' : hardShiftTriple P q n 2 = q := Fin.snoc_last _ _
  have hn := hardShiftTriple_direction hP hq n
  have hr : recoil (hardShiftTriple P q n) = hardShiftComplement P q := by
    unfold recoil hardShiftComplement
    rw [hp,hq']
  unfold spinVector hardShiftTransport
  rw [hS, hp, hn, hr]

end QG.Scalar.Scattering
