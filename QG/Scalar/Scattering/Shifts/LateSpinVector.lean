import QG.Scalar.Scattering.Shifts.LateIncoming
import QG.Scalar.Scattering.Shifts.LateScreenReturn

/-! Lipschitz control of the physical spin vectors in the signed jitter.
The turn and the last two screens are fixed throughout the integral. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private lateReturn late_return_jump from QG.Scalar.Scattering.Shifts.LateScreenReturn
open private late_shifted_energy_lip late_shifted_on_mask from QG.Scalar.Scattering.Shifts.LateIncoming
open private reverseScreenPrice reverseScreenPrice_nonneg reversePrice_le
  from QG.Scalar.Scattering.Shifts.HardShiftReverseSpinBound
open private hardShiftScreenLinear hardShiftScreenLinear_apply hardShiftTurnLinear
  hardShiftTurnLinear_apply from QG.Scalar.Scattering.Shifts.HardShiftSpinMatrix
open private hardShift_cap_not_opposite from QG.Scalar.Scattering.Shifts.HardShiftSpinAction
open private travel_mass_bounds from QG.Scalar.Scattering.Shifts.SoftShiftTravel
open private boostLinear from QG.Scalar.Scattering.PhaseSpace.PairBoostScreen

private theorem late_fixed_screens (P Q : Four) (hP : P ∈ futureCone) (hQ : Q ∈ futureCone)
    (n m : Angle) (j : Fin 2) (hc : 1 + ⟪n.val,m.val⟫_ℝ ≠ 0) :
    ∃ T : Space3 →ₗ[ℝ] Space3, ∀ v,
      T v = screenBoost P (boostTo Q (restLeg Q m.val j))
        (screenBoost Q (restLeg Q m.val j) (turn n.val m.val v)) ∧
      ‖T v‖ ≤ reverseScreenPrice P * reverseScreenPrice Q * ‖v‖ := by
  let q := restLeg Q m.val j
  let T := (hardShiftScreenLinear P hP (boostTo Q q)).comp
    ((hardShiftScreenLinear Q hQ q).comp (hardShiftTurnLinear n.val m.val))
  refine ⟨T,fun v => ?_⟩
  have hq : q = nullVec q.2 := hardShiftRestLeg_eq_nullVec Q hQ m j
  have hp : boostTo Q q = nullVec (boostTo Q q).2 := by
    refine Prod.ext ?_ rfl
    change (boostTo Q q).1 = ‖(boostTo Q q).2‖
    rw [hq]
    exact boostTo_null_energy Q hQ _
  have hT : T v = screenBoost P (boostTo Q q) (screenBoost Q q (turn n.val m.val v)) := by
    simp only [T,LinearMap.comp_apply,hardShiftScreenLinear_apply,hardShiftTurnLinear_apply]
  refine ⟨hT,?_⟩
  rw [hT,hp,mul_assoc]
  refine (hardShift_screenBoost_raw_norm_le P hP _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (reverseScreenPrice_nonneg hP))
  rw [hq]
  refine (hardShift_screenBoost_raw_norm_le Q hQ _ _).trans_eq ?_
  rw [hardShift_turn_norm _ _ _ (mem_sphere_zero_iff_norm.mp n.property)
    (mem_sphere_zero_iff_norm.mp m.property) hc]

private theorem late_recoil_screen {k : Shell 3} (hk : massShell k)
    (hg : 4 * radius k < energy k - ‖(total k).2‖) :
    recoil k ∈ futureCone ∧ radius k ≤ invariantMass (recoil k) ∧
      (recoil k).1 ≤ energy k := by
  let P := total k
  let A := P - nullVec (k 2)
  have hP : P ∈ futureCone := future_total_of_massShell hk
  have hP' : (P.1,-P.2) ∈ futureCone := by
    change ‖-P.2‖ < P.1
    rw [norm_neg]
    exact hP
  have hr : 0 < radius k := norm_pos_iff.mpr (hk.1 2)
  have hgap : radius k < A.1 - ‖A.2‖ := by
    have hl : ‖P.2 - k 2‖ ≤ ‖(total k).2‖ + radius k := norm_sub_le _ _
    change radius k < energy k - radius k - ‖P.2 - k 2‖
    linarith
  have hA : A ∈ futureCone := sub_pos.mp (hr.trans hgap)
  refine ⟨lorentz_mem_futureCone (pairBoost _ hP') hA,?_,?_⟩
  · change radius k ≤ invariantMass ((pairBoost _ hP').L A)
    rw [lorentz_invariantMass]
    exact hgap.le.trans (travel_mass_bounds A hA).1
  · have he : (rest P (nullVec (k 2))).1 = ‖(rest P (nullVec (k 2))).2‖ :=
      boostTo_null_energy _ hP' _
    change (rest P (P - nullVec (k 2))).1 ≤ P.1
    rw [show rest P (P - nullVec (k 2)) = rest P P - rest P (nullVec (k 2)) from
      (boostLinear (P.1,-P.2)).map_sub _ _, rest_totalMomentum P hP, Prod.fst_sub, he]
    exact (sub_le_self _ (norm_nonneg _)).trans (travel_mass_bounds P hP).2

/-- Both size and jitter displacement for every Cartesian spin vector
before contraction. The power depends only on the physical window. -/
theorem late_spin_vector (c : Constants) {B : ℝ} (hB : 0 < B) (hb : B ≤ c.mass/2)
    {k : Shell 3} (hk : massShell k) (hm : hardShiftMask c B (arguments k) ≠ 0)
    (i j : Fin 2) {b b' : ℝ} {n : Angle} (hz : activeSample k (b,n))
    (hz' : activeSample k (b',n)) (v : Axis) :
    let C := 128 * (energy k / radius k)^4
    ‖spinVector c k i j b n v‖ ≤ C ∧
      ‖spinVector c k i j b n v - spinVector c k i j b' n v‖ ≤ C * |b-b'| := by
  let S := shifted c k i b
  let S' := shifted c k i b'
  let Q := recoil k
  let P := total k
  let L := energy k / radius k
  have hr : 0 < radius k := norm_pos_iff.mpr (hk.1 2)
  have hP : P ∈ futureCone := future_total_of_massShell hk
  have he : 0 < energy k := (norm_nonneg _).trans_lt hP
  have hg := hardShiftMask_energyGap c hB hb hk hm
  have hrP : radius k ≤ energy k - ‖P.2‖ := by
    change radius k ≤ energy k - ‖(total k).2‖
    linarith
  have hrE : radius k ≤ energy k := hrP.trans (sub_le_self _ (norm_nonneg _))
  have hL : 1 ≤ L := (one_le_div hr).mpr hrE
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨hQ,hmQ,hQE⟩ := late_recoil_screen hk hg
  obtain ⟨hS,hSm,hSE⟩ := late_shifted_on_mask c hB hb hk hm i hz.1
  obtain ⟨hS',hSm',_⟩ := late_shifted_on_mask c hB hb hk hm i hz'.1
  have hmP := hrP.trans (travel_mass_bounds P hP).1
  have hPT : reverseScreenPrice P ≤ 3*L :=
    (reversePrice_le hr hmP (le_refl (energy k)) he.le).trans (by change 1+2*L ≤ _; linarith)
  have hQT : reverseScreenPrice Q ≤ 3*L :=
    (reversePrice_le hr hmQ hQE he.le).trans (by change 1+2*L ≤ _; linarith)
  have hST : reverseScreenPrice S ≤ 5*L := by
    refine (reversePrice_le hr hSm hSE (by positivity)).trans ?_
    rw [mul_div_assoc]
    change 1 + 2*(2*L) ≤ _
    linarith
  have hprice : reverseScreenPrice P * reverseScreenPrice Q ≤ 9*L^2 :=
    (mul_le_mul hPT hQT (reverseScreenPrice_nonneg hQ) (by positivity)).trans_eq (by ring)
  have hgeom := hardShiftMask_geometry c hB hb k hk hm
  let m : Angle := ⟨direction k,mem_sphere_zero_iff_norm.mpr hgeom.1.2.2.1⟩
  have hc : 1 + ⟪n.val,m.val⟫_ℝ ≠ 0 := hardShift_cap_not_opposite hgeom.2.1 hz.2
  have hv : ‖axis v‖ = 1 := by simp [axis]
  constructor
  · change ‖hardShiftTransport S Q P n m j (axis v)‖ ≤ 128*L^4
    have h := hardShiftTransport_raw_norm_le S Q P hS hQ hP n m j (axis v) hc
    rw [hv,mul_one] at h
    refine h.trans ((mul_le_mul hprice hST (reverseScreenPrice_nonneg hS)
      (by positivity)).trans ?_)
    calc
      _ = 45*L^3 := by ring
      _ ≤ 128*L^4 := by gcongr <;> norm_num
  · obtain ⟨T,hT⟩ := late_fixed_screens P Q hP hQ n m j hc
    have htime := (late_shifted_energy_lip c k i b b').trans
      (mul_le_mul_of_nonneg_right hrE (abs_nonneg _))
    have hraw := late_return_jump hS hS' rfl hr (abs_nonneg (b-b')) hP.le
      hSm hSm' htime (late_shifted_mass_lip c hB hb hk hm i hz.1 hz'.1) n j _ hv
    let a := lateReturn S n j (axis v)
    let a' := lateReturn S' n j (axis v)
    have hleft : spinVector c k i j b n v = T a := (hT a).1.symm
    have hright : spinVector c k i j b' n v = T a' := (hT a').1.symm
    rw [hleft,hright,← map_sub]
    refine (hT _).2.trans ((mul_le_mul hprice hraw (norm_nonneg _) (by positivity)).trans ?_)
    change 9*L^2 * (13*L^2 * |b-b'|) ≤ 128*L^4 * |b-b'|
    rw [show 9*L^2 * (13*L^2 * |b-b'|) = 117*L^4 * |b-b'| by ring]
    gcongr
    norm_num

end QG.Scalar.Scattering
