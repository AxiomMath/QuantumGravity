import QG.Scalar.Scattering.Shifts.HardShiftReverseSlab
import QG.Scalar.Scattering.Shifts.HardShiftTransport

/-! A null screen bound valid for arbitrary Cartesian columns. -/

noncomputable section
open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private hardShift_nullBoostEnergy_pos from QG.Scalar.Scattering.Shifts.HardShiftScreen
open private hardShiftRestLeg_spatial_ne_zero from QG.Scalar.Scattering.Shifts.HardShiftTransport

private def reverseScreenPrice (P : Four) : ℝ := 1 + 2 * (P.1 / invariantMass P)

private theorem reverseScreenPrice_nonneg {P : Four} (hP : P ∈ futureCone) :
    0 ≤ reverseScreenPrice P := by
  have hP' : ‖P.2‖ < P.1 := hP
  have he := (norm_nonneg _).trans_lt hP'
  have hm := invariantMass_pos_of_future _ hP
  unfold reverseScreenPrice
  positivity

theorem hardShift_screenBoost_raw_norm_le (P : Four) (hP : P ∈ futureCone)
    (q w : Space3) :
    ‖screenBoost P (nullVec q) w‖ ≤ reverseScreenPrice P * ‖w‖ := by
  let m := invariantMass P
  let p := boostTo P (nullVec q)
  let a := boostTo P (0,w)
  have hm : 0 < m := invariantMass_pos_of_future P hP
  have hP' : ‖P.2‖ < P.1 := hP
  have he := (norm_nonneg _).trans_lt hP'
  have ha : |⟪P.2,w⟫_ℝ| ≤ P.1 * ‖w‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hP'.le (norm_nonneg _))
  have ht : |a.1| ≤ (P.1/m) * ‖w‖ := by
    change |(P.1 * 0 + ⟪P.2,w⟫_ℝ) / m| ≤ _
    rw [mul_zero, zero_add, abs_div, abs_of_pos hm, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ha hm.le
  have hs : ‖((⟪P.2,w⟫_ℝ / (P.1 + m)) / m) • P.2‖ ≤ (P.1/m) * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_div, abs_of_pos hm, abs_of_pos (add_pos he hm)]
    calc
      _ = (|⟪P.2,w⟫_ℝ| / m) * (‖P.2‖ / (P.1+m)) := by ring
      _ ≤ |⟪P.2,w⟫_ℝ| / m := by
        apply mul_le_of_le_one_right (div_nonneg (abs_nonneg _) hm.le)
        exact (div_le_one (add_pos he hm)).mpr (by linarith)
      _ ≤ _ := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right ha hm.le
  have hsp : ‖a.2‖ ≤ ‖w‖ + (P.1/m) * ‖w‖ := by
    change ‖w + ((0 + ⟪P.2,w⟫_ℝ / (P.1 + m)) / m) • P.2‖ ≤ _
    rw [zero_add]
    exact (norm_add_le _ _).trans (add_le_add_right hs _)
  have hp : ‖(a.1/p.1) • p.2‖ ≤ |a.1| := by
    by_cases hq : q = 0
    · subst q
      have hp0 : p = 0 := by simp [p, nullVec, boostTo]
      simp [hp0]
    · have hp₀ : 0 < p.1 := hardShift_nullBoostEnergy_pos P hP hq
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hp₀,
        ← show p.1 = ‖p.2‖ from boostTo_null_energy P hP q,
        div_mul_cancel₀ _ hp₀.ne']
  change ‖a.2 - (a.1/p.1) • p.2‖ ≤ _
  refine (norm_sub_le _ _).trans ((add_le_add hsp (hp.trans ht)).trans_eq ?_)
  unfold reverseScreenPrice
  change _ = (1 + 2 * (P.1/m)) * ‖w‖
  ring

theorem hardShiftTransport_raw_norm_le (S Q P : Four)
    (hS : S ∈ futureCone) (hQ : Q ∈ futureCone) (hP : P ∈ futureCone)
    (n₀ n : Angle) (j : Fin 2) (v : Space3)
    (hc : 1 + ⟪n₀.val,n.val⟫_ℝ ≠ 0) :
    ‖hardShiftTransport S Q P n₀ n j v‖ ≤
      reverseScreenPrice P * reverseScreenPrice Q * reverseScreenPrice S * ‖v‖ := by
  let a := restLeg S n₀.val j
  let b := restLeg Q n.val j
  let S' : Four := (S.1,-S.2)
  let w := screenBoost S' (boostTo S a) v
  let x := turn n₀.val n.val w
  let y := screenBoost Q b x
  have hS' : S' ∈ futureCone := by
    change ‖-S.2‖ < S.1
    rw [norm_neg]
    exact hS
  have hb : b = nullVec b.2 := hardShiftRestLeg_eq_nullVec Q hQ n j
  have ha : a = nullVec a.2 := hardShiftRestLeg_eq_nullVec S hS n₀ j
  have has : boostTo S a = nullVec (boostTo S a).2 := by
    refine Prod.ext ?_ rfl
    conv_lhs => rw [ha]
    conv_rhs => rw [ha]
    exact boostTo_null_energy S hS _
  have hbq : boostTo Q b = nullVec (boostTo Q b).2 := by
    refine Prod.ext ?_ rfl
    conv_lhs => rw [hb]
    conv_rhs => rw [hb]
    exact boostTo_null_energy Q hQ _
  have hSprice : reverseScreenPrice S' = reverseScreenPrice S := by
    simp [reverseScreenPrice, S', invariantMass, minkowski]
  have hw : ‖w‖ ≤ reverseScreenPrice S * ‖v‖ := by
    change ‖screenBoost S' (boostTo S a) v‖ ≤ _
    rw [has, ← hSprice]
    exact hardShift_screenBoost_raw_norm_le S' hS' _ _
  have hx : ‖x‖ = ‖w‖ := hardShift_turn_norm _ _ _
    (mem_sphere_zero_iff_norm.mp n₀.property) (mem_sphere_zero_iff_norm.mp n.property) hc
  have hy : ‖y‖ ≤ reverseScreenPrice Q * ‖x‖ := by
    change ‖screenBoost Q b x‖ ≤ _
    rw [hb]
    exact hardShift_screenBoost_raw_norm_le Q hQ _ _
  change ‖screenBoost P (boostTo Q b) y‖ ≤ _
  rw [hbq]
  calc
    _ ≤ reverseScreenPrice P * ‖y‖ := hardShift_screenBoost_raw_norm_le P hP _ _
    _ ≤ reverseScreenPrice P * (reverseScreenPrice Q * ‖x‖) :=
      mul_le_mul_of_nonneg_left hy (reverseScreenPrice_nonneg hP)
    _ ≤ reverseScreenPrice P * (reverseScreenPrice Q * (reverseScreenPrice S * ‖v‖)) := by
      rw [hx]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hw (reverseScreenPrice_nonneg hQ)) (reverseScreenPrice_nonneg hP)
    _ = _ := by ring

open private hardShift_mass_pos from QG.Scalar.Scattering.Shifts.HardShiftWindow

private theorem reverseMass_ge_gap {P : Four} (hP : P ∈ futureCone) :
    P.1 - ‖P.2‖ ≤ invariantMass P := by
  have hP' : ‖P.2‖ < P.1 := hP
  apply (sq_le_sq₀ (sub_nonneg.mpr hP'.le) (invariantMass_pos_of_future P hP).le).mp
  rw [invariantMass_sq_of_future P hP]
  nlinarith only [mul_nonneg (norm_nonneg P.2) (sub_nonneg.mpr hP'.le)]

private theorem reversePrice_le {P : Four} {ρ M : ℝ} (hρ : 0 < ρ)
    (hm : ρ ≤ invariantMass P) (he : P.1 ≤ M) (hM : 0 ≤ M) :
    reverseScreenPrice P ≤ 1 + 2 * (M / ρ) := by
  unfold reverseScreenPrice
  have hd := (div_le_div_of_nonneg_right he (hρ.trans_le hm).le).trans
    (div_le_div_of_nonneg_left hM hρ hm)
  linarith

theorem hardShiftReverseSlab_spinEntry_bound (c : Constants) {B ε D : ℝ}
    (hB : 0 < B) (hsmall : B ≤ c.mass / 2) (hε : 0 < ε)
    {k : Shell 3} (hk : massShell k) (hm : hardShiftMask c B (arguments k) ≠ 0)
    (he : ε ≤ energy k) (hD : energy k ≤ D)
    (i : Fin 2) (z : Sample) (hz : activeSample k z) (j : Fin 2) (a d : Component) :
    let ρ := ε * (ε/c.mass)^6
    let M := 4*D + 2*D^2/ρ
    |spinEntry c k i j z.1 z.2 a d| ≤ (1 + 2*(M/ρ))^6 := by
  let ρ := ε * (ε/c.mass)^6
  let M := 4*D + 2*D^2/ρ
  let T := 1 + 2*(M/ρ)
  let P := total k
  let Q₀ : Four := P - nullVec (k 2)
  let Q := recoil k
  let S := shifted c k i z.1
  have hρ : 0 < ρ := mul_pos hε (pow_pos (div_pos hε (hardShift_mass_pos c)) _)
  have hD₀ := (hε.trans_le (he.trans hD)).le
  have hM : 0 ≤ M := by unfold M; positivity
  have hT : 1 ≤ T := by unfold T; linarith [div_nonneg hM hρ.le]
  have hg := hardShiftReverseSlab_timelike_margins c hB hsmall hε hk hm he i hz.1.le
  change 4*ρ ≤ P.1-‖P.2‖ ∧ 2*ρ ≤ Q₀.1-‖Q₀.2‖ ∧ (3/2)*ρ ≤ S.1-‖S.2‖ at hg
  have hP : P ∈ futureCone := by change ‖P.2‖ < P.1; linarith [hg.1]
  have hQ₀ : Q₀ ∈ futureCone := by change ‖Q₀.2‖ < Q₀.1; linarith [hg.2.1]
  have hS : S ∈ futureCone := by change ‖S.2‖ < S.1; linarith [hg.2.2]
  let P' : Four := (P.1,-P.2)
  have hP' : P' ∈ futureCone := by change ‖-P.2‖ < P.1; rw [norm_neg]; exact hP
  have hQ : Q ∈ futureCone := lorentz_mem_futureCone (pairBoost P' hP') hQ₀
  have hmP : ρ ≤ invariantMass P := (by linarith [hg.1] : ρ ≤ P.1 - ‖P.2‖).trans
    (reverseMass_ge_gap hP)
  have hmS : ρ ≤ invariantMass S := (by linarith [hg.2.2] : ρ ≤ S.1 - ‖S.2‖).trans
    (reverseMass_ge_gap hS)
  have hmQ : ρ ≤ invariantMass Q := by
    change ρ ≤ invariantMass ((pairBoost P' hP').L Q₀)
    rw [lorentz_invariantMass]
    exact (by linarith [hg.2.1] : ρ ≤ Q₀.1 - ‖Q₀.2‖).trans (reverseMass_ge_gap hQ₀)
  have hED : P.1 ≤ D := hD
  have hr : radius k ≤ D := by
    have hd := hardShiftMask_energyGap c hB hsmall hk hm
    have hr₀ : 0 ≤ radius k := norm_nonneg _
    linarith [norm_nonneg (total k).2]
  have hP₀ : 0 ≤ P.1 := (norm_nonneg _).trans (show ‖P.2‖ < P.1 from hP).le
  have hQ₀E : Q₀.1 ≤ D := by
    change energy k - radius k ≤ D
    exact (sub_le_self _ (show 0 ≤ radius k from norm_nonneg _)).trans hD
  have hQ₀₀ : 0 ≤ Q₀.1 := (norm_nonneg _).trans (show ‖Q₀.2‖ < Q₀.1 from hQ₀).le
  have hQE : Q.1 ≤ 2*D^2/ρ := by
    change (P.1*Q₀.1 + ⟪-P.2,Q₀.2⟫_ℝ) / invariantMass P' ≤ _
    have hpm : invariantMass P' = invariantMass P := by
      simp [P', invariantMass, minkowski]
    rw [hpm]
    have hleft : P.1 * Q₀.1 ≤ D^2 := by
      simpa only [pow_two] using mul_le_mul hED hQ₀E hQ₀₀ hD₀
    have hp : ‖-P.2‖ ≤ D := by
      rw [norm_neg]
      exact (show ‖P.2‖ < P.1 from hP).le.trans hD
    have hinner := (real_inner_le_norm (-P.2) Q₀.2).trans
      (mul_le_mul hp ((show ‖Q₀.2‖ < Q₀.1 from hQ₀).le.trans hQ₀E) (norm_nonneg _) hD₀)
    refine (div_le_div_of_nonneg_right (show P.1*Q₀.1 + ⟪-P.2,Q₀.2⟫_ℝ ≤ 2*D^2 by
      linarith [hinner]) (hρ.trans_le hmP).le).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) hρ hmP
  have hSE : S.1 ≤ M := by
    have hs := (abs_le.mp (hardShift_energy_displacement c k i hz.1.le)).2
    change S.1 - energy k ≤ _ at hs
    unfold M
    linarith [div_nonneg (by positivity : 0 ≤ 2*D^2) hρ.le]
  have hPT := reversePrice_le hρ hmP (show P.1 ≤ M by
    unfold M; linarith [div_nonneg (by positivity : 0 ≤ 2*D^2) hρ.le,
      show P.1 ≤ D from hD]) hM
  have hQT := reversePrice_le hρ hmQ (hQE.trans (by unfold M; linarith)) hM
  have hST := reversePrice_le hρ hmS hSE hM
  have hG := hardShiftMask_geometry c hB hsmall k hk hm
  let n : Angle := ⟨direction k,mem_sphere_zero_iff_norm.mpr hG.1.2.2.1⟩
  have hcap : 1 + ⟪z.2.val,n.val⟫_ℝ ≠ 0 := by
    have hh : 1 - ⟪n.val,z.2.val⟫_ℝ < Canonical.HardShift.ratio k ^ 2 := hz.2
    rw [real_inner_comm] at hh
    have hτ : Canonical.HardShift.ratio k ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ hG.2.1.1.le hG.2.1.2.le 2
    exact ne_of_gt (by linarith)
  have hv (a b : Axis) : |spinVector c k i j z.1 z.2 a b| ≤ T^3 := by
    refine (show |spinVector c k i j z.1 z.2 a b| ≤ ‖spinVector c k i j z.1 z.2 a‖ from
      by simpa only [Real.norm_eq_abs] using
        PiLp.norm_apply_le (spinVector c k i j z.1 z.2 a) b).trans ?_
    change ‖hardShiftTransport S Q P z.2 n j (axis a)‖ ≤ _
    refine (hardShiftTransport_raw_norm_le S Q P hS hQ hP z.2 n j _ hcap).trans ?_
    have ha : ‖axis a‖ = 1 := by simp [axis]
    rw [ha,mul_one,pow_succ,pow_two]
    have hPT' : reverseScreenPrice P ≤ T := hPT
    have hQT' : reverseScreenPrice Q ≤ T := hQT
    have hST' : reverseScreenPrice S ≤ T := hST
    gcongr
    all_goals first | exact reverseScreenPrice_nonneg hP | exact reverseScreenPrice_nonneg hQ |
      exact reverseScreenPrice_nonneg hS
  change |spinEntry c k i j z.1 z.2 a d| ≤ T^6
  rcases a with ⟨a,b⟩ | ⟨⟩ <;> rcases d with ⟨u,v⟩ | ⟨⟩
  · rw [spinEntry, abs_mul, show T^6 = T^3*T^3 by ring]
    exact mul_le_mul (hv _ _) (hv _ _) (abs_nonneg _) (by positivity)
  · simp [spinEntry, show 0 ≤ T by linarith]
  · simp [spinEntry, show 0 ≤ T by linarith]
  · rw [spinEntry, abs_one]
    simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hT 6

end QG.Scalar.Scattering
