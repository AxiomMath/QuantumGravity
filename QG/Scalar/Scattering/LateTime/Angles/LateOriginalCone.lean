import QG.Scalar.Scattering.Collision.Occupation.LateOriginalConeGeometry
import QG.Scalar.Scattering.Collision.Occupation.LateBlockLegs
import QG.Scalar.Scattering.LowerClock.LowerClockAngularSupport

/-! The original Cartesian mark with its two nominal soft cones removed. -/

noncomputable section
open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.ActiveBands

open private OriginalBound original_comp_norm original_bound_restrict original_bound_comp
  original_bound_prod original_bound_smul original_bound_compact
  RecoilData recoilCompact recoilRaw recoilUnit recoil_raw_ne_zero recoil_unit_bound recoil_unit_eq
  from QG.Scalar.Scattering.Collision.Occupation.LateOriginalConeGeometry
open private TreePoint lateTreeLeg lateTree_leg_smooth lateTree_leg_lipschitz lateTree_enlarge
  from QG.Scalar.Scattering.LateTime.Waves.LateTreeJet
open private LateAddedRegular lateAddedMass lateAddedEnergy lateAdded_mass_bound lateAdded_energy_bound
  lateAdded_inverse_mass_bound lateAdded_inverse_energy_bound lateAdded_sum_bound from QG.Scalar.Scattering.LateTime.Groups.LateAddedJet
open private LateOrdinaryRealBound lateOrdinary_real_const lateOrdinary_real_add lateOrdinary_real_mul
  lateOrdinary_inv lateOrdinary_log lateOrdinary_chi from QG.Scalar.Scattering.LateTime.Groups.LateOrdinaryJet
open private lateSoftRegular lateSoft_regular_bound lateSoftGap LateSoftDomain lateSoft_sum_rest
  lateSoft_step_fderiv_bound from QG.Scalar.Scattering.LateTime.Groups.LateSoftCone
open private shell_leg_norm_le_total from QG.Scalar.Scattering.Collision.Occupation.MarkedPointwise
open private norm_unitDirection_eq_one from QG.Scalar.Scattering.SoftLimits.Packets.SoftBoostUniform
open private late_block_original_rho from QG.Scalar.Scattering.Collision.Occupation.LateBlockLegs
open private originalMark_angular_cut from QG.Scalar.Scattering.LowerClock.LowerClockAngularSupport

private abbrev Point := TreePoint 2 3
private abbrev DataPoint := ℝ × Point
private abbrev IndexSlot := PairIndex 2 3

/-- The two angular exclusions of the original mark in common rest coordinates. -/
def lateOriginalCone (η : ℝ) (p : Shell 2) (q : Shell 3) (a : Fin 3) : ℝ :=
  let m := (total p).1
  let k := q a
  let l := unitDirection k
  let n := unitDirection (p 0)
  let v := unitDirection (rest ((m,0)-nullVec k) (nullVec (q (a+1)))).2
  step ((1-⟪n,l⟫_ℝ^2)/η)*step ((1-⟪v,l⟫_ℝ^2)/η)

private def originalMass (x : DataPoint) : ℝ := lateAddedMass x.2
private def originalEnergy (j : IndexSlot) (x : DataPoint) : ℝ := lateAddedEnergy j x.2
private def originalTime (c : Constants) (x : DataPoint) : ℝ := originalMass x / c.mass
private def originalFraction (a : Fin 3) (x : DataPoint) : ℝ :=
  originalEnergy (.inr a) x / originalMass x
private def originalAxis (j : IndexSlot) (x : DataPoint) : Space3 :=
  unitDirection (lateTreeLeg j x.2)
private def originalRecoil (a : Fin 3) (x : DataPoint) : RecoilData :=
  (originalFraction a x, (originalMass x)⁻¹ • lateTreeLeg (.inr a) x.2, originalAxis (.inr (a+1)) x)
private def originalTurn (a : Fin 3) (x : DataPoint) : Space3 := recoilUnit (originalRecoil a x)
private def originalGap (n v : Space3) : ℝ := 1-⟪n,v⟫_ℝ^2
private def originalHard (a : Fin 3) (x : DataPoint) : ℝ :=
  originalGap (originalAxis (.inl 0) x) (originalTurn a x)
private def originalSoft (incoming : Bool) (a : Fin 3) (x : DataPoint) : ℝ :=
  originalGap (if incoming then originalAxis (.inl 0) x else originalTurn a x) (originalAxis (.inr a) x)
private def originalSoftPoint (incoming : Bool) (a : Fin 3) (x : DataPoint) :
    ℝ × (ℝ × Space3 × Space3) :=
  (x.1, originalMass x, if incoming then originalAxis (.inl 0) x else originalTurn a x,
    originalAxis (.inr a) x)

private def OriginalBase (δ : ℝ) (x : DataPoint) : Prop := LateAddedRegular δ x.2

private def OriginalRecoilDomain (a : Fin 3) (δ : ℝ) (x : DataPoint) : Prop :=
  OriginalBase δ x ∧ originalFraction a x ≤ 1/8

private structure OriginalDomain (c : Constants) (a : Fin 3) (δ : ℝ) (x : DataPoint) : Prop where
  recoil : OriginalRecoilDomain a δ x
  width : x.1 ∈ Icc δ 1
  time : originalTime c x ≤ 3/4
  hard : δ ≤ c.mass * originalHard a x
  soft : ∀ o, x.1 ≤ originalSoft o a x

private theorem original_snd_bound : OriginalBound OriginalBase (fun x => x.2) := by
  refine ⟨0, 1, zero_le_one, fun δ hδ x hx => ?_⟩
  rw [pow_zero, div_one]
  refine ⟨contDiffAt_snd, hx.1, ?_⟩
  have h : LipschitzWith 1 (fun x : DataPoint => x.2) :=
    LipschitzWith.of_dist_le_mul (by intro x y; simp [Prod.dist_eq])
  simpa only [NNReal.coe_one] using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) h

private theorem original_mass_bound : OriginalBound OriginalBase originalMass :=
  original_bound_comp (g := fun x : DataPoint => x.2) (show OriginalBound LateAddedRegular lateAddedMass from lateAdded_mass_bound)
    original_snd_bound (fun _ _ hx => hx)

private theorem original_mass_inv_bound : OriginalBound OriginalBase (fun x => (originalMass x)⁻¹) :=
  original_bound_comp (g := fun x : DataPoint => x.2) (show OriginalBound LateAddedRegular (fun z => (lateAddedMass z)⁻¹) from lateAdded_inverse_mass_bound)
    original_snd_bound (fun _ _ hx => hx)

private theorem original_energy_bound (j : IndexSlot) : OriginalBound OriginalBase (originalEnergy j) :=
  original_bound_comp (g := fun x : DataPoint => x.2) (show OriginalBound LateAddedRegular (lateAddedEnergy j) from (lateAdded_energy_bound j))
    original_snd_bound (fun _ _ hx => hx)

private theorem original_energy_inv_bound (j : IndexSlot) :
    OriginalBound OriginalBase (fun x => (originalEnergy j x)⁻¹) :=
  original_bound_comp (g := fun x : DataPoint => x.2) (show OriginalBound LateAddedRegular (fun z => (lateAddedEnergy j z)⁻¹) from (lateAdded_inverse_energy_bound j))
    original_snd_bound (fun _ _ hx => hx)

private theorem original_time_bound (c : Constants) : OriginalBound OriginalBase (originalTime c) := by
  change LateOrdinaryRealBound OriginalBase (fun x => originalMass x / c.mass)
  simpa only [div_eq_mul_inv] using lateOrdinary_real_mul
    (S := OriginalBase) original_mass_bound (lateOrdinary_real_const c.mass⁻¹)

private theorem original_fraction_bound (a : Fin 3) : OriginalBound OriginalBase (originalFraction a) := by
  change LateOrdinaryRealBound OriginalBase (fun x => originalEnergy (.inr a) x / originalMass x)
  simpa only [div_eq_mul_inv] using lateOrdinary_real_mul
    (S := OriginalBase) (original_energy_bound (.inr a)) original_mass_inv_bound

private theorem original_leg_bound (j : IndexSlot) :
    OriginalBound OriginalBase (fun x => lateTreeLeg j x.2) := by
  apply original_bound_comp (T := LateAddedRegular) (g := fun x : DataPoint => x.2)
      (hg := original_snd_bound) (h := fun _ _ hx => hx)
  refine ⟨0,1,zero_le_one,fun δ hδ z hz => ?_⟩
  rw [pow_zero, div_one]
  have hzero : lateTreeLeg j 0 = 0 := by cases j <;> rfl
  have hL := lateTree_leg_lipschitz j
  refine ⟨(lateTree_leg_smooth j).contDiffAt, ?_, ?_⟩
  · have hb := (hL.norm_sub_le z 0)
    simpa only [hzero, sub_zero, NNReal.coe_one, one_mul] using
      (by simpa only [hzero, sub_zero, NNReal.coe_one, one_mul] using hb :
        ‖lateTreeLeg j z‖ ≤ ‖z‖).trans hz.1
  · simpa only [NNReal.coe_one] using norm_fderiv_le_of_lipschitz ℝ (x₀ := z) hL

private theorem original_axis_bound (j : IndexSlot) : OriginalBound OriginalBase (originalAxis j) :=
  original_bound_smul (original_energy_inv_bound j) (original_leg_bound j)

private theorem original_axis_unit {δ : ℝ} (hδ : 0 < δ) {x : DataPoint} (hx : OriginalBase δ x)
    (j : IndexSlot) : ‖originalAxis j x‖ = 1 :=
  norm_unitDirection_eq_one (norm_pos_iff.mp (hδ.trans_le (hx.2.2 j)))

private theorem original_recoil_mem_of_pos {a : Fin 3} {x : DataPoint}
    (hm : 0 < originalMass x) (hw : lateTreeLeg (.inr (a+1)) x.2 ≠ 0)
    (hρ : originalFraction a x ≤ 1/8) : originalRecoil a x ∈ recoilCompact := by
  refine ⟨⟨div_nonneg (norm_nonneg _) hm.le, hρ⟩, ?_, ?_⟩
  · simpa only [Metric.mem_closedBall, dist_zero_right, originalRecoil, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr hm.le), originalFraction, originalEnergy, lateAddedEnergy, div_eq_mul_inv, mul_comm] using hρ
  · simpa only [Metric.mem_sphere, dist_zero_right, originalRecoil, originalAxis] using
      norm_unitDirection_eq_one hw

private theorem original_recoil_mem {a : Fin 3} {δ : ℝ} (hδ : 0 < δ) {x : DataPoint}
    (hx : OriginalRecoilDomain a δ x) : originalRecoil a x ∈ recoilCompact :=
  original_recoil_mem_of_pos (hδ.trans_le hx.1.2.1.1)
    (norm_pos_iff.mp (hδ.trans_le (hx.1.2.2 (.inr (a+1))))) hx.2

private theorem original_turn_unit {a : Fin 3} {δ : ℝ} (hδ : 0 < δ) {x : DataPoint}
    (hx : OriginalRecoilDomain a δ x) : ‖originalTurn a x‖ = 1 :=
  norm_unitDirection_eq_one (recoil_raw_ne_zero (original_recoil_mem hδ hx))

private theorem original_turn_bound (a : Fin 3) :
    OriginalBound (fun δ x => δ ∈ Ioc (0 : ℝ) 1 ∧ OriginalRecoilDomain a δ x) (originalTurn a) := by
  have h : OriginalBound OriginalBase (originalRecoil a) := original_bound_prod
    (original_fraction_bound a) (original_bound_prod
      (original_bound_smul original_mass_inv_bound (original_leg_bound (.inr a)))
      (original_axis_bound (.inr (a+1))))
  exact original_bound_comp (g := originalRecoil a) recoil_unit_bound
    (original_bound_restrict h (fun _ _ hx => hx.2.1)) (fun _ _ hx => original_recoil_mem hx.1.1 hx.2)

private theorem original_gap_bound :
    OriginalBound (fun _ (z : Space3 × Space3) => ‖z‖ ≤ 1) (fun z => originalGap z.1 z.2) := by
  have hs : ContDiff ℝ 1 (fun z : Space3 × Space3 => originalGap z.1 z.2) :=
    contDiff_const.sub ((contDiff_fst.inner ℝ contDiff_snd).pow 2)
  have h : OriginalBound (fun _ (z : Space3 × Space3) => z ∈ Metric.closedBall 0 1)
      (fun z => originalGap z.1 z.2) :=
    original_bound_compact (isCompact_closedBall _ _) isOpen_univ (subset_univ _) hs.contDiffOn
  exact original_bound_restrict h (by simp only [Metric.mem_closedBall, dist_zero_right]; exact fun _ _ h => h)

private theorem original_axis_choice_bound (a : Fin 3) (o : Bool) :
    OriginalBound (fun δ x => δ ∈ Ioc (0 : ℝ) 1 ∧ OriginalRecoilDomain a δ x)
      (fun x => if o then originalAxis (.inl 0) x else originalTurn a x) := by
  cases o
  · simpa only [Bool.false_eq_true, ↓reduceIte] using original_turn_bound a
  · simpa only [↓reduceIte] using
      (original_bound_restrict (original_axis_bound (.inl 0))
        (T := fun δ x => δ ∈ Ioc (0 : ℝ) 1 ∧ OriginalRecoilDomain a δ x) (fun _ _ hx => hx.2.1))

private theorem original_hard_bound (a : Fin 3) :
    OriginalBound (fun δ x => δ ∈ Ioc (0 : ℝ) 1 ∧ OriginalRecoilDomain a δ x) (originalHard a) := by
  refine original_bound_comp (g := fun x => (originalAxis (.inl 0) x, originalTurn a x)) original_gap_bound
    (original_bound_prod (original_bound_restrict (original_axis_bound (.inl 0)) (fun _ _ hx => hx.2.1))
      (original_turn_bound a)) ?_
  intro δ x hx
  simp only [Prod.norm_def, original_axis_unit hx.1.1 hx.2.1, original_turn_unit hx.1.1 hx.2, max_self, le_refl]

private theorem original_soft_bound (a : Fin 3) (o : Bool) :
    OriginalBound (fun δ x => δ ∈ Ioc (0 : ℝ) 1 ∧ OriginalRecoilDomain a δ x) (originalSoft o a) := by
  refine original_bound_comp (g := fun x =>
    ((if o then originalAxis (.inl 0) x else originalTurn a x), originalAxis (.inr a) x)) original_gap_bound
    (original_bound_prod (original_axis_choice_bound a o)
      (original_bound_restrict (original_axis_bound (.inr a)) (fun _ _ hx => hx.2.1))) ?_
  intro δ x hx
  cases o <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.norm_def,
    original_axis_unit hx.1.1 hx.2.1, original_turn_unit hx.1.1 hx.2, max_self, le_refl]

private theorem original_soft_germ_bound (c : Constants) (a : Fin 3) (o : Bool) (i j : Axis) :
    OriginalBound (fun δ x => δ ∈ Ioc (0 : ℝ) 1 ∧ OriginalDomain c a δ x)
      (fun x => lateSoftRegular c i j (originalSoftPoint o a x)) := by
  let S := fun δ x => δ ∈ Ioc (0 : ℝ) 1 ∧ OriginalDomain c a δ x
  have hEta : OriginalBound S (fun x => x.1) := by
    refine ⟨0,1,zero_le_one,fun δ hδ x hx => ?_⟩
    have hs₀ : 0 ≤ x.1 := hδ.1.le.trans hx.2.width.1
    have hLip : LipschitzWith 1 (fun x : DataPoint => x.1) :=
      LipschitzWith.of_dist_le_mul (by intro x y; simp [Prod.dist_eq])
    exact ⟨contDiffAt_fst, by simpa only [Real.norm_of_nonneg hs₀,pow_zero,div_one] using hx.2.width.2,
      by simpa only [pow_zero,div_one,NNReal.coe_one] using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hLip⟩
  have hm := original_bound_restrict original_mass_bound (T := S) (fun _ _ hx => hx.2.recoil.1)
  have hAxis := original_bound_restrict (original_axis_choice_bound a o)
    (T := S) (fun _ _ hx => ⟨hx.1,hx.2.recoil⟩)
  have hL := original_bound_restrict (original_axis_bound (.inr a)) (T := S) (fun _ _ hx => hx.2.recoil.1)
  refine original_bound_comp (lateSoft_regular_bound c i j)
    (original_bound_prod hEta (original_bound_prod hm (original_bound_prod hAxis hL))) ?_
  intro δ x hx
  refine ⟨?_, hx.2.width.1, hx.2.width.1.trans (hx.2.soft o)⟩
  have hm₀ : 0 ≤ originalMass x := hx.1.1.le.trans hx.2.recoil.1.2.1.1
  have hη₀ : 0 ≤ x.1 := hx.1.1.le.trans hx.2.width.1
  have hm₁ : originalMass x ≤ 1 := hx.2.recoil.1.2.1.2
  have hn : ‖if o then originalAxis (.inl 0) x else originalTurn a x‖ = 1 := by
    cases o <;> simp only [Bool.false_eq_true, ↓reduceIte, original_axis_unit hx.1.1 hx.2.recoil.1,
      original_turn_unit hx.1.1 hx.2.recoil]
  simp only [originalSoftPoint, Prod.norm_def, Real.norm_of_nonneg hm₀, Real.norm_of_nonneg hη₀, hn,
    original_axis_unit hx.1.1 hx.2.recoil.1, max_self]
  exact max_le hx.2.width.2 (max_le hm₁ le_rfl)

private theorem original_step_bound {S : ℝ → DataPoint → Prop} {f : DataPoint → ℝ}
    (hf : LateOrdinaryRealBound S f) : LateOrdinaryRealBound S (fun x => step (f x)) := by
  obtain ⟨D,hD,hD'⟩ := lateSoft_step_fderiv_bound
  obtain ⟨b,C,hC,h⟩ := hf
  refine ⟨b,max 1 (D*C),zero_le_one.trans (le_max_left _ _), fun δ hδ x hx => ?_⟩
  obtain ⟨hs,_,hd⟩ := h δ hδ x hx
  have hg := (step_smooth 1).contDiffAt (x := f x)
  refine ⟨hg.fun_comp x hs, ?_, ?_⟩
  · have hv : ‖step (f x)‖ ≤ 1 := by
      unfold step
      rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    calc
      _ ≤ 1 := hv
      _ ≤ 1/δ^b := by simpa only [pow_zero,div_one] using lateTree_enlarge hδ zero_le_one (Nat.zero_le b)
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_left _ _) (pow_nonneg hδ.1.le _)
  · calc
      _ ≤ D*(C/δ^b) := original_comp_norm (hg.differentiableAt (by norm_num))
        (hs.differentiableAt (by norm_num)) (hD' _) hd
      _ = D*C/δ^b := by rw [mul_div_assoc]
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg hδ.1.le _)

private theorem original_pow_bound {S : ℝ → DataPoint → Prop} {f : DataPoint → ℝ}
    (hf : LateOrdinaryRealBound S f) (n : ℕ) : LateOrdinaryRealBound S (fun x => f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using lateOrdinary_real_const (S := S) 1
  | succ n ih => simpa only [pow_succ] using lateOrdinary_real_mul ih hf

private theorem original_eta_inv_bound (c : Constants) (a : Fin 3) :
    LateOrdinaryRealBound (OriginalDomain c a) (fun x => x.1⁻¹) := by
  have h : OriginalBound (OriginalDomain c a) (fun x => x.1) := by
    refine ⟨0,1,zero_le_one,fun δ hδ x hx => ?_⟩
    have hx₀ : 0 ≤ x.1 := hδ.1.le.trans hx.width.1
    have hl : LipschitzWith 1 (fun x : DataPoint => x.1) :=
      LipschitzWith.of_dist_le_mul (by intro x y; simp [Prod.dist_eq])
    exact ⟨contDiffAt_fst, by simpa only [Real.norm_of_nonneg hx₀,pow_zero,div_one] using hx.width.2,
      by simpa only [NNReal.coe_one,pow_zero,div_one] using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hl⟩
  exact lateOrdinary_inv h fun δ hδ x hx => by
    rw [abs_of_pos (hδ.1.trans_le hx.width.1)]
    exact hx.width.1

private def originalLog (c : Constants) (x : DataPoint) : ℝ :=
  1 + Real.log c.mass + -1 * Real.log (originalMass x)

private def originalBody (A : CollisionData) (c : Constants) (a : Fin 3) (i j : Axis) (x : DataPoint) : ℝ :=
  let d := originalHard a x / 4
  let sN := step (originalSoft true a x / x.1)
  let sV := step (originalSoft false a x / x.1)
  let F := sV * lateSoftRegular c i j (originalSoftPoint true a x) -
    sN * lateSoftRegular c i j (originalSoftPoint false a x)
  A.ceiling (originalTime c x) * A.χ (originalHard a x * originalLog c x) *
    ((c.vertex * originalMass x)^2 / 8 * (d⁻¹-2+d)) * F /
    originalEnergy (.inr a) x * ratio (originalTime c x) (originalFraction a x) / Real.sqrt 3

private theorem original_body_bound (A : CollisionData) (c : Constants) (a : Fin 3) (i j : Axis) :
    OriginalBound (fun δ x => δ ∈ Ioc (0 : ℝ) 1 ∧ OriginalDomain c a δ x) (originalBody A c a i j) := by
  let S := fun δ x => δ ∈ Ioc (0 : ℝ) 1 ∧ OriginalDomain c a δ x
  have hbase (δ) (x : DataPoint) (hx : S δ x) : OriginalBase δ x := hx.2.recoil.1
  have hM : LateOrdinaryRealBound S originalMass := original_bound_restrict original_mass_bound hbase
  have hMInv := original_bound_restrict original_mass_inv_bound hbase
  have hT := original_bound_restrict (original_time_bound c) hbase
  have hρ := original_bound_restrict (original_fraction_bound a) hbase
  have hG := original_bound_restrict (original_hard_bound a) (T := S) (fun _ _ hx => ⟨hx.1,hx.2.recoil⟩)
  have hGapScaled := lateOrdinary_real_mul (lateOrdinary_real_const c.mass) hG
  have hGapInv := lateOrdinary_inv hGapScaled fun δ hδ x hx => by
    rw [abs_of_pos (hδ.1.trans_le hx.2.hard)]
    exact hx.2.hard
  have hdInv : LateOrdinaryRealBound S (fun x => (originalHard a x/4)⁻¹) := by
    have he : (fun x => (originalHard a x/4)⁻¹) =
        (fun x => (4*c.mass) * (c.mass*originalHard a x)⁻¹) := by
      funext x
      rw [inv_div, div_eq_mul_inv, mul_inv]
      have hc := (planck_pos c).ne'
      calc
        _ = 4 * (c.mass * c.mass⁻¹) * (originalHard a x)⁻¹ := by rw [mul_inv_cancel₀ hc, mul_one]
        _ = _ := by ring
    rw [he]
    exact lateOrdinary_real_mul (lateOrdinary_real_const (4*c.mass)) hGapInv
  have hd := lateOrdinary_real_mul hG (lateOrdinary_real_const (4:ℝ)⁻¹)
  have hD := lateOrdinary_real_add (lateOrdinary_real_add hdInv (lateOrdinary_real_const (-2))) hd
  have hTree := lateOrdinary_real_mul (lateOrdinary_real_mul
    (original_pow_bound (lateOrdinary_real_mul (lateOrdinary_real_const c.vertex) hM) 2)
    (lateOrdinary_real_const (8:ℝ)⁻¹)) hD
  have hlog := lateOrdinary_log hM (fun _ _ _ hx => hx.2.recoil.1.2.1)
  have hLog := lateOrdinary_real_add (lateOrdinary_real_const (1 + Real.log c.mass))
    (lateOrdinary_real_mul (lateOrdinary_real_const (-1)) hlog)
  have hChi := lateOrdinary_chi A (lateOrdinary_real_mul hG hLog)
  have hCeil : LateOrdinaryRealBound S (fun x => A.ceiling (originalTime c x)) := by
    have hC : OriginalBound (fun _ t => t ∈ Icc 0 (3/4)) A.ceiling :=
      original_bound_compact isCompact_Icc isOpen_univ (subset_univ _) ((A.windows.1 1).2.contDiffOn)
    exact original_bound_comp hC hT fun _ _ hx =>
      ⟨div_nonneg ((hbase _ _ hx).2.1.1.trans' hx.1.1.le) (planck_pos c).le, hx.2.time⟩
  have hTInv : LateOrdinaryRealBound S (fun x => (originalTime c x)⁻¹) := by
    have he : (fun x => (originalTime c x)⁻¹) = fun x => c.mass * (originalMass x)⁻¹ := by
      funext x
      rw [originalTime, inv_div, div_eq_mul_inv]
    rw [he]
    exact lateOrdinary_real_mul (lateOrdinary_real_const c.mass) hMInv
  have hR₁ := original_step_bound (lateOrdinary_real_mul hρ (original_pow_bound hTInv 6))
  have hR₂ := original_step_bound (lateOrdinary_real_mul
    (lateOrdinary_real_mul (lateOrdinary_real_const 2) hρ) (original_pow_bound hTInv 4))
  have hRatio := lateOrdinary_real_mul hR₁ (lateOrdinary_real_add (lateOrdinary_real_const 1)
    (lateOrdinary_real_mul (lateOrdinary_real_const (-1)) hR₂))
  have hStep (o : Bool) := original_step_bound (lateOrdinary_real_mul
    (original_bound_restrict (original_soft_bound a o) (T := S) (fun _ _ hx => ⟨hx.1,hx.2.recoil⟩))
    (original_bound_restrict (original_eta_inv_bound c a) (T := S) (fun _ _ hx => hx.2)))
  have hF₀ := lateOrdinary_real_mul (hStep false) (original_soft_germ_bound c a true i j)
  have hF₁ := lateOrdinary_real_mul (hStep true) (original_soft_germ_bound c a false i j)
  have hF := lateOrdinary_real_add hF₀ (lateOrdinary_real_mul (lateOrdinary_real_const (-1)) hF₁)
  have hk := original_bound_restrict (original_energy_inv_bound (.inr a)) hbase
  change LateOrdinaryRealBound S (originalBody A c a i j)
  unfold originalBody ratio originalLog
  simpa only [div_eq_mul_inv, sub_eq_add_neg, neg_one_mul, inv_pow] using
    lateOrdinary_real_mul (lateOrdinary_real_mul (lateOrdinary_real_mul
      (lateOrdinary_real_mul (lateOrdinary_real_mul (lateOrdinary_real_mul hCeil hChi) hTree) hF) hk)
      hRatio) (lateOrdinary_real_const (Real.sqrt 3)⁻¹)

private theorem original_mass_rest {η m : ℝ} {p : Shell 2} {q : Shell 3}
    (hp : total p = (m,0)) : originalMass (η,p,q) = m :=
  congrArg Prod.fst hp

private theorem original_fraction_rest {η m : ℝ} {p : Shell 2} {q : Shell 3}
    (hm : 0 < m) (hp : total p = (m,0)) (a : Fin 3) :
    originalFraction a (η,p,q) = markedRho p q a := by
  change ‖q a‖ / originalMass (η,p,q) = _
  rw [original_mass_rest hp]
  unfold markedRho
  rw [hp, invariantMass_rest m hm.le]
  simp only [minkowski, nullVec, inner_zero_left, add_zero]
  field_simp

private theorem original_turn_rest {η m : ℝ} {p : Shell 2} {q : Shell 3}
    (hm : 0 < m) (hp : total p = (m,0)) (a : Fin 3) (ha : q (a+1) ≠ 0) :
    originalTurn a (η,p,q) = unitDirection (rest ((m,0)-nullVec (q a)) (nullVec (q (a+1)))).2 := by
  change recoilUnit (‖q a‖ / originalMass (η,p,q), (originalMass (η,p,q))⁻¹ • q a,
    unitDirection (q (a+1))) = _
  rw [original_mass_rest hp]
  exact recoil_unit_eq hm (q a) (q (a+1)) ha

private theorem original_hard_rest {η m : ℝ} {p : Shell 2} {q : Shell 3}
    (hm : 0 < m) (hp : total p = (m,0)) (a : Fin 3) (ha : q (a+1) ≠ 0) :
    originalHard a (η,p,q) = originalDistance p q a := by
  unfold originalHard originalGap originalDistance originalCos
  rw [original_turn_rest hm hp a ha, hp]
  simp only [rest_at_rest m hm]
  rfl

private theorem original_cone_rest {η m : ℝ} {p : Shell 2} {q : Shell 3}
    (hm : 0 < m) (hp : total p = (m,0)) (a : Fin 3) (ha : q (a+1) ≠ 0) :
    lateOriginalCone η p q a = step (originalSoft true a (η,p,q) / η) *
      step (originalSoft false a (η,p,q) / η) := by
  unfold lateOriginalCone originalSoft originalGap
  rw [original_turn_rest hm hp a ha, hp]
  rfl

private theorem original_body_rest (A : CollisionData) (c : Constants) (hA : A.ratio = ratio)
    {η m : ℝ} {p : Shell 2} {q : Shell 3} (a : Fin 3) (i j : Axis)
    (hm : 0 < m) (hp : total p = (m,0)) (ha : q (a+1) ≠ 0) (ht : m / c.mass ≤ 1)
    (hN : ‖originalAxis (.inl 0) (η,p,q)‖ = 1)
    (hV : ‖originalTurn a (η,p,q)‖ = 1)
    (hL : ‖originalAxis (.inr a) (η,p,q)‖ = 1)
    (hs : ∀ o, 0 < originalSoft o a (η,p,q)) :
    originalBody A c a i j (η,p,q) = lateOriginalCone η p q a * originalMark A c p q a i j := by
  let x : DataPoint := (η,p,q)
  let n := originalAxis (.inl 0) x
  let v := originalTurn a x
  let l := originalAxis (.inr a) x
  have he (o : Bool) :
      lateSoftRegular c i j (originalSoftPoint o a x) =
        step (originalSoft o a x / η) * softSum c (m,0) (if o then n else v) l i j := by
    have hU : ‖if o then n else v‖ = 1 := by cases o <;> assumption
    rw [lateSoft_sum_rest c hm _ l hU hL i j (hs o)]
    dsimp only [lateSoftRegular, originalSoftPoint, lateSoftGap]
    have hmx : originalMass x = m := original_mass_rest hp
    rw [hmx]
    simp only [div_eq_mul_inv, mul_assoc, originalSoft, originalGap, x, n, v, l]
  have hLog : 1 + |Real.log (m / c.mass)| = originalLog c x := by
    rw [abs_of_nonpos (Real.log_nonpos (div_nonneg hm.le (planck_pos c).le) ht),
      Real.log_div hm.ne' (planck_pos c).ne', originalLog, original_mass_rest hp]
    ring
  have hd : (1 - ⟪n,v⟫_ℝ) / 2 * (1 - (1 - ⟪n,v⟫_ℝ) / 2) = originalHard a x / 4 := by
    unfold originalHard originalGap
    change _ = (1 - ⟪n,v⟫_ℝ ^ 2) / 4
    ring
  have hRho : originalFraction a x = -minkowski (m,0) (nullVec (q a)) / m^2 := by
    rw [original_fraction_rest hm hp a, markedRho, hp, invariantMass_rest m hm.le]
  have hv : unitDirection (rest ((m,0)-nullVec (q a)) (nullVec (q (a+1)))).2 = v :=
    (original_turn_rest hm hp a ha).symm
  have he0 : originalEnergy (.inr a) x = ‖q a‖ := rfl
  have hn : unitDirection (nullVec (p 0)).2 = n := rfl
  have hl : unitDirection (q a) = l := rfl
  have hg : 1 - ⟪n,v⟫_ℝ ^ 2 = originalHard a x := rfl
  simp only [original_cone_rest hm hp a ha, originalBody, originalMark, hp,
    rest_at_rest m hm, invariantMass_rest m hm.le, hA, Matrix.sub_apply, hLog, originalTime,
    original_mass_rest hp, hn, hl, hv, hg, hd]
  rw [he true, he false, he0, hRho]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

private theorem original_support (A : CollisionData) (c : Constants)
    {η m : ℝ} {p : Shell 2} {q : Shell 3} (a : Fin 3) (i j : Axis)
    (hm : 0 < m) (hp : total p = (m,0)) (ha : q (a+1) ≠ 0)
    (hn : originalMark A c p q a i j ≠ 0) :
    originalTime c (η,p,q) < 1/2 ∧ originalFraction a (η,p,q) ≤ 1/16 ∧
      m < c.mass * originalHard a (η,p,q) := by
  have hM : invariantMass (total p) = m := hp ▸ invariantMass_rest m hm.le
  obtain ⟨ht, hc⟩ := originalMark_angular_cut A c p q a i j hn
  rw [hM] at ht hc
  have hρ := (late_block_original_rho A c p q a i j (hM.symm ▸ hm) hn).2
  refine ⟨?_, (original_fraction_rest hm hp a).trans_le hρ, ?_⟩
  · simpa only [originalTime, original_mass_rest hp] using ht
  · let t := m / c.mass
    have ht₀ : 0 < t := div_pos hm (planck_pos c)
    have ht₁ : t < 1 := ht.trans (by norm_num)
    have hLog : 1 - Real.log t ≤ t⁻¹ := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ht₀)
      rw [Real.log_inv] at h
      linarith
    rw [← original_hard_rest hm hp a ha, abs_of_neg (Real.log_neg ht₀ ht₁),
      ← sub_eq_add_neg] at hc
    have hGap : 0 < originalHard a (η,p,q) := pos_of_mul_pos_left
      (zero_lt_one.trans hc) (by linarith [Real.log_neg ht₀ ht₁])
    have h := hc.trans_le (mul_le_mul_of_nonneg_left hLog hGap.le)
    have he := (lt_div_iff₀ ht₀).mp (by simpa only [div_eq_mul_inv] using h)
    exact (div_lt_iff₀ (planck_pos c)).mp (by simpa only [one_mul] using he) |>.trans_eq (mul_comm _ _)

private theorem original_angular_bound (c : Constants) :
    ∃ C ≥ (0 : ℝ), ∀ k, ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ u : ℝ, δ ≤ c.mass*u →
      ‖canonicalActiveBands.angular k u‖ ≤ C/δ ∧
        ‖fderiv ℝ (canonicalActiveBands.angular k) u‖ ≤ C/δ := by
  obtain ⟨D,hD,hderiv⟩ := late_angular_jet
  obtain ⟨l,L,hl,hL,hsupp⟩ := canonicalActiveBands.support
  refine ⟨max 1 (D * max 1 (c.mass * L)), zero_le_one.trans (le_max_left _ _), ?_⟩
  intro k δ hδ u hu
  have hu₀ : 0 < u := pos_of_mul_pos_right (hδ.1.trans_le hu) (planck_pos c).le
  have hsum := canonicalActiveBands.sum_one u hu₀
  have hval := (hsum.summable.le_tsum k
    (fun j _ => canonicalActiveBands.nonneg j u)).trans_eq hsum.tsum_eq
  have hbound : 1 ≤ max 1 (c.mass*L)/δ :=
    (le_div_iff₀ hδ.1).mpr (by simpa only [one_mul] using hδ.2.trans (le_max_left 1 (c.mass*L)))
  refine ⟨?_, ?_⟩
  · rw [Real.norm_of_nonneg (canonicalActiveBands.nonneg k u)]
    exact hval.trans ((le_div_iff₀ hδ.1).mpr
      (by simpa only [one_mul] using hδ.2.trans (le_max_left _ _)))
  · rw [← norm_deriv_eq_norm_fderiv]
    by_cases hk : k = 0 ∨ u ≤ L * dyad k
    · have hk' : (4 : ℝ)^k ≤ max 1 (c.mass*L)/δ := by
        rcases hk with rfl | hk
        · simpa only [pow_zero] using hbound
        · apply (le_div_iff₀ hδ.1).mpr
          have h := hu.trans (mul_le_mul_of_nonneg_left hk (planck_pos c).le)
          rw [dyad, inv_pow, ← mul_assoc] at h
          have hpow : 0 < (4 : ℝ)^k := by positivity
          have h' := (le_div_iff₀ hpow).mp (by simpa only [div_eq_mul_inv] using h)
          rw [mul_comm]
          exact h'.trans (le_max_right _ _)
      calc
        _ ≤ D * (4 : ℝ)^k := hderiv k u
        _ ≤ D * (max 1 (c.mass * L)/δ) := mul_le_mul_of_nonneg_left hk' hD
        _ ≤ _ := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (le_max_right _ _) hδ.1.le
    · push Not at hk
      have hz : canonicalActiveBands.angular k =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hk.2] with y hy
        exact not_not.mp (fun h => (not_le_of_gt hy) ((hsupp k y h).2.resolve_left hk.1))
      rw [hz.deriv_eq, deriv_const, norm_zero]
      exact div_nonneg (zero_le_one.trans (le_max_left _ _)) hδ.1.le

private def originalWeightedBody (A : CollisionData) (c : Constants) (k : ℕ)
    (a : Fin 3) (i j : Axis) (x : DataPoint) : ℝ :=
  canonicalActiveBands.angular k (originalHard a x) * originalBody A c a i j x

private theorem original_weighted_bound (A : CollisionData) (c : Constants)
    (a : Fin 3) (i j : Axis) :
    ∃ b : ℕ, ∃ C ≥ (0 : ℝ), ∀ k, ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ x, OriginalDomain c a δ x →
      ContDiffAt ℝ 1 (originalWeightedBody A c k a i j) x ∧
      ‖originalWeightedBody A c k a i j x‖ ≤ C/δ^b ∧
      ‖fderiv ℝ (originalWeightedBody A c k a i j) x‖ ≤ C/δ^b := by
  obtain ⟨d,D,hD,hA⟩ := original_body_bound A c a i j
  obtain ⟨e,E,hE,hG⟩ := original_hard_bound a
  obtain ⟨B,hB,hB'⟩ := original_angular_bound c
  refine ⟨(e+1)+d, (B*max 1 E)*D + (B*max 1 E)*D, by positivity, ?_⟩
  intro k δ hδ x hx
  obtain ⟨hS,hV,hDer⟩ := hA δ hδ x ⟨hδ,hx⟩
  obtain ⟨hGs,_,hGd⟩ := hG δ hδ x ⟨hδ,hx.recoil⟩
  obtain ⟨hAv,hAd⟩ := hB' k δ hδ (originalHard a x) hx.hard
  have hAng := (canonicalActiveBands.smooth k 1).contDiffAt (x := originalHard a x)
  have hF := hAng.fun_comp x hGs
  have hC : 0 ≤ B*max 1 E := by positivity
  let f := fun x => canonicalActiveBands.angular k (originalHard a x)
  have hFv : ‖f x‖ ≤ B*max 1 E/δ^(e+1) := by
    have h' := lateTree_enlarge hδ hB (show 1 ≤ e+1 by omega)
    rw [pow_one] at h'
    exact (hAv.trans h').trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right hB (le_max_left _ _)) (pow_nonneg hδ.1.le _))
  have hFd : ‖fderiv ℝ f x‖ ≤ B*max 1 E/δ^(e+1) := by
    calc
      _ ≤ (B/δ)*(E/δ^e) := original_comp_norm (hAng.differentiableAt (by norm_num))
        (hGs.differentiableAt (by norm_num)) hAd hGd
      _ = B*E/δ^(e+1) := by rw [div_mul_div_comm, pow_succ, mul_comm δ]
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hB)
        (pow_nonneg hδ.1.le _)
  have hprod : (B*max 1 E/δ^(e+1)) * (D/δ^d) = (B*max 1 E)*D/δ^((e+1)+d) := by
    simp only [div_mul_div_comm, pow_add, pow_one]
  have hCδ := div_nonneg hC (pow_nonneg hδ.1.le (e+1))
  refine ⟨hF.mul hS, ?_, ?_⟩
  · change ‖f x * originalBody A c a i j x‖ ≤ _
    rw [norm_mul, add_div]
    exact ((mul_le_mul hFv hV (norm_nonneg _) hCδ).trans_eq hprod).trans
      (le_add_of_nonneg_right (div_nonneg (mul_nonneg hC hD) (pow_nonneg hδ.1.le _)))
  · change ‖fderiv ℝ (fun x => f x * originalBody A c a i j x) x‖ ≤ _
    rw [fderiv_fun_mul (hF.differentiableAt (by norm_num)) (hS.differentiableAt (by norm_num)),
      add_div]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, mul_comm ‖originalBody A c a i j x‖]
    exact add_le_add ((mul_le_mul hFv hDer (norm_nonneg _) hCδ).trans_eq hprod)
      ((mul_le_mul hFd hV (norm_nonneg _) hCδ).trans_eq hprod)

private theorem original_base_rest {η m δ : ℝ} {p : Shell 2} {q : Shell 3}
    (hp : total p = (m,0)) (hq : total q = (m,0)) (hm : m ∈ Icc δ 1)
    (hpf : ∀ a, δ ≤ ‖p a‖) (hqf : ∀ a, δ ≤ ‖q a‖) : OriginalBase δ (η,p,q) := by
  have hp₁ : ‖p‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k =>
    (shell_leg_norm_le_total p k).trans (by rw [hp]; exact hm.2)
  have hq₁ : ‖q‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k =>
    (shell_leg_norm_le_total q k).trans (by rw [hq]; exact hm.2)
  refine ⟨max_le hp₁ hq₁, ?_, ?_⟩
  · change originalMass (η,p,q) ∈ Icc δ 1
    rw [original_mass_rest hp]
    exact hm
  · rintro (b | b)
    · exact hpf b
    · exact hqf b

/-- The two-cone-cut original mark with its canonical angular weight has a local
Cartesian first jet on every conserving rest pair. The charge is polynomial
in the inverse common floor, uniformly over angular bands and tensor slots. -/
theorem late_original_cone_jet (A : CollisionData) (c : Constants) (hA : A.ratio = ratio) :
    ∃ b : ℕ, ∃ C ≥ (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ η ∈ Icc δ 1,
      ∀ (p : Shell 2) (q : Shell 3) (m : ℝ), total p = (m,0) → total q = (m,0) →
      m ∈ Icc δ 1 → (∀ b, δ ≤ ‖p b‖) → (∀ b, δ ≤ ‖q b‖) →
      ∀ (k : ℕ) (a : Fin 3) (i j : Axis), ∃ f : Shell 2 × Shell 3 → ℝ,
        (∀ᶠ z in 𝓝 (p,q), ∀ M : ℝ, 0 < M → total z.1 = (M,0) → total z.2 = (M,0) →
          f z = canonicalActiveBands.angular k (originalDistance z.1 z.2 a) *
            (lateOriginalCone η z.1 z.2 a * originalMark A c z.1 z.2 a i j)) ∧
        ContDiffAt ℝ 1 f (p,q) ∧ ‖f (p,q)‖ ≤ C/δ^b ∧ ‖fderiv ℝ f (p,q)‖ ≤ C/δ^b := by
  have h (s : Fin 3 × Axis × Axis) := original_weighted_bound A c s.1 s.2.1 s.2.2
  choose b C hC h using h
  let N := ∑ s, b s
  let K := ∑ s, C s
  have hK : 0 ≤ K := Finset.sum_nonneg fun s _ => hC s
  refine ⟨N,K,hK,fun δ hδ η hη p q m hp hq hm hpf hqf k a i j => ?_⟩
  let z : Point := (p,q)
  let J : Point → DataPoint := fun y => (η,y)
  let x := J z
  have hJ : ContDiffAt ℝ 1 J z := contDiffAt_const.prodMk contDiffAt_id
  have hJC : ContinuousAt J z := hJ.continuousAt
  have hx : OriginalBase δ x := original_base_rest hp hq hm hpf hqf
  have hη₀ : 0 < η := hδ.1.trans_le hη.1
  have hnearLeg : ∀ᶠ y in 𝓝 z, ∀ b : IndexSlot, lateTreeLeg b y ≠ 0 := by
    apply eventually_all.mpr
    intro b
    have hE := ((lateTree_leg_smooth b).contDiffAt (x := z)).continuousAt
    have hn : lateTreeLeg b z ≠ 0 := norm_pos_iff.mp (hδ.1.trans_le (hx.2.2 b))
    exact hE.eventually (isOpen_ne.mem_nhds hn)
  have hnear_support : ∀ᶠ y in 𝓝 z, ∀ M : ℝ, 0 < M → total y.1 = (M,0) →
      originalMark A c y.1 y.2 a i j ≠ 0 →
      originalTime c (J y) < 1/2 ∧ originalFraction a (J y) ≤ 1/16 ∧
        M < c.mass * originalHard a (J y) := by
    filter_upwards [hnearLeg] with y hy
    intro M hM hp' hn
    exact original_support A c a i j hM hp' (hy (.inr (a+1))) hn
  let target (y : Point) := canonicalActiveBands.angular k (originalDistance y.1 y.2 a) *
    (lateOriginalCone η y.1 y.2 a * originalMark A c y.1 y.2 a i j)
  have hZ (hzero : ∀ᶠ y in 𝓝 z, ∀ M : ℝ, 0 < M → total y.1 = (M,0) →
      originalMark A c y.1 y.2 a i j = 0 ∨ lateOriginalCone η y.1 y.2 a = 0) :
      ∃ f : Point → ℝ,
        (∀ᶠ y in 𝓝 z, ∀ M : ℝ, 0 < M → total y.1 = (M,0) → total y.2 = (M,0) →
          f y = target y) ∧ ContDiffAt ℝ 1 f z ∧ ‖f z‖ ≤ K/δ^N ∧
          ‖fderiv ℝ f z‖ ≤ K/δ^N := by
    have hKδ : 0 ≤ K/δ^N := div_nonneg hK (pow_nonneg hδ.1.le _)
    refine ⟨fun _ => 0, ?_, contDiffAt_const, ?_, ?_⟩
    · filter_upwards [hzero] with y hy
      intro M hM hp' _
      rcases hy M hM hp' with hg | hg <;> simp [target, hg]
    · simpa only [norm_zero] using hKδ
    · simpa only [fderiv_const_apply, norm_zero] using hKδ
  obtain ⟨_,_,_,hRatio⟩ := original_fraction_bound a
  have hFrac := (hRatio δ hδ x hx).1.continuousAt.comp hJC
  by_cases hρ : originalFraction a x ≤ 1/12
  swap
  · apply hZ
    have hnear : ∀ᶠ y in 𝓝 z, 1/16 < originalFraction a (J y) :=
      hFrac.eventually (Ioi_mem_nhds (lt_of_lt_of_le (by norm_num) (le_of_lt (lt_of_not_ge hρ))))
    filter_upwards [hnear_support, hnear] with y hy hρ'
    intro M hM hp'
    exact Or.inl (not_not.mp fun hn => (not_le_of_gt hρ') (hy M hM hp' hn).2.1)
  have hXR : OriginalRecoilDomain a δ x := ⟨hx,hρ.trans (by norm_num)⟩
  obtain ⟨_,_,_,hT⟩ := original_time_bound c
  have hTime := (hT δ hδ x hx).1.continuousAt.comp hJC
  by_cases ht : originalTime c x ≤ 3/4
  swap
  · apply hZ
    have hnear : ∀ᶠ y in 𝓝 z, 1/2 < originalTime c (J y) :=
      hTime.eventually (Ioi_mem_nhds ((by norm_num : (1:ℝ)/2 < 3/4).trans (lt_of_not_ge ht)))
    filter_upwards [hnear_support, hnear] with y hy ht'
    intro M hM hp'
    exact Or.inl (not_not.mp fun hn => (not_lt_of_ge ht'.le) (hy M hM hp' hn).1)
  obtain ⟨_,_,_,hHard⟩ := original_hard_bound a
  have hG := (hHard δ hδ x ⟨hδ,hXR⟩).1.continuousAt.comp hJC
  by_cases hg : δ ≤ c.mass * originalHard a x
  swap
  · apply hZ
    obtain ⟨_,_,_,hMass⟩ := original_mass_bound
    have hM := (hMass δ hδ x hx).1.continuousAt.comp hJC
    have hval : 0 < originalMass x - c.mass * originalHard a x := sub_pos.mpr
      ((lt_of_not_ge hg).trans_le hx.2.1.1)
    have hnear : ∀ᶠ y in 𝓝 z, 0 < originalMass (J y) - c.mass*originalHard a (J y) :=
      (hM.sub (continuousAt_const.mul hG)).eventually (Ioi_mem_nhds hval)
    filter_upwards [hnear_support, hnear] with y hy hg'
    intro M hM hp'
    rw [show originalMass (J y) = M from original_mass_rest hp'] at hg'
    exact Or.inl (not_not.mp fun hn => (not_lt_of_ge (sub_pos.mp hg').le) (hy M hM hp' hn).2.2)
  have hSoft (o : Bool) : ContinuousAt (fun y => originalSoft o a (J y)) z := by
    obtain ⟨_,_,_,h⟩ := original_soft_bound a o
    exact (h δ hδ x ⟨hδ,hXR⟩).1.continuousAt.comp hJC
  by_cases hs : ∀ o, η ≤ originalSoft o a x
  swap
  · push Not at hs
    obtain ⟨o,ho⟩ := hs
    apply hZ
    have hnear : ∀ᶠ y in 𝓝 z, originalSoft o a (J y) < η :=
      (hSoft o).eventually (Iio_mem_nhds ho)
    filter_upwards [hnearLeg, hnear] with y hy hs'
    intro M hM hp'
    right
    rw [original_cone_rest hM hp' a (hy (.inr (a+1)))]
    have hstep := step_zero _ ((div_le_one hη₀).mpr hs'.le)
    cases o
    · rw [hstep, mul_zero]
    · rw [hstep, zero_mul]
  obtain ⟨hB,hV,hDer⟩ := h (a,i,j) k δ hδ x ⟨hXR,hη,ht,hg,hs⟩
  have hle : C (a,i,j)/δ^(b (a,i,j)) ≤ K/δ^N :=
    (lateTree_enlarge hδ (hC _) (lateAdded_sum_bound b (fun s => Nat.zero_le (b s)) _)).trans
      (div_le_div_of_nonneg_right (lateAdded_sum_bound C hC _) (pow_nonneg hδ.1.le _))
  have hLip : LipschitzWith 1 J := LipschitzWith.of_dist_le_mul fun y w => by
    simp [J, Prod.dist_eq]
  have hDJ : ‖fderiv ℝ J z‖ ≤ 1 := by
    simpa only [NNReal.coe_one] using norm_fderiv_le_of_lipschitz ℝ (x₀ := z) hLip
  refine ⟨fun y => originalWeightedBody A c k a i j (J y), ?_,
    hB.fun_comp z hJ, hV.trans hle, ?_⟩
  · have hnearT : ∀ᶠ y in 𝓝 z, originalTime c (J y) < 1 :=
      hTime.eventually (Iio_mem_nhds (ht.trans_lt (by norm_num)))
    have hnearR : ∀ᶠ y in 𝓝 z, originalFraction a (J y) < 1/8 :=
      hFrac.eventually (Iio_mem_nhds (hρ.trans_lt (by norm_num)))
    have hnearS : ∀ᶠ y in 𝓝 z, ∀ o, 0 < originalSoft o a (J y) :=
      eventually_all.mpr fun o => (hSoft o).eventually (Ioi_mem_nhds (hη₀.trans_le (hs o)))
    filter_upwards [hnearLeg,hnearT,hnearR,hnearS] with y hy ht' hρ' hs'
    intro M hM hp' _
    have hmr : originalMass (J y) = M := original_mass_rest hp'
    have htr : M/c.mass ≤ 1 := by simpa only [originalTime, hmr] using ht'.le
    have hnr : ‖originalAxis (.inl 0) (J y)‖ = 1 := norm_unitDirection_eq_one (hy (.inl 0))
    have hlr : ‖originalAxis (.inr a) (J y)‖ = 1 := norm_unitDirection_eq_one (hy (.inr a))
    have hvr : ‖originalTurn a (J y)‖ = 1 := norm_unitDirection_eq_one
      (recoil_raw_ne_zero (original_recoil_mem_of_pos (hmr.symm ▸ hM) (hy (.inr (a+1))) hρ'.le))
    unfold originalWeightedBody
    rw [original_body_rest A c hA a i j hM hp' (hy (.inr (a+1))) htr hnr hvr hlr hs',
      original_hard_rest hM hp' a (hy (.inr (a+1)))]
  · exact ((original_comp_norm (hB.differentiableAt (by norm_num))
      (hJ.differentiableAt (by norm_num)) hDer hDJ).trans_eq (mul_one _)).trans hle

end QG.Scalar.Scattering
