import QG.Scalar.Geometry.Radial.Mesh.RadialMeshWindowProfile
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshAngularMoments

/-! First product-basis moment of an actual translated normalized log window. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff ComplexConjugate InnerProductSpace ENNReal Topology
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Scalar.Laboratory
open private radialMeshRadius_deriv from QG.Scalar.Geometry.Radial.Mesh.RadialMeshLogChart

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 700000

local instance windowMomentFiniteSolid : IsFiniteMeasure solid :=
  inferInstanceAs (IsFiniteMeasure (volume : Measure Space3).toSphere)

local instance windowMomentPositivePeriod : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩

private theorem radialMeshLp_norm_of_bound {F : Angle × AddCircle (2 : ℝ) → ℂ}
    (hF : MemLp F 2 (radialMeshMeasure 2)) {B : ℝ} (hB : ∀ p, ‖F p‖ ≤ B) :
    ‖hF.toLp F‖ ≤ B * ‖(memLp_const (p := 2) (1 : ℂ) (μ := radialMeshMeasure 2)).toLp
      (fun _ => (1 : ℂ))‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hF.coeFn_toLp,
    (memLp_const (p := 2) (1 : ℂ) (μ := radialMeshMeasure 2)).coeFn_toLp] with p hs ht
  rw [hs, ht, norm_one, mul_one]
  exact hB p

private theorem liftIoc_radialMeshLift (a : ℝ) (f : ℝ → ℂ) (t : AddCircle (2 : ℝ)) :
    AddCircle.liftIoc 2 a f t = f (radialMeshLift 2 a t) := by
  let u := radialMeshLift 2 a t
  have hu : u ∈ Ioc a (a + 2) := radialMeshLift_mem 2 a t
  have hEq : (u : AddCircle (2 : ℝ)) = t := (AddCircle.measurableEquivIoc 2 a).symm_apply_apply t
  rw [← hEq, AddCircle.liftIoc_coe_apply hu, radialMeshLift_coe hu]

/-- Translation inserts the standard plane phase at the chart radius. -/
def radialMeshPlacedProfile (a : Space3) (x : Angle) (u : ℝ) : ℂ :=
  cis (-⟪a, x.val⟫_ℝ * radialMeshRadius u)

private theorem radialMeshPlacedProfile_deriv (a : Space3) (x : Angle) (u : ℝ) :
    HasDerivAt (radialMeshPlacedProfile a x)
      (radialMeshPlacedProfile a x u *
        (Complex.I * ((-⟪a, x.val⟫_ℝ * (Real.log 2 * radialMeshRadius u) : ℝ) : ℂ))) u := by
  unfold radialMeshPlacedProfile cis
  exact (((radialMeshRadius_deriv u).const_mul (-⟪a, x.val⟫_ℝ)).ofReal_comp.const_mul Complex.I).cexp

/-- Product chart obtained by periodizing the normalized placed window. -/
def radialMeshPlacedWindow (m : ℤ) (L : ℝ) (F : ℝ → ℂ) (a : Space3)
    (p : Angle × AddCircle (2 : ℝ)) : ℂ :=
  let u := radialMeshLift 2 ((m : ℝ) / 2 - 1) p.2
  radialMeshNormalizedProfile m L F u * radialMeshPlacedProfile a p.1 u

theorem radialMeshPlacedWindow_firstMoment {L C D : ℝ} (hL : 0 < L) (hC : 0 ≤ C) (hD : 0 ≤ D)
    {F : ℝ → ℂ}
    (hF : ∀ r > 0, ContDiffAt ℝ 1 F r ∧ ‖F r‖ ≤ C ∧ ‖r • deriv F r‖ ≤ C)
    (hχ : ∀ m x, |deriv (logMeshWindow m) x| ≤ D)
    (m : ℤ) (a : Space3) {S : ℝ} (hS : 1 ≤ S)
    (hScale : logMeshWindowRadius m * ‖a‖ ≤ S) :
    ∃ (hP : MemLp (radialMeshPlacedWindow m L F a) 2 (radialMeshMeasure 2)),
      let w (i : RadialMeshIndex) :=
        (logAngularOrder Prod.fst (fun q : RadialMeshIndex => q.2.1) i : ℝ)^2 *
          ‖(radialMeshProductBasis 2).repr (hP.toLp _) i‖ ^ 2
      Summable w ∧ ∑' i, w i ≤
        ((2 / (2 * Real.pi))^2 * (D + 3 * Real.log 2)^2 + 16) *
          (C * logMeshWindowRadius m * S^2 *
            ‖(memLp_const (p := 2) (1 : ℂ) (μ := radialMeshMeasure 2)).toLp
              (fun _ => (1 : ℂ))‖)^2 := by
  let left := (m : ℝ) / 2 - 1
  let U := logMeshWindowRadius m
  let W := radialMeshNormalizedProfile m L F
  let P := radialMeshPlacedProfile a
  let f (x : Angle) (u : ℝ) := W u * P x u
  let g (x : Angle) (u : ℝ) := deriv W u * P x u + W u *
    (P x u * (Complex.I * ((-⟪a, x.val⟫_ℝ * (Real.log 2 * radialMeshRadius u) : ℝ) : ℂ)))
  let A (x : Angle) (u : ℝ) :=
    W u * radialMeshAngularPhase ((-radialMeshRadius u) • a) x.val
  let G (p : Angle × AddCircle (2 : ℝ)) := g p.1 (radialMeshLift 2 left p.2)
  let H (p : Angle × AddCircle (2 : ℝ)) := A p.1 (radialMeshLift 2 left p.2)
  have hU : 0 < U := logMeshWindowRadius_pos m
  have hS₀ : 0 ≤ S := zero_le_one.trans hS
  have hSS : S ≤ S^2 := by nlinarith only [mul_nonneg hS₀ (sub_nonneg.mpr hS)]
  have hLog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hW := radialMeshNormalizedProfile_contDiff hL (fun r hr => (hF r hr).1) m
  have hDCont : Continuous (deriv W) := hW.continuous_deriv le_rfl
  have hRCont : Continuous radialMeshRadius := by unfold radialMeshRadius; fun_prop
  have hR₂ : Continuous (fun z : Angle × ℝ => radialMeshRadius z.2) := hRCont.comp continuous_snd
  have hVal : Continuous (fun z : Angle × ℝ => z.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hInner : Continuous (fun z : Angle × ℝ => -⟪a, z.1.val⟫_ℝ) :=
    (continuous_const.inner hVal).neg
  have hPCont : Continuous (fun z : Angle × ℝ => P z.1 z.2) :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (hInner.mul hR₂)))
  have hFCont : Continuous (fun z : Angle × ℝ => f z.1 z.2) :=
    (hW.continuous.comp continuous_snd).mul hPCont
  have hGCont : Continuous (fun z : Angle × ℝ => g z.1 z.2) :=
    ((hDCont.comp continuous_snd).mul hPCont).add
      ((hW.continuous.comp continuous_snd).mul (hPCont.mul (continuous_const.mul
        (Complex.continuous_ofReal.comp (hInner.mul (continuous_const.mul hR₂))))))
  have hHCont : Continuous (fun z : Angle × ℝ => A z.1 z.2) := by
    have hMap : Continuous (fun z : Angle × ℝ => ((-radialMeshRadius z.2) • a, z.1.val)) :=
      (hR₂.neg.smul continuous_const).prodMk hVal
    have hPhase := radialMeshAngularPhase_continuous.comp hMap
    have hPhase' : Continuous (fun z : Angle × ℝ =>
        radialMeshAngularPhase ((-radialMeshRadius z.2) • a) z.1.val) := by
      simpa only [Function.comp_def] using hPhase
    have hW' : Continuous (fun z : Angle × ℝ => W z.2) := hW.continuous.comp continuous_snd
    exact hW'.mul hPhase'
  have hMeas : Measurable (fun z : Angle × AddCircle (2 : ℝ) =>
      (z.1, radialMeshLift 2 left z.2)) :=
    measurable_fst.prodMk ((radialMeshLift_measurable 2 left).comp measurable_snd)
  have hDiff (x : Angle) (u : ℝ) : HasDerivAt (f x) (g x u) u := by
    have h' := (hW.differentiable (by norm_num) u).hasDerivAt
    exact h'.fun_mul (radialMeshPlacedProfile_deriv a x u)
  let M := C * U * S^2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hPoint (x : Angle) (u : ℝ) :
      ‖f x u‖ ≤ M ∧ ‖g x u‖ ≤ (D + 3 * Real.log 2) * M ∧ ‖A x u‖ ≤ 4 * M := by
    by_cases hu : |u - (m : ℝ) / 2| ≤ 3 / 8
    · let R := radialMeshRadius u
      have hR : 0 < R := radialMeshRadius_pos u
      have hRU : R ≤ U := radialMeshRadius_le_windowRadius hu
      have hRS : R * ‖a‖ ≤ S :=
        (mul_le_mul_of_nonneg_right hRU (norm_nonneg a)).trans hScale
      have hx : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
      have hInner := abs_real_inner_le_norm a x.val
      rw [hx, mul_one] at hInner
      have hP : ‖P x u‖ = 1 := Complex.norm_exp_I_mul_ofReal _
      obtain ⟨hW₀, hW₁⟩ := radialMeshNormalizedProfile_bounds hD hF hχ hL m u
      have hW₀' : ‖W u‖ ≤ C * U := hW₀.trans (mul_le_mul_of_nonneg_left hRU hC)
      have hW₁' : ‖deriv W u‖ ≤ C * (D + 2*Real.log 2) * U := hW₁.trans
        (mul_le_mul_of_nonneg_left hRU (by positivity))
      refine ⟨?_, ?_, ?_⟩
      · change ‖W u * P x u‖ ≤ M
        rw [norm_mul, hP, mul_one]
        exact hW₀'.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hS))
      · refine (norm_add_le _ _).trans ?_
        rw [norm_mul (deriv W u), hP, mul_one, norm_mul (W u),
          norm_mul (P x u), hP, one_mul, norm_mul Complex.I, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
          abs_of_nonneg (mul_nonneg hLog hR.le)]
        have hq : |⟪a, x.val⟫_ℝ| * (Real.log 2 * R) ≤ Real.log 2 * S := by
          calc
            _ ≤ ‖a‖ * (Real.log 2 * R) :=
              mul_le_mul_of_nonneg_right hInner (mul_nonneg hLog hR.le)
            _ = Real.log 2 * (R * ‖a‖) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hRS hLog
        calc
          _ ≤ C * (D + 2*Real.log 2) * U + (C * U) * (Real.log 2 * S) :=
            add_le_add hW₁' (mul_le_mul hW₀' hq (by positivity) (by positivity))
          _ ≤ (D + 3*Real.log 2) * M := by
            have hb : 1 ≤ S^2 := one_le_pow₀ hS
            dsimp only [M]
            calc
              _ ≤ (C * (D + 2*Real.log 2) * U) * S^2 + (C * U) * (Real.log 2 * S^2) :=
                add_le_add (le_mul_of_one_le_right (by positivity) hb)
                  (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSS hLog) (by positivity))
              _ = _ := by ring
      · have hN : ‖(-R) • a‖ ≤ S := by
          rw [norm_smul, norm_neg, Real.norm_of_nonneg hR.le]
          exact hRS
        have hAng := radialMeshAngularPhase_norm_le ((-R) • a) x.val hx
        have hAng' : ‖radialMeshAngularPhase ((-R) • a) x.val‖ ≤ 4*S^2 := by
          refine hAng.trans ?_
          have hpow := pow_le_pow_left₀ (norm_nonneg ((-R) • a)) hN 2
          linarith
        change ‖W u * radialMeshAngularPhase ((-R) • a) x.val‖ ≤ _
        rw [norm_mul]
        exact (mul_le_mul hW₀' hAng' (norm_nonneg _) (by positivity)).trans_eq (by dsimp [M]; ring)
    · obtain ⟨hw, hd⟩ := radialMeshNormalizedProfile_off_support (L := L) (F := F) (lt_of_not_ge hu)
      change W u = 0 at hw
      change deriv W u = 0 at hd
      simp only [f, g, A, hw, hd, zero_mul, zero_add, norm_zero]
      exact ⟨hM, by positivity, by positivity⟩
  have hPm : MemLp (radialMeshPlacedWindow m L F a) 2 (radialMeshMeasure 2) :=
    MemLp.of_bound (hFCont.measurable.comp hMeas).aestronglyMeasurable M
      (.of_forall fun p => (hPoint p.1 (radialMeshLift 2 left p.2)).1)
  have hGm : MemLp G 2 (radialMeshMeasure 2) :=
    MemLp.of_bound (hGCont.measurable.comp hMeas).aestronglyMeasurable _ <|
      .of_forall fun p => (hPoint p.1 (radialMeshLift 2 left p.2)).2.1
  have hHm : MemLp H 2 (radialMeshMeasure 2) :=
    MemLp.of_bound (hHCont.measurable.comp hMeas).aestronglyMeasurable _ <|
      .of_forall fun p => (hPoint p.1 (radialMeshLift 2 left p.2)).2.2
  have hLog := radialMeshProduct_log_derivative hPm hGm left f g
    (fun _ => funext (liftIoc_radialMeshLift left _))
    (fun _ => funext (liftIoc_radialMeshLift left _))
    (fun x u _ => hDiff x u)
    (fun x => ((hGCont.comp (continuous_const.prodMk continuous_id) :
      Continuous (g x))).intervalIntegrable left (left+2))
    (fun x => by
      have hZero (u : ℝ) (hu : 3 / 8 < |u - (m : ℝ) / 2|) : f x u = 0 := by
        exact mul_eq_zero_of_left
          (radialMeshNormalizedProfile_off_support (L := L) (F := F) hu).1 _
      rw [hZero (left+2) (by dsimp [left]; rw [show (m : ℝ) / 2 - 1 + 2 - (m : ℝ) / 2 = 1 by ring]; norm_num),
        hZero left (by dsimp [left]; rw [show (m : ℝ) / 2 - 1 - (m : ℝ) / 2 = -1 by ring]; norm_num)])
  have hAng := radialMeshProduct_angular_derivative hPm hHm (fun t i => by
    let u := radialMeshLift 2 left t
    have h := radialMeshAngularPhase_coefficient ((-radialMeshRadius u) • a) (W u) i
    simpa only [H, A, radialMeshPlacedWindow, radialMeshPlacedProfile, left, P,
      real_inner_smul_left, neg_mul, mul_comm (radialMeshRadius u), u] using h)
  obtain ⟨hSum, hB⟩ := radialMeshProduct_joint_moment _ _ _ hLog
    (radialMeshProduct_angular_moment_le _ _ hAng)
  refine ⟨hPm, hSum, hB.trans ?_⟩
  have hbG := radialMeshLp_norm_of_bound hGm (fun p => (hPoint p.1 _).2.1)
  have hbH := radialMeshLp_norm_of_bound hHm (fun p => (hPoint p.1 _).2.2)
  calc
    _ ≤ (2 / (2 * Real.pi))^2 * (((D + 3*Real.log 2) * M) * _)^2 + ((4*M) * _)^2 :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hbG 2)
        (sq_nonneg _)) (pow_le_pow_left₀ (norm_nonneg _) hbH 2)
    _ = _ := by dsimp only [M, U]; ring

end QG.Scalar.Geometry
