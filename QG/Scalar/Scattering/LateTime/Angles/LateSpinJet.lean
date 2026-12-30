import QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpinCoefficients
import QG.Scalar.Scattering.Radial.RadialHardChart
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform first jets of the exact fixed-total spin coefficient away from soft legs. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass
open private norm_screenMap_apply_le_one norm_componentTransport_le_one
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpinCoefficients

private abbrev LateSpinPoint := Four × Space3
private abbrev LateSpinLifted := LateSpinPoint × (ℝ × ℝ)

private def lateSpinMassSq (P : Four) : ℝ := P.1^2 - ‖P.2‖^2

private theorem lateSpinMassSq_smooth : ContDiff ℝ 1 lateSpinMassSq :=
  (contDiff_fst.pow 2).sub (contDiff_snd.norm_sq ℝ)

private theorem lateSpin_mass_eq (P : Four) : invariantMass P = Real.sqrt (lateSpinMassSq P) := by
  unfold invariantMass lateSpinMassSq minkowski
  rw [real_inner_self_eq_norm_sq]
  congr 1
  ring

private def lateSpinLift (z : LateSpinPoint) : LateSpinLifted :=
  (z, (‖z.2‖, invariantMass z.1))

private def lateSpinEnergy (z : LateSpinLifted) : ℝ := z.1.1.1 + z.2.2

private def lateSpinDoppler (z : LateSpinLifted) : ℝ :=
  z.1.1.1 * z.2.1 + ⟪z.1.1.2, z.1.2⟫_ℝ

private def lateSpinAxis (a : Axis) (z : LateSpinLifted) : Space3 :=
  (z.2.1^2) • axis a - z.1.2 a • z.1.2

private def lateSpinNum (a b : Axis) (z : LateSpinLifted) : ℝ :=
  ((lateSpinEnergy z * lateSpinDoppler z) • lateSpinAxis a z -
    ⟪z.1.1.2, lateSpinAxis a z⟫_ℝ • (lateSpinEnergy z • z.1.2 + z.2.1 • z.1.1.2)) b

private def lateSpinDen (z : LateSpinLifted) : ℝ :=
  z.2.1^2 * lateSpinEnergy z * lateSpinDoppler z

private theorem lateSpinEnergy_smooth : ContDiff ℝ 1 lateSpinEnergy := by unfold lateSpinEnergy; fun_prop

private theorem lateSpinDoppler_smooth : ContDiff ℝ 1 lateSpinDoppler := by
  unfold lateSpinDoppler
  have hv : ContDiff ℝ 1 (fun z : LateSpinLifted => z.1.1.2) := by fun_prop
  have hk : ContDiff ℝ 1 (fun z : LateSpinLifted => z.1.2) := by fun_prop
  exact (by fun_prop : ContDiff ℝ 1 (fun z : LateSpinLifted => z.1.1.1 * z.2.1)).add (hv.inner ℝ hk)

private theorem lateSpinNum_smooth (a b : Axis) : ContDiff ℝ 1 (lateSpinNum a b) := by
  have hv : ContDiff ℝ 1 (fun z : LateSpinLifted => z.1.1.2) := by fun_prop
  have hk : ContDiff ℝ 1 (fun z : LateSpinLifted => z.1.2) := by fun_prop
  have hr : ContDiff ℝ 1 (fun z : LateSpinLifted => z.2.1) := by fun_prop
  have hu : ContDiff ℝ 1 (lateSpinAxis a) := by unfold lateSpinAxis; fun_prop
  have h := ((lateSpinEnergy_smooth.mul lateSpinDoppler_smooth).smul hu).sub
    ((hv.inner ℝ hu).smul ((lateSpinEnergy_smooth.smul hk).add (hr.smul hv)))
  exact (contDiff_piLp_apply (p := (2 : ENNReal)) (i := b)).comp h

private theorem lateSpinDen_smooth : ContDiff ℝ 1 lateSpinDen := by
  exact ((by fun_prop : ContDiff ℝ 1 (fun z : LateSpinLifted => z.2.1^2)).mul
    lateSpinEnergy_smooth).mul lateSpinDoppler_smooth

private theorem lateSpinDoppler_lower (P : Four) (k : Space3) :
    (P.1 - ‖P.2‖) * ‖k‖ ≤ lateSpinDoppler (lateSpinLift (P,k)) := by
  change (P.1 - ‖P.2‖) * ‖k‖ ≤ P.1 * ‖k‖ + ⟪P.2,k⟫_ℝ
  linarith only [neg_le_of_abs_le (abs_real_inner_le_norm P.2 k)]

private theorem lateSpinDen_pos {P : Four} {k : Space3} (hP : ‖P.2‖ < P.1) (hk : k ≠ 0) :
    0 < lateSpinDen (lateSpinLift (P,k)) := by
  have hm := invariantMass_pos_of_future P hP
  have hE := (norm_nonneg _).trans_lt hP
  have hd := (mul_pos (sub_pos.mpr hP) (norm_pos_iff.mpr hk)).trans_le (lateSpinDoppler_lower P k)
  exact mul_pos (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hk)) (add_pos hE hm)) hd

private theorem lateSpin_screen_eq {P : Four} {k : Space3} (hP : ‖P.2‖ < P.1) (hk : k ≠ 0)
    (a b : Axis) : screenTransport (boostTo P) k a b =
      lateSpinNum a b (lateSpinLift (P,k)) / lateSpinDen (lateSpinLift (P,k)) := by
  have hm := invariantMass_pos_of_future P hP
  have hE := (norm_nonneg _).trans_lt hP
  have hd : 0 < P.1 * ‖k‖ + ⟪P.2,k⟫_ℝ :=
    (mul_pos (sub_pos.mpr hP) (norm_pos_iff.mpr hk)).trans_le (lateSpinDoppler_lower P k)
  have hEm := add_pos hE hm
  simp only [screenTransport, boostTo, nullVec, lateSpinNum, lateSpinDen, lateSpinAxis,
    lateSpinEnergy, lateSpinDoppler, lateSpinLift, mul_zero, zero_add, PiLp.sub_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_sub_right, real_inner_smul_right]
  have hd' : ‖k‖ * P.1 + ⟪P.2,k⟫_ℝ ≠ 0 := by rw [mul_comm]; exact hd.ne'
  field_simp [hm.ne', hEm.ne', hd.ne', hd', norm_ne_zero_iff.mpr hk]
  ring

private theorem lateSpin_screen_eventuallyEq {P : Four} {k : Space3}
    (hP : ‖P.2‖ < P.1) (hk : k ≠ 0) (a b : Axis) :
    (fun z : LateSpinPoint => screenTransport (boostTo z.1) z.2 a b) =ᶠ[𝓝 (P,k)]
      fun z => lateSpinNum a b (lateSpinLift z) / lateSpinDen (lateSpinLift z) := by
  have hO : IsOpen {z : LateSpinPoint | ‖z.1.2‖ < z.1.1} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have hZ : IsOpen {z : LateSpinPoint | z.2 ≠ 0} :=
    (isClosed_eq continuous_snd continuous_const).isOpen_compl
  filter_upwards [hO.mem_nhds hP, hZ.mem_nhds hk] with z hz hz'
  exact lateSpin_screen_eq hz hz' a b

private theorem lateSpin_mass_smoothAt {P : Four} (hP : ‖P.2‖ < P.1) :
    ContDiffAt ℝ 1 invariantMass P := by
  rw [show invariantMass = (fun P => Real.sqrt (lateSpinMassSq P)) from funext lateSpin_mass_eq]
  have h : 0 < lateSpinMassSq P := by
    rw [lateSpinMassSq, ← invariantMass_sq_of_future P hP]
    exact sq_pos_of_pos (invariantMass_pos_of_future P hP)
  exact lateSpinMassSq_smooth.contDiffAt.sqrt h.ne'

private theorem lateSpin_lift_smoothAt {P : Four} {k : Space3} (hP : ‖P.2‖ < P.1) (hk : k ≠ 0) :
    ContDiffAt ℝ 1 lateSpinLift (P,k) := by
  have hm : ContDiffAt ℝ 1 (invariantMass ∘ (Prod.fst : LateSpinPoint → Four)) (P,k) :=
    (lateSpin_mass_smoothAt hP).comp (P,k) contDiffAt_fst
  exact contDiffAt_id.prodMk ((contDiffAt_snd.norm ℝ hk).prodMk hm)

private theorem lateSpin_screen_smoothAt {P : Four} {k : Space3} (hP : ‖P.2‖ < P.1) (hk : k ≠ 0)
    (a b : Axis) : ContDiffAt ℝ 1 (fun z : LateSpinPoint => screenTransport (boostTo z.1) z.2 a b) (P,k) := by
  have hl := lateSpin_lift_smoothAt hP hk
  exact (((lateSpinNum_smooth a b).contDiffAt.comp (P,k) hl).div
    (lateSpinDen_smooth.contDiffAt.comp (P,k) hl) (lateSpinDen_pos hP hk).ne').congr_of_eventuallyEq
      (lateSpin_screen_eventuallyEq hP hk a b)

private theorem lateSpin_compact_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) :
    ∃ A ≥ (0 : ℝ), ∀ z, ‖z‖ ≤ 1 → ‖f z‖ ≤ A ∧ ‖fderiv ℝ f z‖ ≤ A := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    (hf.continuous.continuousOn.prodMk (hf.continuous_fderiv (by norm_num)).continuousOn)
  refine ⟨max 1 B, zero_le_one.trans (le_max_left _ _), fun z hz => ?_⟩
  have hb := (hB z (by simpa [Metric.mem_closedBall] using hz)).trans (le_max_right 1 B)
  exact ⟨(norm_fst_le (f z, fderiv ℝ f z)).trans hb, (norm_snd_le (f z, fderiv ℝ f z)).trans hb⟩

private theorem lateSpin_total_unit {P : Four} (hP : ‖P.2‖ < P.1) (hE : P.1 ≤ 1) : ‖P‖ ≤ 1 := by
  rw [Prod.norm_def, Real.norm_of_nonneg ((norm_nonneg _).trans hP.le)]
  exact max_le hE (hP.le.trans hE)

private theorem lateSpin_mass_unit {P : Four} (hP : ‖P.2‖ < P.1) (hE : P.1 ≤ 1) :
    invariantMass P ≤ 1 := by
  apply (sq_le_sq₀ (invariantMass_pos_of_future _ hP).le zero_le_one).mp
  rw [invariantMass_sq_of_future P hP]
  exact (sub_le_self _ (sq_nonneg _)).trans (pow_le_pow_left₀ ((norm_nonneg _).trans hP.le) hE _)

private theorem lateSpin_lift_unit {P : Four} {k : Space3} (hP : ‖P.2‖ < P.1)
    (hE : P.1 ≤ 1) (hk : ‖k‖ ≤ 1) : ‖lateSpinLift (P,k)‖ ≤ 1 := by
  simp only [lateSpinLift, Prod.norm_def, Real.norm_of_nonneg (norm_nonneg k),
    Real.norm_of_nonneg (invariantMass_pos_of_future P hP).le]
  change max ‖(P,k)‖ (max ‖k‖ (invariantMass P)) ≤ 1
  exact max_le (max_le (lateSpin_total_unit hP hE) hk) (max_le hk (lateSpin_mass_unit hP hE))

private theorem lateSpin_lift_jet : ∃ A ≥ (1 : ℝ), ∀ {δ : ℝ}, δ ∈ Ioc (0 : ℝ) 1 →
    ∀ {P : Four} {k : Space3}, ‖P.2‖ < P.1 → P.1 ≤ 1 → δ ≤ invariantMass P → k ≠ 0 →
    ‖fderiv ℝ lateSpinLift (P,k)‖ ≤ A / δ := by
  obtain ⟨B, hB, hb⟩ := lateSpin_compact_jet lateSpinMassSq_smooth
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  intro δ hδ P k hP hE hδm hk
  let z : LateSpinPoint := (P,k)
  let A := max 1 B
  have hA : 1 ≤ A := le_max_left _ _
  have hOne : 1 ≤ A/δ := (le_div_iff₀ hδ.1).mpr (by linarith [hδ.2, hA])
  let D := (fderiv ℝ lateSpinMassSq P).comp (ContinuousLinearMap.fst ℝ Four Space3)
  have hDs : HasFDerivAt (lateSpinMassSq ∘ (ContinuousLinearMap.fst ℝ Four Space3)) D z := by
    have hs := (lateSpinMassSq_smooth.differentiable (by norm_num) P).hasFDerivAt
    exact hs.comp z (ContinuousLinearMap.fst ℝ Four Space3).hasFDerivAt
  have hm : 0 < invariantMass P := invariantMass_pos_of_future P hP
  have hmSq : 0 < lateSpinMassSq P := by
    rw [lateSpinMassSq, ← invariantMass_sq_of_future P hP]
    exact sq_pos_of_pos hm
  have hDm : HasFDerivAt (fun z : LateSpinPoint => invariantMass z.1)
      ((1 / (2 * invariantMass P)) • D) z := by
    simpa only [Function.comp_apply, ContinuousLinearMap.coe_fst', z, lateSpin_mass_eq]
      using hDs.sqrt hmSq.ne'
  let N := fderiv ℝ (fun z : LateSpinPoint => ‖z.2‖) z
  have hDn : HasFDerivAt (fun z : LateSpinPoint => ‖z.2‖) N z :=
    (contDiffAt_snd.norm ℝ (n := 1) hk).differentiableAt (by norm_num) |>.hasFDerivAt
  have hN : ‖N‖ ≤ 1 := by
    have hl : LipschitzWith 1 (fun z : LateSpinPoint => ‖z.2‖) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
      exact (abs_norm_sub_norm_le _ _).trans (norm_snd_le (x-y))
    simpa only [NNReal.coe_one] using norm_fderiv_le_of_lipschitz ℝ (x₀ := z) hl
  have hDmBound : ‖(1 / (2 * invariantMass P) : ℝ) • D‖ ≤ A/δ := by
    have hD : ‖D‖ ≤ A := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ Four Space3)).trans
        ((hb P (lateSpin_total_unit hP hE)).2.trans (le_max_right _ _)))
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (1 / (2 * invariantMass P)) * A := mul_le_mul_of_nonneg_left hD (by positivity)
      _ = A / (2 * invariantMass P) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (zero_le_one.trans hA) hδ.1 (by linarith)
  have hd : HasFDerivAt lateSpinLift
      ((ContinuousLinearMap.id ℝ LateSpinPoint).prod (N.prod ((1 / (2 * invariantMass P)) • D))) z :=
    (hasFDerivAt_id z).prodMk (hDn.prodMk hDm)
  change ‖fderiv ℝ lateSpinLift z‖ ≤ _
  rw [hd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, Prod.norm_def]
  change max ‖v‖ (max ‖N v‖ ‖(((1 / (2 * invariantMass P) : ℝ) • D) v)‖) ≤ _
  exact max_le (le_mul_of_one_le_left (norm_nonneg _) hOne) (max_le
    ((N.le_opNorm v).trans (mul_le_mul_of_nonneg_right (hN.trans hOne) (norm_nonneg _)))
    ((ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hDmBound (norm_nonneg _))))

private theorem lateSpin_den_floor {δ : ℝ} (hδ : 0 < δ) {P : Four} {k : Space3}
    (hP : ‖P.2‖ < P.1) (hE : P.1 ≤ 1) (hm : δ ≤ invariantMass P) (hk : δ ≤ ‖k‖) :
    δ^6 / 2 ≤ lateSpinDen (lateSpinLift (P,k)) := by
  have hGap : δ^2 / 2 ≤ P.1 - ‖P.2‖ := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      δ^2 ≤ invariantMass P^2 := pow_le_pow_left₀ hδ.le hm _
      _ = (P.1 - ‖P.2‖) * (P.1 + ‖P.2‖) := by rw [invariantMass_sq_of_future P hP]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hP.le]) (sub_nonneg.mpr hP.le)
  have hd : δ^3 / 2 ≤ lateSpinDoppler (lateSpinLift (P,k)) := by
    calc
      _ = (δ^2 / 2) * δ := by ring
      _ ≤ _ := (mul_le_mul hGap hk hδ.le (sub_nonneg.mpr hP.le)).trans (lateSpinDoppler_lower P k)
  have he : δ ≤ P.1 + invariantMass P := by linarith [norm_nonneg P.2, hP.le]
  calc
    _ = δ^2 * δ * (δ^3 / 2) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul (pow_le_pow_left₀ hδ.le hk _) he hδ.le (sq_nonneg _))
      hd (div_nonneg (pow_nonneg hδ.le _) (by norm_num)) (mul_nonneg (sq_nonneg _) (hδ.le.trans he))

private theorem lateSpin_screen_jet (a b : Axis) : ∃ C ≥ (0 : ℝ), ∀ {δ : ℝ}, δ ∈ Ioc (0 : ℝ) 1 →
    ∀ {P : Four} {k : Space3}, ‖P.2‖ < P.1 → P.1 ≤ 1 → δ ≤ invariantMass P → ‖k‖ ∈ Icc δ 1 →
    ‖fderiv ℝ (fun z : LateSpinPoint => screenTransport (boostTo z.1) z.2 a b) (P,k)‖ ≤ C / δ^7 := by
  obtain ⟨A, hA, hLift⟩ := lateSpin_lift_jet
  obtain ⟨B, hB, hNum⟩ := lateSpin_compact_jet (lateSpinNum_smooth a b)
  obtain ⟨D, hD, hDen⟩ := lateSpin_compact_jet lateSpinDen_smooth
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  refine ⟨2 * (B * A + D * A), by positivity, ?_⟩
  intro δ hδ P k hP hE hm hk
  have hkn : k ≠ 0 := norm_pos_iff.mp (hδ.1.trans_le hk.1)
  let z : LateSpinPoint := (P,k)
  let f (z : LateSpinPoint) := screenTransport (boostTo z.1) z.2 a b
  let N := lateSpinNum a b ∘ lateSpinLift
  let V := lateSpinDen ∘ lateSpinLift
  have hU := lateSpin_lift_unit hP hE hk.2
  have hF := lateSpin_screen_smoothAt hP hkn a b
  have hL := lateSpin_lift_smoothAt hP hkn
  have hNs := (lateSpinNum_smooth a b).contDiffAt.comp z hL
  have hVs := lateSpinDen_smooth.contDiffAt.comp z hL
  have hNz : ‖fderiv ℝ N z‖ ≤ B * (A/δ) := by
    rw [show fderiv ℝ N z = (fderiv ℝ (lateSpinNum a b) (lateSpinLift z)).comp
        (fderiv ℝ lateSpinLift z) from
      (((lateSpinNum_smooth a b).differentiable (by norm_num) (lateSpinLift z)).hasFDerivAt.comp z
        (hL.differentiableAt (by norm_num)).hasFDerivAt).fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hNum _ hU).2 (hLift hδ hP hE hm hkn) (norm_nonneg _) hB)
  have hVz : ‖fderiv ℝ V z‖ ≤ D * (A/δ) := by
    rw [show fderiv ℝ V z = (fderiv ℝ lateSpinDen (lateSpinLift z)).comp
        (fderiv ℝ lateSpinLift z) from
      ((lateSpinDen_smooth.differentiable (by norm_num) (lateSpinLift z)).hasFDerivAt.comp z
        (hL.differentiableAt (by norm_num)).hasFDerivAt).fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hDen _ hU).2 (hLift hδ hP hE hm hkn) (norm_nonneg _) hD)
  have hVpos : 0 < V z := lateSpinDen_pos hP hkn
  have hVnear : ∀ᶠ y in 𝓝 z, 0 < V y := hVs.continuousAt.eventually (Ioi_mem_nhds hVpos)
  have he : (fun y => f y * V y) =ᶠ[𝓝 z] N := by
    filter_upwards [lateSpin_screen_eventuallyEq hP hkn a b, hVnear] with y hy hVy
    change f y = N y / V y at hy
    rw [hy, div_mul_cancel₀ _ hVy.ne']
  have he' := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_mul (hF.differentiableAt (by norm_num)) (hVs.differentiableAt (by norm_num))] at he'
  have hf' : V z • fderiv ℝ f z = fderiv ℝ N z - f z • fderiv ℝ V z :=
    eq_sub_iff_add_eq.mpr ((add_comm _ _).trans he')
  have hfval : ‖f z‖ ≤ 1 := norm_screenMap_apply_le_one (pairBoost P hP) hkn a b
  have hb : V z * ‖fderiv ℝ f z‖ ≤ (B * A + D * A)/δ := by
    calc
      _ = ‖V z • fderiv ℝ f z‖ := by rw [norm_smul, Real.norm_of_nonneg hVpos.le]
      _ ≤ ‖fderiv ℝ N z‖ + ‖f z‖ * ‖fderiv ℝ V z‖ := by
        rw [hf', ← norm_smul (f z)]
        exact norm_sub_le _ _
      _ ≤ B * (A/δ) + D * (A/δ) := add_le_add hNz
        ((mul_le_of_le_one_left (norm_nonneg _) hfval).trans hVz)
      _ = _ := by ring
  change ‖fderiv ℝ f z‖ ≤ _
  calc
    _ ≤ ((B * A + D * A)/δ) / V z := (le_div_iff₀ hVpos).mpr (by simpa only [mul_comm] using hb)
    _ ≤ ((B * A + D * A)/δ) / (δ^6/2) :=
      div_le_div_of_nonneg_left (div_nonneg (by positivity) hδ.1.le)
        (div_pos (pow_pos hδ.1 _) (by norm_num)) (lateSpin_den_floor hδ.1 hP hE hm hk.1)
    _ = _ := by field_simp [hδ.1.ne']

private def lateSpinLeg {n : ℕ} (l : Fin n) : (Four × Shell n) →L[ℝ] LateSpinPoint :=
  (ContinuousLinearMap.fst ℝ Four (Shell n)).prod
    ((ContinuousLinearMap.proj l).comp (ContinuousLinearMap.snd ℝ Four (Shell n)))

private theorem lateSpinLeg_norm {n : ℕ} (l : Fin n) : ‖lateSpinLeg l‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [one_mul]
  change max ‖z.1‖ ‖z.2 l‖ ≤ ‖z‖
  exact max_le (norm_fst_le z) ((norm_le_pi_norm z.2 l).trans (norm_snd_le z))

private theorem lateSpin_component_smoothAt {P : Four} {k : Space3} (hP : ‖P.2‖ < P.1)
    (hk : k ≠ 0) (i j : Component) :
    ContDiffAt ℝ 1 (fun z : LateSpinPoint => componentTransport (boostTo z.1) z.2 i j) (P,k) := by
  rcases i with ⟨a,b⟩ | u <;> rcases j with ⟨d,e⟩ | v
  · exact Complex.ofRealCLM.contDiff.contDiffAt.comp (P,k)
      ((lateSpin_screen_smoothAt hP hk a d).mul (lateSpin_screen_smoothAt hP hk b e))
  all_goals exact contDiffAt_const

/-- The ambient spin coefficient is smooth at any timelike total and nonzero legs. -/
theorem contDiffAt_fixedTotalSpinCoeff {n : ℕ} {P : Four} {q : Shell n}
    (hP : ‖P.2‖ < P.1) (hq : ∀ l, q l ≠ 0) (i j : Spins n) :
    ContDiffAt ℝ 1 (fun z : Four × Shell n => fixedTotalSpinCoeff z.1 z.2 i j) (P,q) := by
  unfold fixedTotalSpinCoeff
  apply contDiffAt_prod
  intro l _
  exact (lateSpin_component_smoothAt hP (hq l) (i l) (j l)).comp (P,q) (lateSpinLeg l).contDiff.contDiffAt

private theorem lateSpin_component_jet {P : Four} {k : Space3} (hP : ‖P.2‖ < P.1)
    (hk : k ≠ 0) {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ a b : Axis, ‖fderiv ℝ
      (fun z : LateSpinPoint => screenTransport (boostTo z.1) z.2 a b) (P,k)‖ ≤ A)
    (i j : Component) :
    ‖fderiv ℝ (fun z : LateSpinPoint => componentTransport (boostTo z.1) z.2 i j) (P,k)‖ ≤ 2 * A := by
  rcases i with ⟨a,b⟩ | u <;> rcases j with ⟨d,e⟩ | v
  · let z : LateSpinPoint := (P,k)
    let f (y : LateSpinPoint) := screenTransport (boostTo y.1) y.2 a d
    let g (y : LateSpinPoint) := screenTransport (boostTo y.1) y.2 b e
    have hf : DifferentiableAt ℝ f z := (lateSpin_screen_smoothAt hP hk a d).differentiableAt (by norm_num)
    have hg : DifferentiableAt ℝ g z := (lateSpin_screen_smoothAt hP hk b e).differentiableAt (by norm_num)
    have hf₀ : ‖f z‖ ≤ 1 := norm_screenMap_apply_le_one (pairBoost P hP) hk a d
    have hg₀ : ‖g z‖ ≤ 1 := norm_screenMap_apply_le_one (pairBoost P hP) hk b e
    have hR : ‖Complex.ofRealCLM‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro t
      simp only [one_mul, Complex.ofRealCLM_apply, Complex.norm_real, le_rfl]
    change ‖fderiv ℝ (fun y => ((f y * g y : ℝ) : ℂ)) z‖ ≤ _
    have hderiv : fderiv ℝ (fun y => ((f y * g y : ℝ) : ℂ)) z =
        Complex.ofRealCLM.comp (fderiv ℝ (fun y => f y * g y) z) :=
      (Complex.ofRealCLM.hasFDerivAt.comp z (hf.mul hg).hasFDerivAt).fderiv
    rw [hderiv]
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    refine (mul_le_of_le_one_left (norm_nonneg _) hR).trans ?_
    rw [fderiv_fun_mul hf hg]
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul]
    have hd := (mul_le_of_le_one_left (norm_nonneg _) hf₀).trans (hbound b e)
    have he := (mul_le_of_le_one_left (norm_nonneg _) hg₀).trans (hbound a d)
    linarith only [hd,he]
  all_goals simpa [componentTransport] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA

/-- The first jet of each fixed-total spin coefficient costs a uniform inverse power
of the smaller of the leg norms and the invariant total mass. -/
theorem late_spin_jet (n : ℕ) : ∃ b : ℕ, ∃ C ≥ (0 : ℝ),
    ∀ {δ : ℝ}, δ ∈ Ioc (0 : ℝ) 1 → ∀ {P : Four} {q : Shell n},
      ‖P.2‖ < P.1 → P.1 ≤ 1 → δ ≤ invariantMass P → (∀ j, ‖q j‖ ∈ Icc δ 1) →
      ∀ i j : Spins n, ContDiffAt ℝ 1 (fun z : Four × Shell n => fixedTotalSpinCoeff z.1 z.2 i j) (P,q) ∧
        ‖fderiv ℝ (fun z : Four × Shell n => fixedTotalSpinCoeff z.1 z.2 i j) (P,q)‖ ≤ C/δ^b := by
  choose C hC hEst using fun e : Axis × Axis => lateSpin_screen_jet e.1 e.2
  let A := ∑ e : Axis × Axis, C e
  have hA : 0 ≤ A := Finset.sum_nonneg fun e _ => hC e
  have hCA (a b : Axis) : C (a,b) ≤ A := Finset.single_le_sum (fun e _ => hC e) (Finset.mem_univ (a,b))
  refine ⟨7, (n : ℝ) * (2 * A), by positivity, ?_⟩
  intro δ hδ P q hP hE hm hq i j
  have hq₀ (l : Fin n) : q l ≠ 0 := norm_pos_iff.mp (hδ.1.trans_le (hq l).1)
  refine ⟨contDiffAt_fixedTotalSpinCoeff hP hq₀ i j, ?_⟩
  let z : Four × Shell n := (P,q)
  let g (l : Fin n) (z : Four × Shell n) := componentTransport (boostTo z.1) (z.2 l) (i l) (j l)
  have hgv (l : Fin n) : ‖g l z‖ ≤ 1 :=
    norm_componentTransport_le_one (pairBoost P hP) (hq₀ l) (i l) (j l)
  have hg (l : Fin n) : DifferentiableAt ℝ (g l) z := by
    let s (y : LateSpinPoint) := componentTransport (boostTo y.1) y.2 (i l) (j l)
    change DifferentiableAt ℝ (s ∘ (lateSpinLeg l)) z
    have hs : ContDiffAt ℝ 1 s (P,q l) := lateSpin_component_smoothAt hP (hq₀ l) (i l) (j l)
    exact (hs.comp z (lateSpinLeg l).contDiff.contDiffAt).differentiableAt (by norm_num)
  have hgd (l : Fin n) : ‖fderiv ℝ (g l) z‖ ≤ 2 * (A/δ^7) := by
    let s (y : LateSpinPoint) := componentTransport (boostTo y.1) y.2 (i l) (j l)
    let L := lateSpinLeg l
    have hs : DifferentiableAt ℝ s (P,q l) :=
      (lateSpin_component_smoothAt hP (hq₀ l) (i l) (j l)).differentiableAt (by norm_num)
    have hL : L z = (P,q l) := rfl
    have hs' : HasFDerivAt s (fderiv ℝ s (L z)) (L z) := by
      rw [hL]
      exact hs.hasFDerivAt
    have hd : fderiv ℝ (g l) z = (fderiv ℝ s (P,q l)).comp L := by
      change fderiv ℝ (s ∘ ⇑L) z = (fderiv ℝ s (P,q l)).comp L
      rw [← hL]
      exact (hs'.comp z L.hasFDerivAt).fderiv
    rw [hd]
    refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (lateSpinLeg_norm l))).trans ?_
    refine lateSpin_component_jet hP (hq₀ l) (div_nonneg hA (pow_nonneg hδ.1.le _)) (fun a b => ?_) (i l) (j l)
    exact (hEst (a,b) hδ hP hE hm (hq l)).trans
      (div_le_div_of_nonneg_right (hCA a b) (pow_nonneg hδ.1.le _))
  change ‖fderiv ℝ (fun y => ∏ l, g l y) z‖ ≤ _
  rw [fderiv_finsetProd (fun l _ => hg l)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _l : Fin n, 2 * (A/δ^7) := Finset.sum_le_sum fun l _ => by
      rw [norm_smul, norm_prod]
      have hp : (∏ j ∈ Finset.univ.erase l, ‖g j z‖) ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hgv j)
      exact (mul_le_of_le_one_left (norm_nonneg _) hp).trans (hgd l)
    _ = _ := by simp [nsmul_eq_mul]; ring

end QG.Scalar.Scattering
