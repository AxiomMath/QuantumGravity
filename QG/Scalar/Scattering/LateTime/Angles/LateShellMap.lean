import QG.Scalar.Scattering.LateTime.Angles.LateSpinJet
import QG.Scalar.Scattering.Collision.Occupation.MarkedPointwise

/-! Cartesian first derivatives of the exact shell and normalized rest-shape maps. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel Canonical.LogMass

open private lateSpinLift lateSpin_lift_unit lateSpin_lift_smoothAt lateSpin_lift_jet
  from QG.Scalar.Scattering.LateTime.Angles.LateSpinJet
open private boostTo_smul from QG.Scalar.Scattering.PhaseSpace.PairBoostScreen
open private shell_leg_norm_le_total from QG.Scalar.Scattering.Collision.Occupation.MarkedPointwise

private abbrev LegPoint := Four × Space3
private abbrev LiftedLeg := LegPoint × (ℝ × ℝ)

private def lateShellNumerator (z : LiftedLeg) : Space3 :=
  (z.2.2 * (z.1.1.1 + z.2.2)) • z.1.2 +
    ((z.1.1.1 + z.2.2) * z.2.1 + ⟪z.1.1.2, z.1.2⟫_ℝ) • z.1.1.2

private def lateShellDenominator (normalized : Bool) (z : LiftedLeg) : ℝ :=
  (if normalized then z.2.2 ^ 2 else 1) * (z.1.1.1 + z.2.2)

private def lateShellLeg (normalized : Bool) (z : LegPoint) : Space3 :=
  (lateShellDenominator normalized (lateSpinLift z))⁻¹ • lateShellNumerator (lateSpinLift z)

private theorem lateShellNumerator_smooth : ContDiff ℝ 1 lateShellNumerator := by
  have hk : ContDiff ℝ 1 (fun z : LiftedLeg => z.1.2) := by fun_prop
  have hv : ContDiff ℝ 1 (fun z : LiftedLeg => z.1.1.2) := by fun_prop
  have ha : ContDiff ℝ 1 (fun z : LiftedLeg => z.2.2 * (z.1.1.1 + z.2.2)) := by fun_prop
  have hb : ContDiff ℝ 1 (fun z : LiftedLeg => (z.1.1.1 + z.2.2) * z.2.1) := by fun_prop
  exact (ha.smul hk).add ((hb.add (hv.inner ℝ hk)).smul hv)

private theorem lateShellDenominator_smooth (normalized : Bool) :
    ContDiff ℝ 1 (lateShellDenominator normalized) := by
  cases normalized <;> unfold lateShellDenominator <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    fun_prop

private theorem lateShellDenominator_floor {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1)
    {P : Four} (hP : P ∈ futureCone) (hm : δ ≤ invariantMass P)
    (normalized : Bool) (k : Space3) :
    δ ^ 3 ≤ lateShellDenominator normalized (lateSpinLift (P, k)) := by
  have hE : 0 ≤ P.1 := ((norm_nonneg _).trans_lt hP).le
  have he : δ ≤ P.1 + invariantMass P := hm.trans (le_add_of_nonneg_left hE)
  cases normalized
  · change δ ^ 3 ≤ 1 * (P.1 + invariantMass P)
    rw [one_mul]
    exact (show δ ^ 3 ≤ δ by
      rw [pow_succ]
      exact mul_le_of_le_one_left hδ.1.le (pow_le_one₀ hδ.1.le hδ.2)).trans he
  · change δ ^ 3 ≤ invariantMass P ^ 2 * (P.1 + invariantMass P)
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ hδ.1.le hm 2) he hδ.1.le (sq_nonneg _)

private theorem lateShell_compact_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : LiftedLeg → E} (hf : ContDiff ℝ 1 f) :
    ∃ B ≥ (0 : ℝ), ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ B ∧ ‖fderiv ℝ f x‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : LiftedLeg) 1).exists_bound_of_continuousOn
    (hf.continuous.continuousOn.prodMk (hf.continuous_fderiv one_ne_zero).continuousOn)
  refine ⟨max 0 B, le_max_left _ _, fun x hx => ?_⟩
  have h := (hB x (by simpa [Metric.mem_closedBall] using hx)).trans (le_max_right 0 B)
  exact ⟨(norm_fst_le (f x, fderiv ℝ f x)).trans h, (norm_snd_le (f x, fderiv ℝ f x)).trans h⟩

set_option maxHeartbeats 900000 in
private theorem lateShellLeg_jet (normalized : Bool) :
    ∃ C ≥ (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ (P : Four) (k : Space3),
      P ∈ futureCone → P.1 ≤ 1 → δ ≤ invariantMass P → ‖k‖ ≤ 1 → k ≠ 0 →
        ContDiffAt ℝ 1 (lateShellLeg normalized) (P,k) ∧
        ‖fderiv ℝ (lateShellLeg normalized) (P,k)‖ ≤ C / δ ^ 7 := by
  obtain ⟨A, hA, hLift⟩ := lateSpin_lift_jet
  obtain ⟨B₁, hB₁, hNum⟩ := lateShell_compact_jet lateShellNumerator_smooth
  obtain ⟨B₂, hB₂, hDen⟩ := lateShell_compact_jet (lateShellDenominator_smooth normalized)
  let B := max B₁ B₂
  have hB : 0 ≤ B := hB₁.trans (le_max_left _ _)
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  refine ⟨A * B + A * B * B, by positivity, ?_⟩
  intro δ hδ P k hP hE hδm hk hk₀
  let z : LegPoint := (P,k)
  let N := lateShellNumerator ∘ lateSpinLift
  let D := lateShellDenominator normalized ∘ lateSpinLift
  let T := A * B / δ
  let ρ := (δ ^ 3)⁻¹
  have hT : 0 ≤ T := by dsimp [T]; positivity [hδ.1]
  have hρ : 1 ≤ ρ := (one_le_inv₀ (pow_pos hδ.1 3)).mpr (pow_le_one₀ hδ.1.le hδ.2)
  have hLs : ContDiffAt ℝ 1 lateSpinLift z := lateSpin_lift_smoothAt hP hk₀
  have hL := hLift (P := P) (k := k) hδ hP hE hδm hk₀
  have hU := lateSpin_lift_unit hP hE hk
  have hN : ContDiffAt ℝ 1 N z := lateShellNumerator_smooth.contDiffAt.comp z hLs
  have hD : ContDiffAt ℝ 1 D z := (lateShellDenominator_smooth normalized).contDiffAt.comp z hLs
  have hBound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : LiftedLeg → E) (hf : ContDiff ℝ 1 f)
      (hb : ‖fderiv ℝ f (lateSpinLift z)‖ ≤ B) :
      ‖fderiv ℝ (f ∘ lateSpinLift) z‖ ≤ T := by
    rw [((hf.differentiable one_ne_zero _).hasFDerivAt.comp z
      (hLs.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
    calc
      _ ≤ ‖fderiv ℝ f (lateSpinLift z)‖ * ‖fderiv ℝ lateSpinLift z‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ B * (A / δ) := mul_le_mul hb hL (norm_nonneg _) hB
      _ = T := by dsimp [T]; ring
  have hN₀ : ‖N z‖ ≤ B := (hNum _ hU).1.trans (le_max_left _ _)
  have hN₁ : ‖fderiv ℝ N z‖ ≤ T :=
    hBound lateShellNumerator lateShellNumerator_smooth ((hNum _ hU).2.trans (le_max_left _ _))
  have hD₁ : ‖fderiv ℝ D z‖ ≤ T :=
    hBound (lateShellDenominator normalized) (lateShellDenominator_smooth normalized) ((hDen _ hU).2.trans (le_max_right _ _))
  have hFloor : δ ^ 3 ≤ D z := lateShellDenominator_floor hδ hP hδm normalized k
  have hDpos : 0 < D z := (pow_pos hδ.1 3).trans_le hFloor
  have hI₀ : ‖(D z)⁻¹‖ ≤ ρ := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hDpos.le)]
    exact inv_anti₀ (pow_pos hδ.1 3) hFloor
  have hI₁ : ‖fderiv ℝ (fun y => (D y)⁻¹) z‖ ≤ ρ ^ 2 * T := by
    have hd := (hD.differentiableAt one_ne_zero).hasFDerivAt
    change ‖fderiv ℝ ((fun x : ℝ => x⁻¹) ∘ D) z‖ ≤ _
    rw [((hasFDerivAt_inv hDpos.ne').comp z hd).fderiv]
    calc
      _ ≤ ‖ContinuousLinearMap.toSpanSingleton ℝ (-((D z) ^ 2)⁻¹)‖ * ‖fderiv ℝ D z‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ρ ^ 2 * T := by
        rw [ContinuousLinearMap.norm_toSpanSingleton, norm_neg, ← inv_pow, norm_pow]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hI₀ 2) hD₁ (norm_nonneg _)
          (sq_nonneg _)
  have hI : ContDiffAt ℝ 1 (fun y => (D y)⁻¹) z := hD.inv hDpos.ne'
  change ContDiffAt ℝ 1 (fun y => (D y)⁻¹ • N y) z ∧
    ‖fderiv ℝ (fun y => (D y)⁻¹ • N y) z‖ ≤ _
  refine ⟨hI.smul hN, ?_⟩
  rw [fderiv_fun_smul (hI.differentiableAt one_ne_zero) (hN.differentiableAt one_ne_zero)]
  have hρ₀ : 0 ≤ ρ := zero_le_one.trans hρ
  calc
    _ ≤ ‖(D z)⁻¹‖ * ‖fderiv ℝ N z‖ + ‖fderiv ℝ (fun y => (D y)⁻¹) z‖ * ‖N z‖ := by
      rw [← norm_smul, ← ContinuousLinearMap.norm_smulRight_apply]
      exact norm_add_le _ _
    _ ≤ ρ * T + (ρ ^ 2 * T) * B :=
      add_le_add (mul_le_mul hI₀ hN₁ (norm_nonneg _) hρ₀)
        (mul_le_mul hI₁ hN₀ (norm_nonneg _) (by positivity))
    _ ≤ ρ ^ 2 * T + (ρ ^ 2 * T) * B := by
      gcongr
      nlinarith only [mul_nonneg hρ₀ (sub_nonneg.mpr hρ)]
    _ = (A * B + A * B * B) / δ ^ 7 := by
      dsimp [ρ, T]
      simp only [div_eq_mul_inv, inv_pow]
      ring

private theorem lateShellLeg_eq {P : Four} (hP : P ∈ futureCone) (k : Space3) :
    lateShellLeg false (P,k) = (boostTo P (invariantMass P • nullVec k)).2 := by
  let m := invariantMass P
  let e := P.1 + m
  let u := ⟪P.2,k⟫_ℝ
  have hm : 0 < m := invariantMass_pos_of_future P hP
  have he : 0 < e := add_pos_of_nonneg_of_pos ((norm_nonneg _).trans_lt hP).le hm
  rw [boostTo_smul]
  change (1 * e)⁻¹ • ((m * e) • k + (e * ‖k‖ + u) • P.2) =
    m • (k + ((‖k‖ + u / e) / m) • P.2)
  rw [one_mul, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
  have h₁ : e⁻¹ * (m * e) = m := by field_simp
  have h₂ : e⁻¹ * (e * ‖k‖ + u) = ‖k‖ + u / e := by field_simp
  have h₃ : m * ((‖k‖ + u / e) / m) = ‖k‖ + u / e := by field_simp [hm.ne']
  rw [h₁, h₂, h₃]

private def lateShellReverse (P : Four) : Four := (P.1, -P.2)

private theorem lateShellReverse_mass (P : Four) :
    invariantMass (lateShellReverse P) = invariantMass P := by
  simp only [lateShellReverse, invariantMass, minkowski, inner_neg_left, inner_neg_right, neg_neg]

private theorem lateShellReverse_future {P : Four} (hP : P ∈ futureCone) :
    lateShellReverse P ∈ futureCone := by
  change ‖-P.2‖ < P.1
  rwa [norm_neg]

private theorem lateShapeLeg_eq {P : Four} (hP : P ∈ futureCone) (k : Space3) :
    lateShellLeg true (lateShellReverse P,k) = (invariantMass P)⁻¹ • (rest P (nullVec k)).2 := by
  let Q := lateShellReverse P
  let m := invariantMass Q
  let e := Q.1 + m
  have hm : 0 < m := invariantMass_pos_of_future Q (lateShellReverse_future hP)
  have he := lateShellLeg_eq (lateShellReverse_future hP) k
  have hrel : lateShellLeg true (Q,k) = (m ^ 2)⁻¹ • lateShellLeg false (Q,k) := by
    change (m ^ 2 * e)⁻¹ • lateShellNumerator (lateSpinLift (Q,k)) =
      (m ^ 2)⁻¹ • ((1 * e)⁻¹ • lateShellNumerator (lateSpinLift (Q,k)))
    rw [one_mul, smul_smul, mul_inv]
  rw [hrel, he, boostTo_smul]
  change (m ^ 2)⁻¹ • (m • (boostTo Q (nullVec k)).2) =
    (invariantMass P)⁻¹ • (boostTo Q (nullVec k)).2
  rw [← lateShellReverse_mass P, smul_smul]
  congr 1
  exact (show (m ^ 2)⁻¹ * m = m⁻¹ by field_simp [hm.ne'])

private theorem lateShellMap_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → LegPoint} {g₀ : X} {f : LegPoint → Space3} {D : ℝ} {L : NNReal}
    (hg : ContDiffAt ℝ 1 g g₀) (hLip : LipschitzWith L g)
    (hf : ContDiffAt ℝ 1 f (g g₀) ∧ ‖fderiv ℝ f (g g₀)‖ ≤ D) :
    ContDiffAt ℝ 1 (f ∘ g) g₀ ∧ ‖fderiv ℝ (f ∘ g) g₀‖ ≤ D * L := by
  refine ⟨hf.1.comp g₀ hg, ?_⟩
  rw [((hf.1.differentiableAt one_ne_zero).hasFDerivAt.comp g₀
    (hg.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hf.2 (norm_fderiv_le_of_lipschitz ℝ hLip) (norm_nonneg _)
      ((norm_nonneg _).trans hf.2))

private theorem lateShellMap_pi {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {r : ℕ} {f : X → Shell r} {x₀ : X} {D : ℝ} (hD : 0 ≤ D)
    (hf : ∀ l, ContDiffAt ℝ 1 (fun x => f x l) x₀ ∧
      ‖fderiv ℝ (fun x => f x l) x₀‖ ≤ D) :
    ContDiffAt ℝ 1 f x₀ ∧ ‖fderiv ℝ f x₀‖ ≤ D := by
  refine ⟨contDiffAt_pi' (fun l => (hf l).1), ?_⟩
  rw [fderiv_pi (fun l => (hf l).1.differentiableAt one_ne_zero)]
  refine ContinuousLinearMap.opNorm_le_bound _ hD (fun v => ?_)
  exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l =>
    ((fderiv ℝ (fun x => f x l) x₀).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hf l).2 (norm_nonneg _))

private theorem lateShellMap_total_lipschitz (r : ℕ) :
    LipschitzWith (r : NNReal) (total (n := r)) := by
  have hNull : LipschitzWith 1 nullVec := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    change max ‖‖x‖ - ‖y‖‖ ‖x - y‖ ≤ ‖x - y‖
    exact max_le (by rw [Real.norm_eq_abs]; exact abs_norm_sub_norm_le x y) le_rfl
  apply LipschitzWith.of_dist_le_mul
  intro q q'
  rw [dist_eq_norm, dist_eq_norm]
  change ‖(∑ a, nullVec (q a)) - ∑ a, nullVec (q' a)‖ ≤ (r : NNReal).toReal * ‖q - q'‖
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _a : Fin r, ‖q - q'‖ := Finset.sum_le_sum fun a _ => by
      have h := hNull.norm_sub_le (q a) (q' a)
      rw [NNReal.coe_one, one_mul] at h
      exact h.trans (norm_le_pi_norm (q - q') a)
    _ = _ := by simp [nsmul_eq_mul]

private theorem lateShellMap_total_smooth {r : ℕ} {q : Shell r} (hq : ∀ a, q a ≠ 0) :
    ContDiffAt ℝ 1 total q := by
  unfold total
  apply ContDiffAt.sum
  intro a _
  have ha : ContDiffAt ℝ 1 (fun y : Shell r => y a) q := by fun_prop
  exact (ha.norm ℝ (hq a)).prodMk ha

/-- Uniform Cartesian first derivative of the physical shell map at a positive mass floor. -/
theorem late_shell_map_jet (r : ℕ) :
    ∃ b : ℕ, ∃ C ≥ (0 : ℝ), ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ (P : Four) (q : Shell r),
      P ∈ futureCone → P.1 ≤ 1 → δ ≤ invariantMass P → ‖q‖ ≤ 1 → (∀ a, q a ≠ 0) →
      let f := fun z : Four × Shell r => shellAt z.2 (invariantMass z.1) z.1
      ContDiffAt ℝ 1 f (P,q) ∧ ‖fderiv ℝ f (P,q)‖ ≤ C / δ ^ b := by
  obtain ⟨C, hC, hLeg⟩ := lateShellLeg_jet false
  refine ⟨7, C, hC, ?_⟩
  intro δ hδ P q hP hE hm hq hn
  apply lateShellMap_pi (div_nonneg hC (pow_nonneg hδ.1.le _))
  intro a
  let g := fun z : Four × Shell r => (z.1, z.2 a)
  have hg : ContDiffAt ℝ 1 g (P,q) := by fun_prop
  have hG : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul
    intro z z'
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, Prod.norm_def]
    exact max_le (norm_fst_le (z - z')) ((norm_le_pi_norm (z - z').2 a).trans (norm_snd_le _))
  have hF := hLeg δ hδ P (q a) hP hE hm ((norm_le_pi_norm q a).trans hq) (hn a)
  have h := lateShellMap_comp hg hG hF
  have he : (fun z : Four × Shell r => shellAt z.2 (invariantMass z.1) z.1 a) =ᶠ[𝓝 (P,q)]
      lateShellLeg false ∘ g := by
    filter_upwards [continuous_fst.continuousAt.eventually (isOpen_futureCone.mem_nhds hP)]
      with z hz
    exact (lateShellLeg_eq hz (z.2 a)).symm
  refine ⟨h.1.congr_of_eventuallyEq he, ?_⟩
  rw [he.fderiv_eq]
  simpa only [NNReal.coe_one, mul_one] using h.2

/-- Uniform Cartesian first derivative of the normalized rest shape at a positive mass floor. -/
theorem late_shape_map_jet (r : ℕ) :
    ∃ b : ℕ, ∃ C ≥ (0 : ℝ), ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ q : Shell r,
      total q ∈ futureCone → (total q).1 ≤ 1 → δ ≤ invariantMass (total q) →
      (∀ a, q a ≠ 0) → ContDiffAt ℝ 1 (restShape (n := r)) q ∧
      ‖fderiv ℝ (restShape (n := r)) q‖ ≤ C / δ ^ b := by
  obtain ⟨C, hC, hLeg⟩ := lateShellLeg_jet true
  let L : NNReal := max (r : NNReal) 1
  refine ⟨7, C * L, by positivity, ?_⟩
  intro δ hδ q hP hE hm hn
  apply lateShellMap_pi (div_nonneg (mul_nonneg hC L.coe_nonneg) (pow_nonneg hδ.1.le _))
  intro a
  let g := fun y : Shell r => (lateShellReverse (total y), y a)
  have ht := lateShellMap_total_smooth hn
  have hT : ContDiffAt ℝ 1 (fun y : Shell r => (total y).1) q := contDiffAt_fst.comp q ht
  have hV : ContDiffAt ℝ 1 (fun y : Shell r => (total y).2) q := contDiffAt_snd.comp q ht
  have ha : ContDiffAt ℝ 1 (fun y : Shell r => y a) q := by fun_prop
  have hg : ContDiffAt ℝ 1 g q := (hT.prodMk hV.neg).prodMk ha
  have hG : LipschitzWith L g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hrev : ‖lateShellReverse (total x) - lateShellReverse (total y)‖ =
        ‖total x - total y‖ := by
      simp only [lateShellReverse, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, neg_sub_neg, norm_sub_rev]
    rw [dist_eq_norm, dist_eq_norm]
    change max ‖lateShellReverse (total x) - lateShellReverse (total y)‖ ‖x a - y a‖ ≤ _
    rw [hrev]
    apply max_le
    · exact ((lateShellMap_total_lipschitz r).norm_sub_le x y).trans
        (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left _ _)) (norm_nonneg _))
    · have hOne : (1 : ℝ) ≤ L := by exact_mod_cast (show (1 : NNReal) ≤ L from le_max_right _ _)
      exact (norm_le_pi_norm (x - y) a).trans (le_mul_of_one_le_left (norm_nonneg _) hOne)
  have hF := hLeg δ hδ (lateShellReverse (total q)) (q a) (lateShellReverse_future hP)
    hE (by rwa [lateShellReverse_mass]) ((shell_leg_norm_le_total q a).trans hE) (hn a)
  have h := lateShellMap_comp hg hG hF
  have he : (fun y => restShape y a) =ᶠ[𝓝 q] lateShellLeg true ∘ g := by
    filter_upwards [(lateShellMap_total_lipschitz r).continuous.continuousAt.eventually
      (isOpen_futureCone.mem_nhds hP)] with y hy
    exact (lateShapeLeg_eq hy (y a)).symm
  refine ⟨h.1.congr_of_eventuallyEq he, ?_⟩
  rw [he.fderiv_eq]
  exact h.2.trans_eq (by ring)

end QG.Scalar.Scattering
