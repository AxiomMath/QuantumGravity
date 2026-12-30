import QG.Scalar.Scattering.Collision.Angular.SubleadingRest

/-! Bounded injection of the even scalar angular fibre into the unit-rest sum. -/

noncomputable section

open Filter Function MeasureTheory
open scoped Classical ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Canonical.LogMass

open private subleadingPair_measurePreserving subleadingPair_ae_iff subleadingScalarSpin
  subleadingScalarWave subleadingScalarWave_apply subleadingScalarWave_screen
  subleading_angle_unitPair subleadingRest_zero_ae subleading_shellEquiv_unitPair
  subleading_transport_scalar from QG.Scalar.Scattering.Collision.Angular.SubleadingRest
open private measurable_mixed_angleOf from QG.Scalar.Scattering.Collision.Mixed.MixedTestValidity

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private def injectionAntipode : Angle → Angle := angleIsometry (LinearIsometryEquiv.neg ℝ)

private theorem injectionAntipode_measurePreserving :
    MeasurePreserving injectionAntipode phaseTwo phaseTwo :=
  angleIsometry_measurePreserving _

private theorem injectionAntipode_involutive : Involutive injectionAntipode :=
  fun a => Subtype.ext (neg_neg a.val)

private theorem injectionAntipode_angleOf (a : Angle) :
    angleOf (-a.val) = injectionAntipode a := by
  change angleOf (injectionAntipode a).val = injectionAntipode a
  simpa only [one_smul] using angleOf_smul_angle 1 one_pos (injectionAntipode a)

/-- Pointwise antipodal symmetrization of a scalar angular representative. -/
def subleadingEven (u : Angle → ℂ) (a : Angle) : ℂ :=
  (u a + u (angleIsometry (LinearIsometryEquiv.neg ℝ) a))/2

private theorem subleadingEven_antipode (u : Angle → ℂ) (a : Angle) :
    subleadingEven u (injectionAntipode a) = subleadingEven u a := by
  change (u (injectionAntipode a)+u (injectionAntipode (injectionAntipode a)))/2 = _
  rw [injectionAntipode_involutive a, add_comm]
  rfl

private theorem subleadingEven_measurable (u : Lp ℂ 2 phaseTwo) :
    Measurable (subleadingEven u) :=
  (Lp.stronglyMeasurable u).measurable.add
    ((Lp.stronglyMeasurable u).measurable.comp injectionAntipode_measurePreserving.measurable)
    |>.div_const _

private theorem subleadingEven_ae_eq_of_symmetric {f : Angle → ℂ} (hf : symmetricAngle f)
    {u : Lp ℂ 2 phaseTwo} (h : (u : Angle → ℂ) =ᵐ[phaseTwo] f) :
    subleadingEven u =ᵐ[phaseTwo] f := by
  filter_upwards [h, injectionAntipode_measurePreserving.quasiMeasurePreserving.ae_eq_comp h]
    with a ha hn
  change u (injectionAntipode a) = f (injectionAntipode a) at hn
  change (u a + u (injectionAntipode a))/2 = f a
  rw [ha, hn, ← injectionAntipode_angleOf, hf.2 a]
  ring

private def flipAngularLp : Lp ℂ 2 phaseTwo →L[ℂ] Lp ℂ 2 phaseTwo :=
  (Lp.compMeasurePreservingₗᵢ ℂ injectionAntipode injectionAntipode_measurePreserving).toContinuousLinearMap

private def symmetrizeAngularLp : Lp ℂ 2 phaseTwo →L[ℂ] Lp ℂ 2 phaseTwo :=
  ((2 : ℂ)⁻¹) • (ContinuousLinearMap.id ℂ (Lp ℂ 2 phaseTwo) + flipAngularLp)

private theorem symmetrizeAngularLp_ae (u : Lp ℂ 2 phaseTwo) :
    (symmetrizeAngularLp u : Angle → ℂ) =ᵐ[phaseTwo] subleadingEven u := by
  change (2 : ℂ)⁻¹ • (u + flipAngularLp u) =ᵐ[phaseTwo] subleadingEven u
  filter_upwards [Lp.coeFn_smul ((2 : ℂ)⁻¹) (u + flipAngularLp u),
    Lp.coeFn_add u (flipAngularLp u),
    Lp.coeFn_compMeasurePreserving u injectionAntipode_measurePreserving] with a hs ha hf
  change flipAngularLp u a = u (injectionAntipode a) at hf
  rw [hs, Pi.smul_apply, ha, Pi.add_apply, hf]
  unfold subleadingEven
  change (2 : ℂ)⁻¹ * (u a + u (injectionAntipode a)) = (u a + u (injectionAntipode a))/2
  ring

private theorem integral_injectionAntipode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Angle → E) (hf : AEStronglyMeasurable f phaseTwo) :
    (∫ a, f (injectionAntipode a) ∂phaseTwo) = ∫ a, f a ∂phaseTwo := by
  have hm : AEStronglyMeasurable f (phaseTwo.map injectionAntipode) :=
    injectionAntipode_measurePreserving.map_eq.symm ▸ hf
  have h := integral_map injectionAntipode_measurePreserving.measurable.aemeasurable hm
  rw [injectionAntipode_measurePreserving.map_eq] at h
  exact h.symm

/-- Antipodal averaging does not increase the angular L¹ norm. -/
theorem subleadingEven_integral_norm_le (u : Lp ℂ 2 phaseTwo) :
    (∫ a, ‖subleadingEven u a‖ ∂phaseTwo) ≤ ∫ a, ‖u a‖ ∂phaseTwo := by
  have hu : Integrable u phaseTwo := (Lp.memLp u).integrable (by norm_num)
  have he : Integrable (subleadingEven u) phaseTwo :=
    ((Lp.memLp (symmetrizeAngularLp u)).integrable (by norm_num)).congr (symmetrizeAngularLp_ae u)
  have hAnt : Integrable (fun a => ‖u (injectionAntipode a)‖) phaseTwo :=
    injectionAntipode_measurePreserving.integrable_comp_of_integrable hu.norm
  calc
    _ ≤ ∫ a, (‖u a‖ + ‖u (injectionAntipode a)‖)/2 ∂phaseTwo := by
      refine integral_mono he.norm ((hu.norm.add hAnt).div_const 2) fun a => ?_
      change ‖(u a + u (injectionAntipode a))/2‖ ≤ _
      rw [norm_div, Complex.norm_ofNat]
      exact div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    _ = _ := by
      rw [integral_div, integral_add hu.norm hAnt, integral_injectionAntipode _ hu.norm.aestronglyMeasurable]
      ring

private def injectionShellAngle (q : Shell 2) : Angle := angleOf (q 0)

private theorem injectionShellAngle_measurable : Measurable injectionShellAngle :=
  measurable_mixed_angleOf.comp (measurable_pi_apply (0 : Fin 2))

private abbrev unitPairMeasure : Measure (Shell 2) := occupationFibreMeasure 0 (1,0)

private theorem injectionShellAngle_measurePreserving :
    MeasurePreserving injectionShellAngle unitPairMeasure phaseTwo := by
  let h := subleadingPair_measurePreserving (1,0) unitOccupationTotal_future
  refine ⟨injectionShellAngle_measurable, ?_⟩
  change (occupationFibreMeasure 0 (1,0)).map injectionShellAngle = phaseTwo
  rw [← h.map_eq, Measure.map_map injectionShellAngle_measurable h.measurable]
  rw [show injectionShellAngle ∘ boostedRestPair (1,0) = id from funext subleading_angle_unitPair,
    Measure.map_id]

private def scalarSpinLinear : ℂ →L[ℂ] FixedTotalSpin 0 :=
  ContinuousLinearMap.toSpanSingleton ℂ (PiLp.single 2 subleadingScalarSpin (1 : ℂ))

private theorem scalarSpinLinear_apply (z : ℂ) :
    scalarSpinLinear z = PiLp.single 2 subleadingScalarSpin z := by
  apply WithLp.ofLp_injective 2
  funext i
  change (z • Pi.single subleadingScalarSpin (1 : ℂ)) i = Pi.single subleadingScalarSpin z i
  by_cases h : i = subleadingScalarSpin <;> simp [h]

private def injectionPullback : Lp ℂ 2 phaseTwo →L[ℂ] Lp ℂ 2 unitPairMeasure :=
  LinearIsometry.toContinuousLinearMap
    (Lp.compMeasurePreservingₗᵢ ℂ injectionShellAngle injectionShellAngle_measurePreserving)

private def injectionAmbient : Lp ℂ 2 phaseTwo →L[ℂ] FixedTotalOccupationAmbient 0 (1,0) :=
  (scalarSpinLinear.compLpL 2 unitPairMeasure).comp (injectionPullback.comp symmetrizeAngularLp)

private theorem injectionAmbient_ae (u : Lp ℂ 2 phaseTwo) :
    (injectionAmbient u : Shell 2 → FixedTotalSpin 0) =ᵐ[unitPairMeasure]
      subleadingScalarWave (subleadingEven u) := by
  let v := symmetrizeAngularLp u
  have hPull : (injectionPullback v : Shell 2 → ℂ) =ᵐ[unitPairMeasure] subleadingEven u ∘ injectionShellAngle :=
    (Lp.coeFn_compMeasurePreserving v injectionShellAngle_measurePreserving).trans
      (injectionShellAngle_measurePreserving.quasiMeasurePreserving.ae_eq_comp (symmetrizeAngularLp_ae u))
  filter_upwards [hPull, scalarSpinLinear.coeFn_compLpL (injectionPullback v)] with q hq hs
  change (scalarSpinLinear.compLpL 2 unitPairMeasure (injectionPullback v)) q = _
  rw [hs, hq, Function.comp_apply, scalarSpinLinear_apply]
  rfl

private theorem injection_angle_unitPair_one (a : Angle) :
    angleOf (boostedRestPair (1,0) a 1) = injectionAntipode a := by
  rw [boostedRestPair_at_rest one_pos]
  change angleOf ((-(1 : ℝ)/2) • a.val) = injectionAntipode a
  have h : (-(1 : ℝ)/2) • a.val = (1/2 : ℝ) • (injectionAntipode a).val := by
    change (-(1 : ℝ)/2) • a.val = (1/2 : ℝ) • (-a.val)
    simp [neg_div, neg_smul, smul_neg]
  rw [h]
  exact angleOf_smul_angle _ (by norm_num) _

private theorem injection_even_unitPair (u : Lp ℂ 2 phaseTwo) (a : Angle) (j : Fin 2) :
    subleadingEven u (angleOf (boostedRestPair (1,0) a j)) = subleadingEven u a := by
  fin_cases j
  · exact congrArg (subleadingEven u) (subleading_angle_unitPair a)
  · exact (congrArg (subleadingEven u) (injection_angle_unitPair_one a)).trans
      (subleadingEven_antipode u a)

private theorem injectionAmbient_valid (u : Lp ℂ 2 phaseTwo) :
    injectionAmbient u ∈ fixedTotalOccupation 0 (1,0) unitOccupationTotal_future := by
  constructor
  · filter_upwards [injectionAmbient_ae u] with q hq
    change SpinScreened q ((injectionAmbient u) q).ofLp
    rw [hq]
    exact subleadingScalarWave_screen _ _
  · intro σ
    have hq : ∀ᵐ q ∂unitPairMeasure, subleadingEven u (angleOf ((q ∘ σ) 0)) =
        subleadingEven u (angleOf (q 0)) := by
      apply (subleadingPair_ae_iff (1,0) unitOccupationTotal_future ?_).mpr
      · exact Eventually.of_forall fun a =>
          (injection_even_unitPair u a (σ 0)).trans (injection_even_unitPair u a 0).symm
      · exact measurableSet_eq_fun
          ((subleadingEven_measurable u).comp (measurable_mixed_angleOf.comp (measurable_pi_apply (σ 0))))
          ((subleadingEven_measurable u).comp (measurable_mixed_angleOf.comp (measurable_pi_apply 0)))
    filter_upwards [injectionAmbient_ae u,
      (occupationFibreMeasure_perm_preserving 0 unitOccupationTotal_future σ).quasiMeasurePreserving.ae
        (injectionAmbient_ae u), hq] with q ha hσ hq
    intro i
    change ((injectionAmbient u) (q ∘ σ)).ofLp (i ∘ σ) = ((injectionAmbient u) q).ofLp i
    rw [hσ, ha, subleadingScalarWave_apply, subleadingScalarWave_apply, hq]
    have hi : allScalar (i ∘ σ) ↔ allScalar i :=
      ⟨fun h j => by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (σ.symm j),
        fun h j => h (σ j)⟩
    simp only [hi]

private def injectionSlot : Lp ℂ 2 phaseTwo →L[ℂ] fixedTotalOccupation 0 (1,0) unitOccupationTotal_future :=
  injectionAmbient.codRestrict _ injectionAmbient_valid

/-- The scalar angular fibre occupies the zeroth unit-rest slot after antipodal averaging. -/
def subleadingInjection : Lp ℂ 2 phaseTwo →L[ℂ] AnnularFrame.UnitRestCoefficient :=
  (lp.singleContinuousLinearMap ℂ
    (fun n => (fixedTotalOccupationHilbert n (1,0) unitOccupationTotal_future).E) 2 0).comp
      injectionSlot

theorem subleadingInjection_apply_pos (u : Lp ℂ 2 phaseTwo) (n : ℕ) (hn : 0 < n) :
    subleadingInjection u n = 0 :=
  lp.single_apply_ne _ _ _ hn.ne'

private theorem subleadingInjection_apply_zero (u : Lp ℂ 2 phaseTwo) :
    subleadingInjection u 0 = injectionSlot u :=
  lp.single_apply_self _ _ _

private theorem subleadingInjection_zero_ae (u : Lp ℂ 2 phaseTwo) :
    fixedTotalOccupationWave (subleadingInjection u 0) =ᵐ[unitPairMeasure]
      fun q => (subleadingScalarWave (subleadingEven u) q).ofLp := by
  rw [subleadingInjection_apply_zero]
  exact (fixedTotalOccupationWave_ae _).trans
    ((injectionAmbient_ae u).mono fun _ hq => congrArg WithLp.ofLp hq)

theorem ae_subleadingInjection_restWave (u : Lp ℂ 2 phaseTwo) :
    ∀ᵐ a ∂phaseTwo, ∀ i : Spins 2, fixedTotalOccupationWave (subleadingInjection u 0)
      (boostedRestPair (1,0) a) i = if allScalar i then subleadingEven u a else 0 := by
  let hPair := (subleadingPair_measurePreserving (1,0) unitOccupationTotal_future).quasiMeasurePreserving
  filter_upwards [hPair.ae (subleadingInjection_zero_ae u)] with a ha
  intro i
  rw [ha, subleadingScalarWave_apply, subleading_angle_unitPair]

theorem ae_subleadingInjection_physicalWave (u : Lp ℂ 2 phaseTwo) (P : Four) (hP : P ∈ futureCone) :
    ∀ᵐ a ∂phaseTwo, ∀ i : Spins 2,
      fixedTotalOccupationWave (fixedTotalOccupationSumUnitary P hP (subleadingInjection u) 0)
        (boostedRestPair P a) i = if allScalar i then subleadingEven u a else 0 := by
  rw [fixedTotalOccupationSumUnitary_apply]
  let hPair := (subleadingPair_measurePreserving (1,0) unitOccupationTotal_future).quasiMeasurePreserving
  filter_upwards [hPair.ae (ae_fixedTotalOccupationWave_shellEquiv 0 P hP (subleadingInjection u 0)),
    ae_subleadingInjection_restWave u] with a ha hRest
  intro i
  rw [← subleading_shellEquiv_unitPair P hP a, ha, funext hRest]
  simpa only [pow_zero, inv_one, Complex.ofReal_one, one_smul] using
    subleading_transport_scalar (pairBoost P hP).L (boostedRestPair (1,0) a) (subleadingEven u a) i

theorem subleadingInjection_eq_rest {f : Angle → ℂ} (hf : symmetricAngle f)
    {u : Lp ℂ 2 phaseTwo} (h : (u : Angle → ℂ) =ᵐ[phaseTwo] f) :
    subleadingInjection u = subleadingRest f := by
  have he := injectionShellAngle_measurePreserving.quasiMeasurePreserving.ae_eq_comp
    (subleadingEven_ae_eq_of_symmetric hf h)
  have hslot : subleadingInjection u 0 = subleadingRest f 0 := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [fixedTotalOccupationWave_ae (subleadingInjection u 0),
      fixedTotalOccupationWave_ae (subleadingRest f 0), subleadingInjection_zero_ae u,
      subleadingRest_zero_ae hf, he] with q hi hr hI hR he
    apply WithLp.ofLp_injective 2
    rw [← hi, ← hr, hI, hR]
    funext i
    change subleadingEven u (angleOf (q 0)) = f (angleOf (q 0)) at he
    rw [subleadingScalarWave_apply, subleadingScalarWave_apply, he]
  apply lp.ext
  funext n
  cases n with
  | zero => exact hslot
  | succ n => rw [subleadingInjection_apply_pos _ _ (Nat.succ_pos _),
      subleadingRest_apply_pos _ _ (Nat.succ_pos _)]

theorem inner_subleadingInjection_even (w u : Lp ℂ 2 phaseTwo) :
    ⟪subleadingInjection w, subleadingInjection u⟫_ℂ =
      ∫ a, conj (subleadingEven w a) * subleadingEven u a ∂phaseTwo := by
  have h :
      ⟪subleadingInjection w, subleadingInjection u⟫_ℂ = ⟪injectionSlot w, injectionSlot u⟫_ℂ := by
    calc
      _ = ⟪injectionSlot w, subleadingInjection u 0⟫_ℂ :=
        lp.inner_single_left (G := fun n => (fixedTotalOccupationHilbert n (1,0)
          unitOccupationTotal_future).E) 0 (injectionSlot w) (subleadingInjection u)
      _ = _ := congrArg (fun z => ⟪injectionSlot w,z⟫_ℂ) (subleadingInjection_apply_zero u)
  rw [h]
  change ⟪(injectionSlot w).val, (injectionSlot u).val⟫_ℂ = _
  rw [L2.inner_def]
  let hPair := subleadingPair_measurePreserving (1,0) unitOccupationTotal_future
  let F (q : Shell 2) : ℂ := ⟪(injectionAmbient w) q, (injectionAmbient u) q⟫_ℂ
  have hF : StronglyMeasurable F :=
    (Lp.stronglyMeasurable (injectionAmbient w)).inner (Lp.stronglyMeasurable (injectionAmbient u))
  change (∫ q, F q ∂occupationFibreMeasure 0 (1,0)) = _
  rw [← hPair.map_eq, integral_map (f := F) hPair.measurable.aemeasurable hF.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hPair.quasiMeasurePreserving.ae (injectionAmbient_ae w),
    hPair.quasiMeasurePreserving.ae (injectionAmbient_ae u)] with a hw hu
  change ⟪(injectionAmbient w) (boostedRestPair (1,0) a),
    (injectionAmbient u) (boostedRestPair (1,0) a)⟫_ℂ = _
  rw [hw, hu]
  change ⟪EuclideanSpace.single subleadingScalarSpin (subleadingEven w (angleOf (boostedRestPair (1,0) a 0))),
    EuclideanSpace.single subleadingScalarSpin (subleadingEven u (angleOf (boostedRestPair (1,0) a 0)))⟫_ℂ = _
  rw [subleading_angle_unitPair, EuclideanSpace.inner_single_left]
  simp [EuclideanSpace.single]

theorem inner_subleadingInjection_of_symmetric {f : Angle → ℂ} (hf : symmetricAngle f)
    {u : Lp ℂ 2 phaseTwo} (h : (u : Angle → ℂ) =ᵐ[phaseTwo] f) (w : Lp ℂ 2 phaseTwo) :
    ⟪subleadingInjection w, subleadingInjection u⟫_ℂ = ⟪w,u⟫_ℂ := by
  have he : subleadingEven u =ᵐ[phaseTwo] u := (subleadingEven_ae_eq_of_symmetric hf h).trans h.symm
  have hFlip : (u : Angle → ℂ) ∘ injectionAntipode =ᵐ[phaseTwo] u := by
    filter_upwards [h, injectionAntipode_measurePreserving.quasiMeasurePreserving.ae_eq_comp h]
      with a ha hn
    change u (injectionAntipode a) = f (injectionAntipode a) at hn
    change u (injectionAntipode a) = u a
    rw [hn, ha, ← injectionAntipode_angleOf, hf.2 a]
  let F (a : Angle) := conj (w a) * u a
  let G (a : Angle) := conj (w (injectionAntipode a)) * u a
  have hF : Integrable F phaseTwo := by
    simpa only [F, RCLike.inner_apply'] using L2.integrable_inner (𝕜 := ℂ) w u
  have hFG : F ∘ injectionAntipode =ᵐ[phaseTwo] G := by
    filter_upwards [hFlip] with a ha
    exact congrArg (fun z => conj (w (injectionAntipode a)) * z) ha
  have hG : Integrable G phaseTwo :=
    (injectionAntipode_measurePreserving.integrable_comp_of_integrable hF).congr hFG
  have hI : (∫ a, G a ∂phaseTwo) = ∫ a, F a ∂phaseTwo :=
    (integral_congr_ae hFG).symm.trans (integral_injectionAntipode _ hF.aestronglyMeasurable)
  rw [inner_subleadingInjection_even, L2.inner_def]
  calc
    _ = ∫ a, conj (subleadingEven w a) * u a ∂phaseTwo :=
      integral_congr_ae (he.mono fun a ha => congrArg (fun z => conj (subleadingEven w a) * z) ha)
    _ = ∫ a, (F a + G a)/2 ∂phaseTwo := by
      apply integral_congr_ae
      refine Eventually.of_forall fun a => ?_
      simp only [F, G, subleadingEven, injectionAntipode, map_div₀, map_add, map_ofNat]
      ring
    _ = _ := by
      rw [integral_div, integral_add hF hG, hI]
      simp only [F, RCLike.inner_apply']
      ring

end QG.Scalar.Scattering
