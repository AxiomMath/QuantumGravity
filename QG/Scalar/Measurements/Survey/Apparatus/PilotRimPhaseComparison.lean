import QG.Canonical.Stations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-! The installed stationary rim ruler and the derivative price of its divided phase. -/

noncomputable section

open Set MeasureTheory
open scoped Classical Interval

namespace QG.Scalar.Laboratory.PilotRimPhaseComparison

open ScalarModel ScalarModel.Null Canonical Canonical.Stations
open ScalarModel.Stations (Record prefixRecord faceSlopes gridScale probeShape)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H} {N : ℕ} {L C : ℝ} {T : PilotPlan w P N L C}

private theorem prim_derivative {f : ℝ → ℝ} (hf : Continuous f) (a t : ℝ) :
    HasDerivAt (fun t => ∫ u in a..t, f u) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a t)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private def orderedPulse (h : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  h p.1*h p.2*min (p.2-p.1) 0

private theorem orderedPulse_eq (h : ℝ → ℝ) (p : ℝ × ℝ) :
    orderedPulse h p = if p.2 < p.1 then h p.1*h p.2*(p.2-p.1) else 0 := by
  by_cases hp : p.2 < p.1
  · simp only [orderedPulse, hp, ite_true, min_eq_left (sub_nonpos.mpr hp.le)]
  · simp only [orderedPulse, hp, ite_false, min_eq_right (sub_nonneg.mpr (le_of_not_gt hp)), mul_zero]

private theorem orderedPulse_integrable {h : ℝ → ℝ} (hh : Continuous h) {a b : ℝ}
    (hs : ∀ t, t ∉ Ioc a b → h t = 0) : Integrable (orderedPulse h) volume := by
  have hfcont : Continuous (orderedPulse h) :=
    ((hh.comp continuous_fst).mul (hh.comp continuous_snd)).mul
      ((continuous_snd.sub continuous_fst).min continuous_const)
  have hsupp : HasCompactSupport (orderedPulse h) := by
    have hk : IsCompact (Icc a b ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
    apply hk.of_isClosed_subset isClosed_closure
    apply closure_minimal _ (isClosed_Icc.prod isClosed_Icc)
    intro p hp
    refine ⟨?_, ?_⟩
    · by_contra hp'
      have ha : h p.1 = 0 := hs p.1 (fun hm => hp' (Ioc_subset_Icc_self hm))
      exact hp (by simp [orderedPulse, ha])
    · by_contra hp'
      have hb : h p.2 = 0 := hs p.2 (fun hm => hp' (Ioc_subset_Icc_self hm))
      exact hp (by simp [orderedPulse, hb])
  exact hfcont.integrable_of_hasCompactSupport hsupp

/-- The signed first moment of the time-ordered pulse, on exactly the
original two-dimensional Lebesgue law. -/
theorem signed_pulse_moment {h : ℝ → ℝ} (hh : Continuous h) {a b : ℝ} (hab : a ≤ b)
    (hs : ∀ t, t ∉ Ioc a b → h t = 0) (hz : (∫ t in a..b, h t) = 0) :
    (∫ p : ℝ × ℝ, if p.2 < p.1 then h p.1*h p.2*(p.2-p.1) else 0) =
      ∫ t in a..b, (∫ u in a..t, h u)^2 := by
  let f := orderedPulse h
  have hFubini : (∫ p, f p) = ∫ t, ∫ u, f (t,u) :=
    integral_prod f (orderedPulse_integrable hh hs)
  let H (t : ℝ) := ∫ u in a..t, h u
  let J (t : ℝ) := ∫ u in a..t, H u
  have hH (t : ℝ) : HasDerivAt H (h t) t := prim_derivative hh a t
  have hHc : Continuous H := continuous_iff_continuousAt.mpr fun t => (hH t).continuousAt
  have hJ (t : ℝ) : HasDerivAt J (H t) t := prim_derivative hHc a t
  have hinner (t : ℝ) (ht : t ∈ Ioc a b) :
      (∫ u, f (t,u)) = -(h t * J t) := by
    have hr : (∫ u, f (t,u)) = ∫ u in a..t, h t*h u*(u-t) := by
      rw [intervalIntegral.integral_of_le ht.1.le]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := Ioc a t) (f := fun u => f (t,u)) (by
          intro u hu
          by_cases hu' : u ≤ a
          · simp [f, orderedPulse, hs u (fun h => (not_lt_of_ge hu') h.1)]
          · have hhUt : t < u := lt_of_not_ge fun h => hu ⟨lt_of_not_ge hu', h⟩
            simp [f, orderedPulse, min_eq_right (sub_nonneg.mpr hhUt.le)])]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      simp [f, orderedPulse, min_eq_left (sub_nonpos.mpr hu.2)]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := a) (b := t) (u := fun u => u-t) (v := H)
      (u' := fun _ => 1) (v' := h)
      (fun u _ => (hasDerivAt_id u).sub_const t) (fun u _ => hH u)
      (continuous_const.intervalIntegrable a t) (hh.intervalIntegrable a t)
    have hp : (∫ u in a..t, (u-t)*h u) = -J t := by
      simpa [H, J] using hibp
    rw [hr, show (fun u => h t*h u*(u-t)) = fun u => h t*((u-t)*h u) from funext (fun _ => by ring),
      intervalIntegral.integral_const_mul, hp, mul_neg]
  have hout : (∫ t, ∫ u, f (t,u)) = ∫ t in a..b, -(h t * J t) := by
    rw [intervalIntegral.integral_of_le hab]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Ioc a b) (f := fun t => ∫ u, f (t,u)) (by
        intro t ht
        simp [f, orderedPulse, hs t ht])]
    exact setIntegral_congr_fun measurableSet_Ioc hinner
  have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := J) (v := H)
    (u' := H) (v' := h) (fun t _ => hJ t) (fun t _ => hH t)
    (hHc.intervalIntegrable a b) (hh.intervalIntegrable a b)
  have hprod : (∫ t in a..b, h t * J t) = -(∫ t in a..b, H t ^ 2) := by
    simpa only [mul_comm (J _) (h _), show H b = 0 from hz, show H a = 0 by simp [H],
      mul_zero, sub_self, zero_sub, pow_two] using hp
  have hphase (p : ℝ × ℝ) : f p = if p.2 < p.1 then h p.1*h p.2*(p.2-p.1) else 0 :=
    orderedPulse_eq h p
  simp only [← hphase, hFubini, hout, intervalIntegral.integral_neg, hprod, neg_neg, H]


private theorem integral_affine (f : ℝ → ℝ) (a t τ : ℝ) (hτ : τ ≠ 0) :
    (∫ u in a..t, f ((u-a)/τ)) = τ * ∫ v in (0:ℝ)..(t-a)/τ, f v := by
  rw [intervalIntegral.integral_comp_sub_right (f := fun u => f (u/τ)),
    intervalIntegral.integral_comp_div f hτ, sub_self, zero_div, smul_eq_mul]

private theorem pulse_mean_zero {h : ℝ → ℝ} (shape : probeShape h) :
    (∫ u in (0:ℝ)..1, h u) = 0 := by
  rw [intervalIntegral.integral_of_le zero_le_one,
    setIntegral_eq_integral_of_forall_compl_eq_zero (by
      intro t ht
      apply image_eq_zero_of_notMem_tsupport
      exact fun hm => ht (Ioo_subset_Ioc_self (shape.2.1 hm)))]
  simpa only [pow_zero, mul_one] using shape.2.2.2 0 (by omega)

/-- Normalize the physical dates by the same duration as `rimDenominator`. -/
theorem signed_scaled_pulse_moment {h₀ : ℝ → ℝ} (shape : probeShape h₀)
    {start τ : ℝ} (hτ : 0 < τ) :
    let h (t : ℝ) := h₀ ((t-start)/τ)/τ
    (∫ p : ℝ × ℝ, if p.2 < p.1 then h p.1*h p.2*(p.2-p.1) else 0) =
      τ * ∫ t in (0:ℝ)..1, (∫ u in (0:ℝ)..t, h₀ u)^2 := by
  dsimp only
  let h (t : ℝ) := h₀ ((t-start)/τ)/τ
  have hh : Continuous h := ((shape.1 0).continuous.comp (by fun_prop)).div_const _
  have hprim (t : ℝ) :
      (∫ u in start..t, h u) = ∫ u in (0:ℝ)..(t-start)/τ, h₀ u := by
    change (∫ u in start..t, h₀ ((u-start)/τ)/τ) = _
    rw [intervalIntegral.integral_div, integral_affine h₀ start t τ hτ.ne']
    exact mul_div_cancel_left₀ _ hτ.ne'
  have hz : (∫ t in start..start+τ, h t) = 0 := by
    rw [hprim, add_sub_cancel_left, div_self hτ.ne', pulse_mean_zero shape]
  have hs (t : ℝ) (ht : t ∉ Ioc start (start+τ)) : h t = 0 := by
    have hh' : h₀ ((t-start)/τ) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hm
      obtain ⟨h₁,h₂⟩ := shape.2.1 hm
      apply ht
      exact ⟨by linarith [(lt_div_iff₀ hτ).mp h₁],
        (by linarith [(div_lt_iff₀ hτ).mp h₂])⟩
    simp [h, hh']
  change (∫ p : ℝ × ℝ, if p.2 < p.1 then h p.1*h p.2*(p.2-p.1) else 0) = _
  rw [signed_pulse_moment hh (by linarith) hs hz]
  simp_rw [hprim]
  rw [integral_affine (fun t => (∫ u in (0:ℝ)..t, h₀ u)^2) start _ τ hτ.ne',
    add_sub_cancel_left, div_self hτ.ne']

/-- The original rim branch of the installed window has the registered
pulse and uses its original ruler at every record. -/
theorem installed_rim_profile (i : Fin 6) (hi : i.val < 2) (r : Record) :
    let a := T.arms i r
    let τ := a.stop - a.start
    a.h = (fun t => T.h₀ ((t-a.start)/τ)/τ) ∧
      T.K i * τ = T.design.rimX (decide (i ≠ 0)) * gridScale N := by
  dsimp only
  have h := ((T.limits.2.2 i r).2.2).2.2.2.2.2
  cases hx : T.sites i r with
  | rim f y p =>
    rw [hx] at h
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  | grazing y p u date E =>
    rw [hx] at h
    omega

/-- The installed ruler is half the carrier times the signed ordered
pulse moment. This identity uses the fitted divisor, even on padded records. -/
theorem installed_signed_ruler (i : Fin 6) (hi : i.val < 2) (r : Record) :
    let a := T.arms i r
    (T.K i / 2) *
      (∫ p : ℝ × ℝ, if p.2 < p.1 then a.h p.1*a.h p.2*(p.2-p.1) else 0) =
      rimDenominator T i a := by
  dsimp only
  let a := T.arms i r
  let τ := a.stop - a.start
  have hτ : 0 < τ := sub_pos.mpr a.forward
  change (T.K i / 2) * (∫ p : ℝ × ℝ,
    if p.2 < p.1 then a.h p.1*a.h p.2*(p.2-p.1) else 0) = rimDenominator T i a
  rw [(installed_rim_profile (T := T) i hi r).1,
    signed_scaled_pulse_moment T.shape hτ]
  unfold rimDenominator
  change (T.K i / 2) * (τ * _) = T.K i * τ * _ / 2
  ring

/-- The ruler uses the design coefficient and the original grid scale. -/
theorem installed_rim_denominator (i : Fin 6) (hi : i.val < 2) (r : Record) :
    rimDenominator T i (T.arms i r) =
      T.design.rimX (decide (i ≠ 0)) * gridScale N *
        (∫ t in (0:ℝ)..1, (∫ u in (0:ℝ)..t, T.h₀ u)^2) / 2 := by
  unfold rimDenominator
  rw [(installed_rim_profile (T := T) i hi r).2]

/-- Freezing after two reads leaves both programmed rim arms unchanged. -/
theorem rim_arm_eq_padded (i : Fin 6) (hi : i.val < 2) (r : Record) :
    T.arms i (prefixRecord r 2) = T.arms i r := by
  have h : i ≤ (2 : Fin 6) := by change i.val ≤ 2; omega
  rw [T.adaptive i (prefixRecord r 2), StationPlacement.prefixRecord_nested r h, ← T.adaptive]


private theorem norm_sub_triangle {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a-c‖ ≤ ‖a-b‖ + ‖b-c‖ := by
  simpa only [sub_add_sub_cancel] using norm_add_le (a-b) (b-c)

/-- Upgrade the value comparison on the original closed prior. Moving
the secant base inward by at most `δ` leaves room to test every direction
even at a boundary point of the prior. -/
theorem derivative_bound_of_value_on_closedBall {F : Param → ℝ × ℝ} {p : Param}
    {R δ ε M : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (smooth : ∀ q ∈ Metric.closedBall p R, DifferentiableAt ℝ F q)
    (smoothD : ∀ q ∈ Metric.closedBall p R, DifferentiableAt ℝ (fderiv ℝ F) q)
    (value : ∀ q ∈ Metric.closedBall p R, ‖F q‖ ≤ ε)
    (hessian : ∀ q ∈ Metric.closedBall p R, ‖fderiv ℝ (fderiv ℝ F) q‖ ≤ M)
    {q : Param} (hq : q ∈ Metric.closedBall p R) :
    ‖fderiv ℝ F q‖ ≤ 2*ε/δ + 2*M*δ := by
  let U := Metric.closedBall p R
  let D := fderiv ℝ F
  have hR : 0 < R := hδ.trans_le hδR
  let a := δ/R
  have ha : 0 ≤ a := div_nonneg hδ.le hR.le
  have ha' : a ≤ 1 := (div_le_one hR).mpr hδR
  let y := p + (1-a) • (q-p)
  have hpq : ‖q-p‖ ≤ R := Metric.mem_closedBall.mp hq
  have hy : ‖y-p‖ ≤ R-δ := by
    have he : y-p = (1-a) • (q-p) := by dsimp only [y]; abel
    rw [he, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ha')]
    apply (mul_le_mul_of_nonneg_left hpq (sub_nonneg.mpr ha')).trans
    exact le_of_eq (by dsimp only [a]; field_simp)
  have hyq : ‖y-q‖ ≤ δ := by
    have he : y-q = (-a) • (q-p) := by
      dsimp only [y]
      rw [sub_smul, one_smul, neg_smul]
      abel
    rw [he, norm_smul, norm_neg, Real.norm_of_nonneg ha]
    apply (mul_le_mul_of_nonneg_left hpq ha).trans
    exact le_of_eq (by dsimp only [a]; field_simp)
  have hnear {x : Param} (hx : ‖x-y‖ ≤ δ) : x ∈ U :=
    Metric.mem_closedBall.mpr ((norm_sub_triangle x y p).trans (by linarith))
  have hyU : y ∈ U := hnear (by simp [hδ.le])
  have hLip {x z : Param} (hx : x ∈ U) (hz : z ∈ U) : ‖D x - D z‖ ≤ M*‖x-z‖ :=
    (convex_closedBall p R).norm_image_sub_le_of_norm_fderiv_le smoothD hessian hz hx
  have hop : ‖D y‖ ≤ 2*ε/δ + M*δ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · have hvp := norm_pos_iff.mpr hv
      let t := δ/‖v‖
      have ht : 0 < t := div_pos hδ hvp
      let z := y + t • v
      have hzv : z-y = t • v := add_sub_cancel_left y _
      have hzdist : ‖z-y‖ = δ := by
        rw [hzv, norm_smul, Real.norm_of_nonneg ht.le]
        exact div_mul_cancel₀ _ hvp.ne'
      have hzU : z ∈ U := hnear hzdist.le
      have hseg := (convex_closedBall p R).segment_subset hyU hzU
      let G : Param → ℝ × ℝ := fun x => F x - D y x
      have hG {a : Param} (ha : a ∈ segment ℝ y z) : HasFDerivAt G (D a - D y) a :=
        (smooth a (hseg ha)).hasFDerivAt.sub (D y).hasFDerivAt
      have hG' (a : Param) (ha : a ∈ segment ℝ y z) : ‖fderiv ℝ G a‖ ≤ M*δ := by
        rw [(hG ha).fderiv, ← hzdist]
        exact (hLip (hseg ha) hyU).trans
          (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment ha) hM)
      have hrem := (convex_segment y z).norm_image_sub_le_of_norm_fderiv_le
        (fun a ha => (hG ha).differentiableAt) hG' (left_mem_segment ℝ y z) (right_mem_segment ℝ y z)
      have he : G z-G y = F z-F y-D y (z-y) := by
        dsimp only [G]
        rw [map_sub]
        abel
      rw [he, hzdist, hzv, map_smul] at hrem
      have hval := (norm_sub_le (F z) (F y)).trans (add_le_add (value z hzU) (value y hyU))
      have htri := norm_sub_triangle (D y (z-y)) (F z-F y) 0
      rw [sub_zero, sub_zero, norm_sub_rev (D y (z-y)), hzv, map_smul, norm_smul,
        Real.norm_of_nonneg ht.le] at htri
      have hu : t * ‖D y v‖ ≤ 2*ε + M*δ*δ := by linarith
      apply le_of_mul_le_mul_left _ ht
      exact hu.trans_eq (by dsimp only [t]; field_simp [hvp.ne', hδ.ne'])
  have hmove := (hLip hq hyU).trans (mul_le_mul_of_nonneg_left (by simpa [norm_sub_rev] using hyq) hM)
  have htri := norm_sub_triangle (D q) (D y) 0
  simp only [sub_zero] at htri
  linarith


/-- The phase kernel with its exact linear term at the original time
zero subtracted. The candidate parameter `β` is separate from that time
and from the center of the prior. -/
def returnedRimResidual (S : History → Tangent) (P : Prior e χ b H)
    (a : Arm w L) (β : Param) (p : ℝ × ℝ) : ℝ :=
  let g := returnedAxis S P a β
  if p.2 < p.1 then a.h p.1*a.h p.2 *
    ((pairAmp (g p.1) (g p.2)).im -
      (p.2-p.1) * deriv (fun t => (pairAmp (g 0) (g t)).im) 0) else 0

private theorem installed_linear_integrable (i : Fin 6) (hi : i.val < 2) (r : Record) :
    Integrable (fun p : ℝ × ℝ => if p.2 < p.1 then
      (T.arms i r).h p.1*(T.arms i r).h p.2*(p.2-p.1) else 0) volume := by
  let a := T.arms i r
  have hhs : ∀ t, t ∉ Ioc a.start a.stop → a.h t = 0 := by
    intro t ht
    change (T.arms i r).h t = 0
    rw [(installed_rim_profile (T := T) i hi r).1]
    have hτ := sub_pos.mpr a.forward
    have hz : T.h₀ ((t-a.start)/(a.stop-a.start)) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hm
      obtain ⟨h₁,h₂⟩ := T.shape.2.1 hm
      exact ht ⟨by linarith [(lt_div_iff₀ hτ).mp h₁],
        by linarith [(div_lt_iff₀ hτ).mp h₂]⟩
    change T.h₀ ((t-a.start)/(a.stop-a.start))/(a.stop-a.start) = 0
    rw [hz, zero_div]
  have he : (fun p : ℝ × ℝ => if p.2 < p.1 then a.h p.1*a.h p.2*(p.2-p.1) else 0) =
      orderedPulse a.h := funext fun p => (orderedPulse_eq a.h p).symm
  change Integrable (fun p : ℝ × ℝ => if p.2 < p.1 then a.h p.1*a.h p.2*(p.2-p.1) else 0) volume
  rw [he]
  exact orderedPulse_integrable (a.valid.1 0).continuous hhs

/-- The exact scalar decomposition of the installed divided phase.
A shell estimate for the zero-date slope and a bound on the integrated
return remainder can now be used in the original fitted units. -/
theorem divided_phase_eq_slope_add (i : Fin 6) (hi : i.val < 2) (r : Record)
    (β : Param) (hk : T.K i ≠ 0) (hD : rimDenominator T i (T.arms i r) ≠ 0)
    (hR : Integrable (returnedRimResidual S P (T.arms i r) β) volume) :
    let a := T.arms i r
    Canonical.Stations.phase S P a β / rimDenominator T i a =
      ScalarModel.Stations.slope (returnedAxis S P a β) (T.K i) +
      (∫ p, returnedRimResidual S P a β p) / rimDenominator T i a := by
  dsimp only
  let a := T.arms i r
  let g := returnedAxis S P a β
  let d := deriv (fun t => (pairAmp (g 0) (g t)).im) 0
  let f (p : ℝ × ℝ) := if p.2 < p.1 then a.h p.1*a.h p.2*(p.2-p.1) else 0
  unfold Canonical.Stations.phase ScalarModel.Stations.phaseSample ScalarModel.Stations.slope
  have he (p : ℝ × ℝ) :
      (if p.2 < p.1 then a.h p.1*a.h p.2*(pairAmp (g p.1) (g p.2)).im else 0) =
        d * f p + returnedRimResidual S P a β p := by
    unfold returnedRimResidual
    dsimp only [f, d, g]
    split
    · simp_all
      ring
    · simp_all
  change (∫ p : ℝ × ℝ, if p.2 < p.1 then a.h p.1*a.h p.2*(pairAmp (g p.1) (g p.2)).im else 0) /
    rimDenominator T i a = (2/T.K i)*d + (∫ p, returnedRimResidual S P a β p) / rimDenominator T i a
  rw [integral_congr_ae (Filter.Eventually.of_forall he),
    integral_add ((installed_linear_integrable (T := T) i hi r).const_mul d) hR, integral_const_mul, add_div]
  have h := installed_signed_ruler (T := T) i hi r
  change T.K i / 2 * (∫ p, f p) = rimDenominator T i a at h
  have hIntegral : (∫ p, f p) = (2/T.K i) * rimDenominator T i a := by
    calc
      _ = (2/T.K i) * (T.K i / 2 * (∫ p, f p)) := by field_simp [hk]
      _ = _ := by rw [h]
  rw [hIntegral]
  congr 1
  field_simp [hk, hD, show rimDenominator T i a ≠ 0 from hD]

/-- The divided real phase pair of the original two rim arms. -/
def rimPhasePair (S : History → Tangent) (T : PilotPlan w P N L C) (r : Record)
    (β : Param) : Param :=
  (Canonical.Stations.phase S P (T.arms 0 r) β / rimDenominator T 0 (T.arms 0 r),
    Canonical.Stations.phase S P (T.arms 1 r) β / rimDenominator T 1 (T.arms 1 r))

/-- The whole rim objective survives the padding after arming and observing both words. -/
theorem rim_fit_eq_padded (r : Record) (β : Param) :
    fit S T (prefixRecord r 2) 0 1 β = fit S T r 0 1 β := by
  have h₀ := rim_arm_eq_padded (T := T) 0 (by decide) r
  have h₁ := rim_arm_eq_padded (T := T) 1 (by decide) r
  simp only [fit, Canonical.Stations.phaseRead, h₀, h₁]
  have h₀' : prefixRecord r 2 0 = r 0 := rfl
  have h₁' : prefixRecord r 2 1 = r 1 := rfl
  rw [h₀', h₁']

/-- The phase comparison in the canonical calibration is already on
the original divided pair and on the full prior. -/
theorem calibrated_rim_value {ε : ℝ} (cal : Calibrated S T ε) (r : Record) (β : P.box) :
    ‖rimPhasePair S T r β.val - faceSlopes (P.D β.val).g b‖ ≤ ε := by
  obtain ⟨_, _, _, hArm, _⟩ := cal
  have h₀ := ((hArm 0 r).2.2.2.2 (by decide) β).2.2.1
  have h₁ := ((hArm 1 r).2.2.2.2 (by decide) β).2.2.1
  rw [Prod.norm_def]
  apply max_le
  · simpa [rimPhasePair, rim, Real.norm_eq_abs, Canonical.Stations.phase] using h₀
  · simpa [rimPhasePair, rim, Real.norm_eq_abs, Canonical.Stations.phase] using h₁

/-- Transfer a divided value bound and a uniform parameter Hessian for
the difference to the center face-slope comparison. The second term
prices the variation of the reference derivative across the given prior. -/
theorem divided_rim_derivative_compare (r : Record) {δ ε M J : ℝ}
    (hδ : 0 < δ) (hδR : δ ≤ P.radius) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (smooth : let F := fun β => rimPhasePair S T r β - faceSlopes (P.D β).g b
     ∀ β ∈ P.box, DifferentiableAt ℝ F β)
    (smoothD : let F := fun β => rimPhasePair S T r β - faceSlopes (P.D β).g b
     ∀ β ∈ P.box, DifferentiableAt ℝ (fderiv ℝ F) β)
    (value : let F := fun β => rimPhasePair S T r β - faceSlopes (P.D β).g b
     ∀ β ∈ P.box, ‖F β‖ ≤ ε)
    (hessian : let F := fun β => rimPhasePair S T r β - faceSlopes (P.D β).g b
     ∀ β ∈ P.box, ‖fderiv ℝ (fderiv ℝ F) β‖ ≤ M)
    (reference : ∀ β ∈ P.box, ‖fderiv ℝ (fun β => faceSlopes (P.D β).g b) β -
      fderiv ℝ (fun β => faceSlopes (P.D β).g b) P.center‖ ≤ J)
    {β : Param} (hβ : β ∈ P.box) :
    ‖fderiv ℝ (rimPhasePair S T r) β - fderiv ℝ (fun β => faceSlopes (P.D β).g b) P.center‖ ≤
      2*ε/δ + 2*M*δ + J := by
  dsimp only at smooth smoothD value hessian
  let A : Param → Param := fun β => faceSlopes (P.D β).g b
  let F := fun β => rimPhasePair S T r β - A β
  have h := derivative_bound_of_value_on_closedBall hδ hδR hε hM smooth smoothD value hessian hβ
  have hA : DifferentiableAt ℝ A β := (P.fullRank β hβ).1
  have hs : DifferentiableAt ℝ F β := smooth β hβ
  have hR : DifferentiableAt ℝ (rimPhasePair S T r) β := by
    have he : F + A = rimPhasePair S T r := by
      funext v
      change rimPhasePair S T r v - A v + A v = _
      exact sub_add_cancel _ _
    rw [← he]
    exact hs.add hA
  change ‖fderiv ℝ F β‖ ≤ _ at h
  have hDeriv : fderiv ℝ F β = fderiv ℝ (rimPhasePair S T r) β - fderiv ℝ A β :=
    (hR.hasFDerivAt.sub hA.hasFDerivAt).fderiv
  rw [hDeriv] at h
  exact (norm_sub_triangle (fderiv ℝ (rimPhasePair S T r) β) (fderiv ℝ A β)
    (fderiv ℝ A P.center)).trans (add_le_add h (reference β hβ))


/-- A value comparison for the zero-date signed shell and the divided
ordered return remainder combines additively in the installed units. -/
theorem divided_phase_error_of_shell (i : Fin 6) (hi : i.val < 2) (r : Record)
    (β : Param) (hk : T.K i ≠ 0) (hD : rimDenominator T i (T.arms i r) ≠ 0)
    (hR : Integrable (returnedRimResidual S P (T.arms i r) β) volume)
    {target εshell εreturn : ℝ}
    (shell : ‖ScalarModel.Stations.slope (returnedAxis S P (T.arms i r) β) (T.K i) - target‖ ≤ εshell)
    (returned : ‖(∫ p, returnedRimResidual S P (T.arms i r) β p) /
      rimDenominator T i (T.arms i r)‖ ≤ εreturn) :
    ‖Canonical.Stations.phase S P (T.arms i r) β / rimDenominator T i (T.arms i r) - target‖ ≤
      εshell + εreturn := by
  rw [divided_phase_eq_slope_add i hi r β hk hD hR]
  calc
    _ = ‖(ScalarModel.Stations.slope (returnedAxis S P (T.arms i r) β) (T.K i) - target) +
        (∫ p, returnedRimResidual S P (T.arms i r) β p) / rimDenominator T i (T.arms i r)‖ := by
      congr 1
      ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add shell returned)

end QG.Scalar.Laboratory.PilotRimPhaseComparison
