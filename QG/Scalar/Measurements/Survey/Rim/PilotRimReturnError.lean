import QG.Scalar.Measurements.Survey.Apparatus.PilotRimPhaseComparison

/-! The ordered rim remainder on the support of the installed pulse. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical QG.Canonical.Stations Filter MeasureTheory Set
open QG.ScalarModel.Stations (Record)
open QG.Scalar.Laboratory.PilotRimPhaseComparison

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H}

private theorem rimReturn_origin_derivative {f : ℝ × ℝ → ℝ}
    (hf : DifferentiableAt ℝ f 0) (hSkew : ∀ s t, f (t,s) = -f (s,t)) (p : ℝ × ℝ) :
    fderiv ℝ f 0 p = (p.2-p.1) * deriv (fun t => f (0,t)) 0 := by
  let D := fderiv ℝ f 0
  have hFirst : HasDerivAt (fun t => f (t,0)) (D (1,0)) 0 := by
    simpa only [D, Function.comp_def] using hf.hasFDerivAt.comp_hasDerivAt (0:ℝ) (f := fun t => (t,0))
      ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ)))
  have hSecond : HasDerivAt (fun t => f (0,t)) (D (0,1)) 0 := by
    simpa only [D, Function.comp_def] using hf.hasFDerivAt.comp_hasDerivAt (0:ℝ)
      ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hasDerivAt_id' (0:ℝ)))
  have hNegDeriv : HasDerivAt (fun t => f (t,0)) (-D (0,1)) 0 := by
    rw [show (fun t => f (t,0)) = -(fun t => f (0,t)) from funext (hSkew 0)]
    exact hSecond.neg
  have hNeg : D (1,0) = -D (0,1) := hFirst.unique hNegDeriv
  have hSplit : p.1 • ((1:ℝ), (0:ℝ)) + p.2 • ((0:ℝ), (1:ℝ)) = p := by
    ext <;> simp
  change D p = _
  calc
    D p = D (p.1 • (1,0) + p.2 • (0,1)) := congrArg D hSplit.symm
    _ = _ := by
      rw [map_add, map_smul, map_smul, hNeg, hSecond.deriv]
      simp only [smul_eq_mul]
      ring

/-- The chronological residual keeps its original signed linear term.
The two-date Hessian is needed only on the square containing the pulse support. -/
theorem pilotRimReturnError (S : History → Tangent) {L : ℝ}
    (a : Arm w L) (β : Param) (hStart : 0 ≤ a.start) {M : ℝ} (hM : 0 ≤ M) :
    let g := returnedAxis S P a β
    let f := fun p : ℝ × ℝ => (pairAmp (g p.1) (g p.2)).im
    let U := Icc (0:ℝ) a.stop ×ˢ Icc (0:ℝ) a.stop
    (∀ t, Amplitude (g t)) →
    (∀ p ∈ U, DifferentiableAt ℝ f p ∧ DifferentiableAt ℝ (fderiv ℝ f) p ∧
      ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ M) →
    Integrable (returnedRimResidual S P a β) volume ∧
    ‖∫ p, returnedRimResidual S P a β p‖ ≤ 2*M*a.stop^2*(∫ t, |a.h t|)^2 := by
  intro g f U _ hSmooth
  have hStop : 0 ≤ a.stop := hStart.trans a.forward.le
  have hU : Convex ℝ U := (convex_Icc _ _).prod (convex_Icc _ _)
  have hUmeas : MeasurableSet U := measurableSet_Icc.prod measurableSet_Icc
  have hOrigin : (0 : ℝ × ℝ) ∈ U :=
    ⟨⟨le_rfl, hStop⟩, ⟨le_rfl, hStop⟩⟩
  have hSkew (s t : ℝ) : f (t,s) = -f (s,t) := by
    change (pairAmp (g t) (g s)).im = -(pairAmp (g s) (g t)).im
    rw [← pair_conj (g s) (g t), Complex.conj_im]
  let D := fderiv ℝ f 0
  let R (p : ℝ × ℝ) := f p - D p
  have hLinear (p : ℝ × ℝ) : D p = (p.2-p.1) * deriv (fun t => f (0,t)) 0 :=
    rimReturn_origin_derivative (hSmooth 0 hOrigin).1 hSkew p
  have hR₀ : R 0 = 0 := by
    have hf₀ : f (0,0) = 0 := by linarith [hSkew 0 0]
    change f (0,0) - D 0 = 0
    rw [hf₀, map_zero, sub_zero]
  have hNorm (p : ℝ × ℝ) (hp : p ∈ U) : ‖p‖ ≤ a.stop := by
    rw [Prod.norm_def, Real.norm_of_nonneg hp.1.1, Real.norm_of_nonneg hp.2.1]
    exact max_le hp.1.2 hp.2.2
  have hDerivR (p : ℝ × ℝ) (hp : p ∈ U) : HasFDerivAt R (fderiv ℝ f p - D) p :=
    (hSmooth p hp).1.hasFDerivAt.sub D.hasFDerivAt
  have hDerivBound (p : ℝ × ℝ) (hp : p ∈ U) : ‖fderiv ℝ R p‖ ≤ M*a.stop := by
    rw [(hDerivR p hp).fderiv]
    have hLip := hU.norm_image_sub_le_of_norm_fderiv_le
      (fun q hq => (hSmooth q hq).2.1) (fun q hq => (hSmooth q hq).2.2) hOrigin hp
    rw [sub_zero] at hLip
    exact hLip.trans (mul_le_mul_of_nonneg_left (hNorm p hp) hM)
  have hRbound (p : ℝ × ℝ) (hp : p ∈ U) : ‖R p‖ ≤ M*a.stop^2 := by
    have h := hU.norm_image_sub_le_of_norm_fderiv_le
      (fun q hq => (hDerivR q hq).differentiableAt) hDerivBound hOrigin hp
    rw [hR₀, sub_zero, sub_zero] at h
    calc
      _ ≤ (M*a.stop) * ‖p‖ := h
      _ ≤ (M*a.stop) * a.stop :=
        mul_le_mul_of_nonneg_left (hNorm p hp) (mul_nonneg hM hStop)
      _ = _ := by ring
  have hPulseCont : Continuous a.h := (a.valid.1 0).continuous
  have hPulseInt : Integrable a.h volume :=
    hPulseCont.integrable_of_hasCompactSupport
      (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) a.valid.2.1)
  have hOutside (t : ℝ) (ht : t ∉ Icc (0:ℝ) a.stop) : a.h t = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    obtain ⟨h₁, h₂⟩ := a.valid.2.1 hs
    exact ht ⟨hStart.trans h₁, h₂⟩
  have hOutsidePair {p : ℝ × ℝ} (hp : p ∉ U) : a.h p.1 * a.h p.2 = 0 := by
    by_cases h₁ : p.1 ∈ Icc (0:ℝ) a.stop
    · rw [hOutside p.2 (fun h₂ => hp ⟨h₁,h₂⟩), mul_zero]
    · rw [hOutside p.1 h₁, zero_mul]
  let R₀ := U.piecewise R (fun _ => 0)
  have hR₀Meas : Measurable R₀ :=
    (show ContinuousOn R U from fun p hp => (hDerivR p hp).continuousAt.continuousWithinAt)
      |>.measurable_piecewise continuousOn_const hUmeas
  have hResidual :
      returnedRimResidual S P a β = fun p =>
        if p.2 < p.1 then a.h p.1*a.h p.2*R₀ p else 0 := by
    funext p
    change (if p.2 < p.1 then
      a.h p.1*a.h p.2*(f p - (p.2-p.1)*deriv (fun t => f (0,t)) 0) else 0) = _
    rw [← hLinear p]
    by_cases hp : p ∈ U
    · simp only [R₀, piecewise_eq_of_mem _ _ _ hp, R]
    · simp only [hOutsidePair hp, zero_mul]
  have hResidualMeas : Measurable (returnedRimResidual S P a β) := by
    rw [hResidual]
    exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      (((hPulseCont.measurable.comp measurable_fst).mul
        (hPulseCont.measurable.comp measurable_snd)).mul hR₀Meas) measurable_const
  let B := 2*M*a.stop^2
  let major (p : ℝ × ℝ) := B * (|a.h p.1| * |a.h p.2|)
  have hMajor : Integrable major volume := (hPulseInt.abs.mul_prod hPulseInt.abs).const_mul B
  have hRB (p : ℝ × ℝ) : ‖R₀ p‖ ≤ B := by
    by_cases hp : p ∈ U
    · dsimp only [R₀]
      rw [piecewise_eq_of_mem _ _ _ hp]
      exact (hRbound p hp).trans (by dsimp only [B]; nlinarith [mul_nonneg hM (sq_nonneg a.stop)])
    · dsimp only [R₀]
      rw [piecewise_eq_of_notMem _ _ _ hp, norm_zero]
      dsimp only [B]
      positivity
  have hDom (p : ℝ × ℝ) : ‖returnedRimResidual S P a β p‖ ≤ major p := by
    rw [hResidual]
    change ‖(if p.2 < p.1 then a.h p.1*a.h p.2*R₀ p else 0)‖ ≤ major p
    split
    · rw [norm_mul, norm_mul, Real.norm_eq_abs (a.h p.1), Real.norm_eq_abs (a.h p.2)]
      exact (mul_le_mul_of_nonneg_left (hRB p) (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq
        (mul_comm _ _)
    · rw [norm_zero]
      dsimp only [major, B]
      positivity
  refine ⟨hMajor.mono' hResidualMeas.aestronglyMeasurable (Eventually.of_forall hDom), ?_⟩
  calc
    _ ≤ ∫ p, major p := norm_integral_le_of_norm_le hMajor (Eventually.of_forall hDom)
    _ = _ := by
      dsimp only [major]
      rw [integral_const_mul, Measure.volume_eq_prod (α := ℝ) (β := ℝ),
        integral_prod_mul (fun t => |a.h t|) (fun t => |a.h t|), ← pow_two (∫ t, |a.h t|)]

end QG.Scalar.Measurements.Stations
