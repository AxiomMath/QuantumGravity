import QG.Scalar.Measurements.Survey.Apparatus.PilotRadialArrivalSpeed

/-! Future reachability cannot cross into a shrinking incoming null sphere. -/

noncomputable section
open Set
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Laboratory.NativePilotAdmission
open QG.ScalarModel QG.Canonical QG.Scalar.Fields

private theorem positive_of_differential_lower_bound {f : ℝ → ℝ} {K : ℝ}
    (hc : Continuous f) (h0 : 0 < f 0)
    (hD : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < f s →
      ∃ j, HasDerivAt f j s ∧ -(K * f s) ≤ j) : 0 < f 1 := by
  by_contra! h1
  let Z := Icc (0 : ℝ) 1 ∩ {s | f s ≤ 0}
  have hZ : IsCompact Z := isCompact_Icc.inter_right (isClosed_le hc continuous_const)
  obtain ⟨a,ha,hMin⟩ := hZ.exists_isLeast ⟨1,⟨zero_le_one,le_rfl⟩,h1⟩
  have haI : a ∈ Icc (0 : ℝ) 1 := ha.1
  have haf : f a ≤ 0 := ha.2
  have hPos (s : ℝ) (hs : s ∈ Ioo 0 a) : 0 < f s := by
    by_contra! hn
    exact (not_le_of_gt hs.2) (hMin ⟨⟨hs.1.le,hs.2.le.trans haI.2⟩,hn⟩)
  let F (s : ℝ) := Real.exp (K * s) * f s
  have hContinuous : Continuous F := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hc
  have hDerivative (s : ℝ) (hs : s ∈ Ioo 0 a) :
      ∃ j, HasDerivAt F j s ∧ 0 ≤ j := by
    obtain ⟨j,hj,hL⟩ := hD s ⟨hs.1,hs.2.trans_le haI.2⟩ (hPos s hs)
    have hLin : HasDerivAt (fun t : ℝ => K * t) K s := by
      simpa only [mul_one,id_eq] using (hasDerivAt_id s).const_mul K
    refine ⟨_,hLin.exp.mul hj,?_⟩
    have h := mul_nonneg (Real.exp_pos (K*s)).le (show 0 ≤ K * f s + j by linarith only [hL])
    convert h using 1; ring
  have hMono : MonotoneOn F (Icc 0 a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hContinuous.continuousOn
    · intro s hs
      rw [interior_Icc] at hs
      exact (hDerivative s hs).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨_,hd,hh⟩ := hDerivative s hs
      rwa [hd.deriv]
  have h := hMono ⟨le_rfl,haI.1⟩ ⟨haI.1,le_rfl⟩ haI.1
  have hEnd : F a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le haf
  have hStart : F 0 = f 0 := by simp [F]
  exact (not_le_of_gt h0) (hStart ▸ h.trans hEnd)

/-- The strict exterior of a shrinking incoming characteristic is
future invariant on the closed date strip. Every constituent causal
curve uses its own bound for the time derivative, so no parameterization
by a strictly increasing coordinate time is needed. -/
theorem pilotRadialADM_incoming_exterior {g : Metric4} {a b : ℝ}
    {ψ N V : ℝ × ℝ → ℝ} {R : ℝ → ℝ}
    (hMetric : ∀ t ∈ Icc a b, ∀ y : Space3, 0 < ‖y‖ →
      g (t,y) = pilotRadialADM (ψ (t,‖y‖)) (N (t,‖y‖)) (V (t,‖y‖)) (grazingUnitRadius y))
    (hψ : ∀ t ∈ Icc a b, ∀ r > 0, 0 < ψ (t,r))
    (hN : ∀ t ∈ Icc a b, ∀ r > 0, 0 < N (t,r))
    (hPos : ∀ t ∈ Icc a b, 0 ≤ R t)
    (hCont : Continuous R)
    (hRay : ∀ t ∈ Icc a b,
      HasDerivAt R (-(N (t,R t) / ψ (t,R t)^2 + V (t,R t))) t)
    (hSpeed : ∀ M > 0, ∃ L ≥ 0, ∀ t ∈ Icc a b, ∀ r ∈ Icc (R t) M,
      N (t,r) / ψ (t,r)^2 + V (t,r) -
        (N (t,R t) / ψ (t,R t)^2 + V (t,R t)) ≤ L * (r - R t))
    {p q : Four} (h : Reaches g (Icc a b) p q) (hp : R p.1 < ‖p.2‖) :
    R q.1 < ‖q.2‖ := by
  induction h with
  | refl => exact hp
  | @tail m z _ hm ih =>
    obtain ⟨f,h₀,h₁,hf,hc⟩ := hm
    let D (s : ℝ) := ‖(f s).2‖ - R (f s).1
    have hDc : Continuous D := hf.continuous.snd.norm.sub (hCont.comp hf.continuous.fst)
    have hD₀ : 0 < D 0 := by simpa only [D,h₀,sub_pos] using ih
    have hRadC : Continuous (fun s => ‖(f s).2‖) := hf.continuous.snd.norm
    obtain ⟨m₀,hm₀⟩ := isCompact_Icc.bddAbove_image hRadC.continuousOn
    let M := max 1 m₀
    have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
    obtain ⟨L,hL,hSpeedL⟩ := hSpeed M hM
    have hTimeC : Continuous (fun s => (deriv f s).1) := hf.continuous_deriv_one.fst
    obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hTimeC.continuousOn
    have hD₁ : 0 < D 1 := positive_of_differential_lower_bound (K := L*B) hDc hD₀ (by
      intro s hs hsD
      have hs' : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
      obtain ⟨hDate,hTime,hCone⟩ := hc s hs'
      have hR : 0 < ‖(f s).2‖ := (hPos _ hDate).trans_lt (sub_pos.mp hsD)
      have hNonzero := norm_pos_iff.mp hR
      let w := deriv f s
      have hVel : HasDerivAt f w s := (hf.differentiable one_ne_zero s).hasDerivAt
      have hRDer := pilotRadialADM_hasDerivAt_radius hVel hNonzero
      have hRayDer := (hRay _ hDate).scomp s hVel.fst
      rw [show f s = ((f s).1,(f s).2) from rfl, hMetric _ hDate _ hR] at hCone
      have hMin := (pilotRadialADM_causal_radialSpeed (hψ _ hDate _ hR) (hN _ hDate _ hR)
        (grazingUnitRadius_norm hNonzero) hTime hCone).1
      have hRUpper : ‖(f s).2‖ ≤ M :=
        (hm₀ ⟨s,hs',rfl⟩).trans (le_max_right _ _)
      have hS := mul_le_mul_of_nonneg_right
        (hSpeedL _ hDate _ ⟨(sub_pos.mp hsD).le,hRUpper⟩) hTime
      have hSmall := mul_le_mul_of_nonneg_left (hB ⟨s,hs',rfl⟩) (mul_nonneg hL hsD.le)
      refine ⟨_,hRDer.sub hRayDer,?_⟩
      dsimp only [w,D] at *
      simp only [smul_eq_mul]
      nlinarith only [hMin,hS,hSmall])
    simpa only [D,h₁,sub_pos] using hD₁

end QG.Scalar.Laboratory.NativePilotAdmission
