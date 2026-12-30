import QG.Scalar.Measurements.Survey.Apparatus.PilotRadialArrivalLipschitz

/-! The closed exterior of an incoming characteristic before its vertex. -/

noncomputable section
open Set
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Laboratory.NativePilotAdmission
open QG.ScalarModel QG.Scalar.Fields
open private positive_of_differential_lower_bound from QG.Scalar.Measurements.Survey.Apparatus.PilotRadialArrivalBarrier

private theorem nonpos_of_differential_upper_bound {f : ℝ → ℝ} {K : ℝ}
    (hc : Continuous f) (h0 : f 0 ≤ 0)
    (hD : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < f s →
      ∃ j, HasDerivAt f j s ∧ j ≤ K * f s) : f 1 ≤ 0 := by
  by_contra! h1
  let g (s : ℝ) := f (1-s)
  have hgc : Continuous g := hc.comp (continuous_const.sub continuous_id)
  have h1' : 0 < g 0 := by simpa [g] using h1
  have h := positive_of_differential_lower_bound (K := K) hgc h1' (by
    intro s hs hgs
    have ht : 1-s ∈ Ioo (0:ℝ) 1 :=
      ⟨sub_pos.mpr hs.2,sub_lt_self _ hs.1⟩
    obtain ⟨j,hj,hj'⟩ := hD _ ht hgs
    have hAff : HasDerivAt (fun r : ℝ => 1-r) (-1) s := by
      simpa only [neg_one_mul] using (hasDerivAt_id' s).const_sub (1 : ℝ)
    refine ⟨-j,?_,neg_le_neg hj'⟩
    simpa only [g,neg_one_mul,smul_eq_mul,Function.comp_def] using hj.scomp s hAff)
  exact (not_le_of_gt (by simpa [g] using h : 0 < f 0)) h0

/-- Before the axis of the same incoming cone, a future causal chain
preserves the closed exterior. Squared radius incorporates tangents
through the spatial axis without differentiating the norm there. -/
theorem pilotRadialADM_incoming_closedExterior {g : Metric4} {a b m : ℝ}
    {ψ N V : ℝ × ℝ → ℝ} {R : ℝ → ℝ} (hm : 0 < m)
    (hMetric : ∀ t ∈ Icc a b, ∀ y : Space3, 0 < ‖y‖ →
      g (t,y) = pilotRadialADM (ψ (t,‖y‖)) (N (t,‖y‖)) (V (t,‖y‖)) (grazingUnitRadius y))
    (hψ : ∀ t ∈ Icc a b, ∀ r > 0, 0 < ψ (t,r))
    (hN : ∀ t ∈ Icc a b, ∀ r > 0, 0 < N (t,r))
    (hPos : ∀ t ∈ Icc a b, m ≤ R t)
    (hCont : Continuous R)
    (hRay : ∀ t ∈ Icc a b,
      HasDerivAt R (-(N (t,R t) / ψ (t,R t)^2 + V (t,R t))) t)
    (hSpeed : ∀ M > 0, ∃ L ≥ 0, ∀ t ∈ Icc a b, ∀ r ∈ Icc (0 : ℝ) (R t),
      R t ≤ M →
      2*r*(N (t,r) / ψ (t,r)^2 + V (t,r)) -
        2*R t*(N (t,R t) / ψ (t,R t)^2 + V (t,R t)) ≤ L * (R t - r))
    {p q : Four} (h : Reaches g (Icc a b) p q) (hp : 0 ≤ R p.1) (hpR : R p.1 ≤ ‖p.2‖)
    (hq : q.1 ∈ Icc a b) : R q.1 ≤ ‖q.2‖ := by
  let S (t r : ℝ) := N (t,r) / ψ (t,r)^2 + V (t,r)
  let F (p : Four) := R p.1 ^ 2 - ‖p.2‖ ^ 2
  have hFp : F p ≤ 0 := sub_nonpos.mpr (pow_le_pow_left₀ hp hpR 2)
  have hFq : F q ≤ 0 := by
    induction h with
    | refl => exact hFp
    | @tail u v _ huv ih =>
      have hu : u.1 ∈ Icc a b := by
        obtain ⟨f,hf₀,_,_,hf⟩ := huv
        simpa only [hf₀] using (hf 0 ⟨le_rfl,zero_le_one⟩).1
      obtain ⟨f,hf₀,hf₁,hf,hc⟩ := huv
      let D := F ∘ f
      have hDc : Continuous D :=
        ((hCont.comp hf.continuous.fst).pow 2).sub (hf.continuous.snd.norm.pow 2)
      have hD₀ : D 0 ≤ 0 := by simpa only [D,Function.comp_apply,hf₀] using ih hu
      obtain ⟨M₀,hM₀⟩ := isCompact_Icc.bddAbove_image
        (hCont.comp hf.continuous.fst).continuousOn
      let M := max 1 M₀
      obtain ⟨L,hL,hLips⟩ := hSpeed M (zero_lt_one.trans_le (le_max_left _ _))
      have hTimeC : Continuous (fun s => (deriv f s).1) := hf.continuous_deriv_one.fst
      obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hTimeC.continuousOn
      have hD₁ := nonpos_of_differential_upper_bound (K := L/m*B) hDc hD₀ (by
        intro s hs hDs
        have hs' := Ioo_subset_Icc_self hs
        obtain ⟨hDate,hTime,hCausal⟩ := hc s hs'
        let t := (f s).1
        let y := (f s).2
        let r := ‖y‖
        let w := deriv f s
        have hVel : HasDerivAt f w s := (hf.differentiable one_ne_zero s).hasDerivAt
        have hSD : HasDerivAt (fun j => ‖(f j).2‖ ^ 2) (2 * ⟪y,w.2⟫_ℝ) s := by
          have hv : HasDerivAt (fun j => (f j).2) w.2 s := hVel.snd
          exact hv.norm_sq
        have hRD := (hRay _ hDate).scomp s hVel.fst
        have hR : 0 < R t := hm.trans_le (hPos _ hDate)
        have hr : 0 ≤ r := norm_nonneg _
        have hDr : 0 < R t ^ 2 - r ^ 2 := hDs
        have hrR : r ≤ R t := ((sq_lt_sq₀ hr hR.le).mp (sub_pos.mp hDr)).le
        have hMin : -(2*r*S t r)*w.1 ≤ 2 * ⟪y,w.2⟫_ℝ := by
          rcases hr.eq_or_lt with hz | hn
          · have hy : y = 0 := norm_eq_zero.mp hz.symm
            rw [← hz,hy]
            simp
          have hz := norm_pos_iff.mp hn
          change metricPair (g (t,y)) w w ≤ 0 at hCausal
          rw [hMetric _ hDate _ hn] at hCausal
          have h := (pilotRadialADM_causal_radialSpeed (hψ _ hDate _ hn)
            (hN _ hDate _ hn) (grazingUnitRadius_norm hz) hTime hCausal).1
          have hyEq : r • grazingUnitRadius y = y := by
            rw [grazingUnitRadius,smul_smul,show ‖y‖ = r from rfl,mul_inv_cancel₀ hn.ne',one_smul]
          have hW := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*r by positivity)
          have hInner : r * ⟪grazingUnitRadius y,w.2⟫_ℝ = ⟪y,w.2⟫_ℝ := by
            rw [← real_inner_smul_left,hyEq]
          change (2*r) * (-(S t r) * w.1) ≤ (2*r) * ⟪grazingUnitRadius y,w.2⟫_ℝ at hW
          nlinarith only [hW,hInner]
        have hRUpper : R t ≤ M := (hM₀ ⟨s,hs',rfl⟩).trans (le_max_right _ _)
        have hLip := hLips t hDate r ⟨hr,hrR⟩ hRUpper
        have hRadFactor : m * (R t - r) ≤ R t ^ 2 - r ^ 2 := by
          have := mul_le_mul_of_nonneg_right (show m ≤ R t + r by
            exact (hPos _ hDate).trans (le_add_of_nonneg_right hr)) (sub_nonneg.mpr hrR)
          nlinarith only [this]
        have hGap : L * (R t - r) ≤ L/m * (R t ^ 2 - r ^ 2) := by
          rw [div_mul_eq_mul_div]
          exact (le_div_iff₀ hm).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hRadFactor hL])
        have h1 := mul_le_mul_of_nonneg_right (hLip.trans hGap) hTime
        have h2 := mul_le_mul_of_nonneg_left (hB ⟨s,hs',rfl⟩)
          (mul_nonneg (div_nonneg hL hm.le) hDr.le)
        refine ⟨_,(hRD.pow 2).sub hSD,?_⟩
        change 2 * R t ^ (2-1) * (w.1 * -S t (R t)) - 2 * ⟪y,w.2⟫_ℝ ≤ _
        norm_num only [Nat.reduceSub,pow_one]
        dsimp only [D,Function.comp_apply,F]
        have h3 : L/m * (R t^2-r^2) * B = L/m * B * (R t^2-r^2) := by ring
        exact (show 2 * R t * (w.1 * -S t (R t)) - 2 * ⟪y,w.2⟫_ℝ ≤
          (2*r*S t r - 2*R t*S t (R t))*w.1 by nlinarith only [hMin]).trans (h1.trans (h2.trans_eq h3)))
      simpa only [D,Function.comp_apply,hf₁] using hD₁
  exact (sq_le_sq₀ (hm.le.trans (hPos _ hq)) (norm_nonneg _)).mp (sub_nonpos.mp hFq)

end QG.Scalar.Laboratory.NativePilotAdmission
