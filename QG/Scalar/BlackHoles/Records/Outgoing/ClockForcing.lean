import QG.Scalar.BlackHoles.Records.Outgoing.ClockWork

/-! Residual forcing for the actual total spectral group of the autonomous engine. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Interval
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition
open QG.Spectral (selfAdjointGraph)
open QG.Canonical.BH.Driven (poweredGraph)

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {E : Base x d R}
variable (Y : Engine E)

private theorem autonomous_evolution_add (s t : ℝ) (v : Y.H.E) :
    Y.evolution s (Y.evolution t v) = Y.evolution (s + t) v := by
  rw [Y.wait s _, Y.wait t _, Y.wait (s + t) _, boundedMul _ (forwardBB _ _) (forwardBB _ _)]
  simp only [forwardWave, neg_add, div_one, waveAdd]

private theorem autonomous_evolution_zero (v : Y.H.E) : Y.evolution 0 v = v := by
  rw [Y.wait, forwardWave, neg_zero, zero_div, waveZero, boundedOne]

private theorem autonomous_evolution_strong (v : Y.H.E) :
    Continuous (fun t : ℝ => Y.evolution t v) := by
  let := Y.total.finite v
  apply continuous_iff_continuousAt.mpr
  intro t
  change Tendsto (fun s : ℝ => Y.evolution s v) (𝓝 t) (𝓝 (Y.evolution t v))
  simp_rw [Y.wait, boundedEval _ (forwardBB _ _)]
  let rep := (fromSpectral Y.total).repr v
  apply (rep.iso.continuous.tendsto _).comp
  refine sqDominated (μ := Y.total.law v) (fun s => bbLp _ (forwardBB 1 s)) (bbLp _ (forwardBB 1 t))
    (integrable_const (4 : ℝ)) ?_ ?_
  · refine Eventually.of_forall fun s => ae_of_all _ fun e => ?_
    have h := norm_sub_le (forward 1 s e) (forward 1 t e)
    rw [forwardNorm, forwardNorm] at h
    nlinarith [norm_nonneg (forward 1 s e - forward 1 t e)]
  · exact ae_of_all _ fun e =>
      (show Continuous (fun s : ℝ => forward 1 s e) by unfold forward; fun_prop).tendsto t

private theorem autonomous_evolution_joint :
    Continuous (fun p : ℝ × Y.H.E => Y.evolution p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  change Tendsto (fun q : ℝ × Y.H.E => Y.evolution q.1 q.2) (𝓝 p)
    (𝓝 (Y.evolution p.1 p.2))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hf := tendsto_iff_norm_sub_tendsto_zero.mp (continuous_snd.tendsto p)
  have hg : Tendsto (fun q : ℝ × Y.H.E => ‖Y.evolution q.1 p.2 - Y.evolution p.1 p.2‖)
      (𝓝 p) (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp
    (((autonomous_evolution_strong Y p.2).comp continuous_fst).tendsto p)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) (by simpa only [add_zero] using hf.add hg)
  calc
    ‖Y.evolution q.1 q.2 - Y.evolution p.1 p.2‖ ≤
        ‖Y.evolution q.1 q.2 - Y.evolution q.1 p.2‖ +
        ‖Y.evolution q.1 p.2 - Y.evolution p.1 p.2‖ := by
      simpa only [sub_add_sub_cancel] using
        norm_add_le (Y.evolution q.1 q.2 - Y.evolution q.1 p.2)
          (Y.evolution q.1 p.2 - Y.evolution p.1 p.2)
    _ = _ := by rw [← map_sub, LinearIsometryEquiv.norm_map]

private theorem autonomous_evolution_intervalIntegrable {r : ℝ → Y.H.E} {a b t : ℝ}
    (hr : IntervalIntegrable r volume a b) :
    IntervalIntegrable (fun s => Y.evolution (t - s) (r s)) volume a b := by
  rw [intervalIntegrable_iff] at hr ⊢
  exact Integrable.mono hr ((autonomous_evolution_joint Y).comp_aestronglyMeasurable
    ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk hr.aestronglyMeasurable))
    (ae_of_all _ fun s => ((Y.evolution (t - s)).norm_map (r s)).le)

private theorem autonomous_rotated_hasDerivAt {φ : ℝ → Y.H.E} {v w r : Y.H.E}
    {t s : ℝ} (hd : HasDerivAt φ v s) (hg : Graph Y.total.operator (φ s) w)
    (hr : r = Complex.I • v - w) :
    HasDerivAt (fun q => Y.evolution (t - q) (φ q))
      (-Complex.I • Y.evolution (t - s) r) s := by
  have harg : HasDerivAt (fun q : ℝ => t - q) (-1) s := by
    have h := (hasDerivAt_const s t).sub (hasDerivAt_id' s)
    rw [zero_sub] at h
    exact h
  have hfix := (autonomous_evolution_hasDerivAt Y hg (t - s)).scomp s harg
  have hfix' : HasDerivAt (fun q : ℝ => Y.evolution (t - q) (φ s))
      (Complex.I • Y.evolution (t - s) w) s := by
    simp only [Function.comp_def, neg_smul, one_smul, neg_neg] at hfix
    exact hfix
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd hfix' ⊢
  have ht : Tendsto (fun q : ℝ => t - (s + q)) (𝓝[≠] (0 : ℝ)) (𝓝 (t - s)) := by
    have hc : Continuous (fun q : ℝ => t - (s + q)) := by fun_prop
    simpa only [add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hm := ((autonomous_evolution_joint Y).tendsto (t - s, v)).comp (ht.prodMk_nhds hd)
  have he (q : ℝ) :
      q⁻¹ • (Y.evolution (t - (s + q)) (φ (s + q)) - Y.evolution (t - s) (φ s)) =
        Y.evolution (t - (s + q)) (q⁻¹ • (φ (s + q) - φ s)) +
          q⁻¹ • (Y.evolution (t - (s + q)) (φ s) - Y.evolution (t - s) (φ s)) := by
    simp only [← Complex.coe_smul, map_smul, map_sub, smul_sub]
    abel
  simp_rw [he]
  have hr' :
      -Complex.I • Y.evolution (t - s) r =
        Y.evolution (t - s) v + Complex.I • Y.evolution (t - s) w := by
    rw [hr, map_sub, map_smul, smul_sub, smul_smul, neg_mul, Complex.I_mul_I, neg_neg,
      one_smul, neg_smul, sub_neg_eq_add]
  rw [hr']
  exact hm.add hfix'

/-- The actual solution minus the comparison equals the propagated initial
error plus the integrated rotated residual `i ∂ₜ φ - H φ`. -/
theorem autonomous_residual_identity {φ φ' Hφ r : ℝ → Y.H.E} {v : Y.H.E} {t : ℝ}
    (ht : 0 ≤ t)
    (hd : ∀ s ∈ Set.Icc 0 t, HasDerivAt φ (φ' s) s)
    (hg : ∀ s ∈ Set.Icc 0 t, Graph Y.total.operator (φ s) (Hφ s))
    (he : ∀ s ∈ Set.Icc 0 t, r s = Complex.I • φ' s - Hφ s)
    (hr : IntervalIntegrable r volume 0 t) :
    Y.evolution t v - φ t =
      Y.evolution t (v - φ 0) + Complex.I • (∫ s in 0..t, Y.evolution (t - s) (r s)) := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (f := fun s => Y.evolution (t - s) (φ s))
    (f' := fun s => -Complex.I • Y.evolution (t - s) (r s))
    (fun s hs => by
      rw [Set.uIcc_of_le ht] at hs
      exact autonomous_rotated_hasDerivAt Y (hd s hs) (hg s hs) (he s hs))
    ((autonomous_evolution_intervalIntegrable Y hr).smul (-Complex.I))
  rw [intervalIntegral.integral_smul, sub_self, autonomous_evolution_zero, sub_zero] at hi
  rw [neg_smul] at hi
  have hI := congrArg Neg.neg hi
  simp only [neg_neg, neg_sub] at hI
  rw [map_sub, hI]
  abel

/-- The unweighted forcing estimate preserves the coefficient one both for
the initial error and for the integral of the residual norm. -/
theorem autonomous_residual_bound {φ φ' Hφ r : ℝ → Y.H.E} {v : Y.H.E} {t : ℝ}
    (ht : 0 ≤ t)
    (hd : ∀ s ∈ Set.Icc 0 t, HasDerivAt φ (φ' s) s)
    (hg : ∀ s ∈ Set.Icc 0 t, Graph Y.total.operator (φ s) (Hφ s))
    (he : ∀ s ∈ Set.Icc 0 t, r s = Complex.I • φ' s - Hφ s)
    (hr : IntervalIntegrable r volume 0 t) :
    ‖Y.evolution t v - φ t‖ ≤ ‖v - φ 0‖ + ∫ s in 0..t, ‖r s‖ := by
  rw [autonomous_residual_identity Y ht hd hg he hr]
  apply (norm_add_le _ _).trans
  rw [LinearIsometryEquiv.norm_map, norm_smul, Complex.norm_I, one_mul]
  have hb := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun s => Y.evolution (t - s) (r s)) ht
  simp only [LinearIsometryEquiv.norm_map] at hb
  exact add_le_add_right hb _

private theorem autonomous_evolution_move (s t : ℝ) (u v : Y.H.E) :
    ⟪Y.evolution (s - t) u, v⟫_ℂ = ⟪u, Y.evolution (t - s) v⟫_ℂ := by
  rw [← (Y.evolution (t - s)).inner_map_map, autonomous_evolution_add,
    show t - s + (s - t) = 0 by ring, autonomous_evolution_zero]

/-- Integration by parts against the actual self-adjoint total graph gives
the generator value of the forcing integral. The residual itself need not
belong to the total operator domain. -/
theorem autonomous_residual_integral_graph {r r' : ℝ → Y.H.E} {t : ℝ}
    (ht : 0 ≤ t) (hd : ∀ s ∈ Set.Icc 0 t, HasDerivAt r (r' s) s)
    (hr : IntervalIntegrable r volume 0 t) (hr' : IntervalIntegrable r' volume 0 t) :
    Graph Y.total.operator (Complex.I • (∫ s in 0..t, Y.evolution (t - s) (r s)))
      (r t - Y.evolution t (r 0) - ∫ s in 0..t, Y.evolution (t - s) (r' s)) := by
  apply (selfAdjointGraph (Y.total.real id measurable_id) _ _).mpr
  intro u w hu
  let F (s : ℝ) := Y.evolution (t - s) (r s)
  let G (s : ℝ) := Y.evolution (t - s) (r' s)
  have hF : IntervalIntegrable F volume 0 t := autonomous_evolution_intervalIntegrable Y hr
  have hG : IntervalIntegrable G volume 0 t := autonomous_evolution_intervalIntegrable Y hr'
  have hFi : IntervalIntegrable (fun s => ⟪w, F s⟫_ℂ) volume 0 t :=
    ⟨(innerSL ℂ w).integrable_comp hF.1, (innerSL ℂ w).integrable_comp hF.2⟩
  have hGi : IntervalIntegrable (fun s => ⟪u, G s⟫_ℂ) volume 0 t :=
    ⟨(innerSL ℂ u).integrable_comp hG.1, (innerSL ℂ u).integrable_comp hG.2⟩
  have hder (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
      HasDerivAt (fun q => ⟪Y.evolution (q - t) u, r q⟫_ℂ)
        (Complex.I * ⟪w, F s⟫_ℂ + ⟪u, G s⟫_ℂ) s := by
    have hs' : HasDerivAt (fun q : ℝ => q - t) 1 s :=
      (hasDerivAt_id' s).sub_const t
    have hU := (autonomous_evolution_hasDerivAt Y hu (s - t)).scomp s hs'
    have hU' : HasDerivAt (fun q : ℝ => Y.evolution (q - t) u)
        (-Complex.I • Y.evolution (s - t) w) s := by
      simpa only [one_smul, Function.comp_def] using hU
    have hh := hU'.inner ℂ (hd s hs)
    simp only [inner_smul_left, map_neg, Complex.conj_I, neg_neg,
      autonomous_evolution_move] at hh
    simpa only [F, G, add_comm, autonomous_evolution_move] using hh
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hder s (Set.uIcc_of_le ht ▸ hs)) ((hFi.const_mul Complex.I).add hGi)
  have hiF := (innerSL ℂ w).intervalIntegral_comp_comm hF
  have hiG := (innerSL ℂ u).intervalIntegral_comp_comm hG
  change (∫ s in 0..t, ⟪w, F s⟫_ℂ) = ⟪w, ∫ s in 0..t, F s⟫_ℂ at hiF
  change (∫ s in 0..t, ⟪u, G s⟫_ℂ) = ⟪u, ∫ s in 0..t, G s⟫_ℂ at hiG
  rw [intervalIntegral.integral_add (hFi.const_mul Complex.I) hGi,
    intervalIntegral.integral_const_mul, hiF, hiG, autonomous_evolution_move Y t t,
    autonomous_evolution_move Y 0 t, sub_self, sub_zero, autonomous_evolution_zero] at hi
  have hw : ⟪u, r t - Y.evolution t (r 0) - ∫ s in 0..t, G s⟫_ℂ =
      ⟪w, Complex.I • (∫ s in 0..t, F s)⟫_ℂ := by
    simp only [inner_sub_right, inner_smul_right]
    linear_combination -hi
  simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) hw

/-- The first graph estimate includes the propagated initial generator error,
the two residual endpoint norms and the integral of the residual derivative norm. -/
theorem autonomous_residual_graph_bound {φ φ' Hφ r r' : ℝ → Y.H.E} {v w : Y.H.E} {t : ℝ}
    (ht : 0 ≤ t)
    (hd : ∀ s ∈ Set.Icc 0 t, HasDerivAt φ (φ' s) s)
    (hg : ∀ s ∈ Set.Icc 0 t, Graph Y.total.operator (φ s) (Hφ s))
    (he : ∀ s ∈ Set.Icc 0 t, r s = Complex.I • φ' s - Hφ s)
    (hr : IntervalIntegrable r volume 0 t) (hrd : ∀ s ∈ Set.Icc 0 t, HasDerivAt r (r' s) s)
    (hr' : IntervalIntegrable r' volume 0 t) (hinit : Graph Y.total.operator (v - φ 0) w) :
    ∃ z, Graph Y.total.operator (Y.evolution t v - φ t) z ∧
      ‖z‖ ≤ ‖w‖ + (‖r 0‖ + ‖r t‖ + ∫ s in 0..t, ‖r' s‖) := by
  let J := ∫ s in 0..t, Y.evolution (t - s) (r' s)
  have hF := autonomous_residual_integral_graph Y ht hrd hr hr'
  have hz := graphMem.mpr (Y.total.operator.graph.add_mem (graphMem.mp (poweredGraph Y t hinit))
    (graphMem.mp hF))
  rw [← autonomous_residual_identity Y ht hd hg he hr] at hz
  refine ⟨Y.evolution t w + (r t - Y.evolution t (r 0) - J), hz, ?_⟩
  have hJ : ‖J‖ ≤ ∫ s in 0..t, ‖r' s‖ := by
    have hi := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun s => Y.evolution (t - s) (r' s)) ht
    simp only [LinearIsometryEquiv.norm_map] at hi
    exact hi
  calc
    _ ≤ ‖Y.evolution t w‖ + (‖r t - Y.evolution t (r 0)‖ + ‖J‖) :=
      (norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
    _ ≤ _ := by
      rw [LinearIsometryEquiv.norm_map]
      have h0 := norm_sub_le (r t) (Y.evolution t (r 0))
      rw [LinearIsometryEquiv.norm_map] at h0
      linarith only [h0, hJ]

/-- Subtracting the installed bounded tick and control transfers the total
graph bound to the bare generator on the same error vector. -/
theorem autonomous_bare_graph_bound {v w : Y.H.E} (h : Graph Y.total.operator v w) :
    Graph Y.base.operator v (w - clockTick Y v - Y.control v) ∧
      ‖w - clockTick Y v - Y.control v‖ ≤
        ‖w‖ + (‖clockTick Y‖ + ‖Y.control‖) * ‖v‖ := by
  refine ⟨(Y.aut v w).mp h, ?_⟩
  have hp := (clockTick Y).le_opNorm v
  have hc := Y.control.le_opNorm v
  have hw := norm_sub_le w (clockTick Y v)
  calc
    _ ≤ ‖w - clockTick Y v‖ + ‖Y.control v‖ := norm_sub_le _ _
    _ ≤ _ := by rw [add_mul]; linarith only [hp, hc, hw]

end QG.Scalar.Records
