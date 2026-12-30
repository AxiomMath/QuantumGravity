import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedColumns

/-! Strong continuity and signed integrated comparisons in a shifted
free-energy graph. The time window is symmetric, while the product
retains its chronological colour order. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private stone_zero from QG.Scalar.Fields.Returns.Closing.RareReturnStoneTaylor
open private stoneOrbit_continuous graph_apply_i graph_add_pair
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapRotationRemainder

variable {H : Hilbert}

/-- Uniform propagation of a single shifted energy graph with a fixed
unitary line, on the full signed unit interval. -/
def RareReturnOrderedPowerFlow (E : Spectrum H) (U : ℝ → Unitary H H) (p C : ℝ) : Prop :=
  ∀ t ∈ Icc (-1 : ℝ) 1, ∀ {u w}, Graph (E.power p) u w →
    E.graphBound p (U t u) (C * ‖w‖)

/-- The lower applied graph is strongly continuous on a strongly
continuous vector orbit under uniform control of its doubled graph. -/
theorem rareReturn_ordered_powerOrbit {E : Spectrum H} (hE : E.nonnegative)
    {p M N : ℝ} (hp : 0 ≤ p) {s : Set ℝ} {v : ℝ → H.E}
    (hv : ContinuousOn v s)
    (hP : ∀ t ∈ s, E.graphBound p (v t) M)
    (hQ : ∀ t ∈ s, E.graphBound (2*p) (v t) N) :
    ∃ g : ℝ → H.E, ContinuousOn g s ∧
      ∀ t ∈ s, Graph (E.power p) (v t) (g t) ∧ ‖g t‖ ≤ M := by
  classical
  choose y hy hn using hP
  let g (t : ℝ) := if ht : t ∈ s then y t ht else 0
  have hg (t : ℝ) (ht : t ∈ s) : Graph (E.power p) (v t) (g t) ∧ ‖g t‖ ≤ M := by
    simpa only [g, dite_eq_left ht] using And.intro (hy t ht) (hn t ht)
  refine ⟨g, ?_, hg⟩
  intro t ht
  have hcont := hv t ht
  rw [Metric.continuousWithinAt_iff] at hcont ⊢
  intro ε hε
  obtain ⟨z, hz, hzN⟩ := hQ t ht
  have hN := (norm_nonneg z).trans hzN
  have hB : 0 < 2*N+1 := by linarith
  obtain ⟨δ, hδ, hδv⟩ := hcont (ε^2/(2*N+1)) (by positivity)
  refine ⟨δ, hδ, fun r hr hrδ => ?_⟩
  have hsmall : ‖v r - v t‖ < ε^2/(2*N+1) := by
    simpa only [dist_eq_norm] using hδv hr hrδ
  obtain ⟨w, hw, hwN⟩ := hQ r hr
  have h₂ : Graph (E.power (2*p)) (v r-v t) (w-z) :=
    graphMem.mpr ((E.power (2*p)).graph.sub_mem (graphMem.mp hw) (graphMem.mp hz))
  have h₁ : Graph (E.power p) (v r-v t) (g r-g t) :=
    graphMem.mpr ((E.power p).graph.sub_mem (graphMem.mp (hg r hr).1) (graphMem.mp (hg t ht).1))
  have h₀ : Graph (E.power 0) (v r-v t) (v r-v t) := (powerZero E _ _).mpr rfl
  obtain ⟨u, hu, huN⟩ := powerMidpoint hE (show 0 ≤ 2*p by positivity) h₀ h₂
  have hu' : Graph (E.power p) (v r-v t) u := by
    simpa only [show (0+2*p)/2=p by ring] using hu
  rw [graphUnique hu' h₁] at huN
  have hND : ‖w-z‖ ≤ 2*N+1 := by
    calc
      _ ≤ ‖w‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  rw [dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
  calc
    _ ≤ ‖v r-v t‖ * (2*N+1) := huN.trans (mul_le_mul_of_nonneg_left hND (norm_nonneg _))
    _ < ε^2/(2*N+1) * (2*N+1) := mul_lt_mul_of_pos_right hsmall hB
    _ = ε^2 := div_mul_cancel₀ _ hB.ne'

private theorem ordered_signed_interval {b t : ℝ} (hb : |b| ≤ 1) (ht : t ∈ uIcc 0 b) :
    t ∈ Icc (-1 : ℝ) 1 := by
  have h := abs_le.mp hb
  exact ⟨(le_min (by norm_num) h.1).trans ht.1, ht.2.trans (max_le (by norm_num) h.2)⟩

private theorem ordered_signed_reparameterization (b : ℝ) :
    MapsTo (fun t : ℝ => b*t) (Icc 0 1) (uIcc 0 b) := by
  intro t ht
  rcases le_total 0 b with hb | hb
  · rw [uIcc_of_le hb]
    exact ⟨mul_nonneg hb ht.1, by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 hb⟩
  · rw [uIcc_of_ge hb]
    exact ⟨by simpa only [mul_one] using mul_le_mul_of_nonpos_left ht.2 hb,
      mul_nonpos_of_nonpos_of_nonneg hb ht.1⟩

/-- Signed first remainder in the supplied shifted graph. The graph
continuity needed to integrate follows from propagation at two orders. -/
theorem rareReturn_ordered_stone_move {E G : Spectrum H} (hE : E.nonnegative)
    {U : ℝ → Unitary H H} (hU : Stone G U)
    {p C C₂ b : ℝ} (hp : 0 ≤ p) (hb : |b| ≤ 1)
    (hF : RareReturnOrderedPowerFlow E U p C)
    (hF₂ : RareReturnOrderedPowerFlow E U (2*p) C₂)
    {v y z z₂ : H.E} (hy : Graph G.operator v y)
    (hz : Graph (E.power p) y z) (hz₂ : Graph (E.power (2*p)) y z₂) :
    E.graphBound p (U b v - v) (|b| * (C * ‖z‖)) := by
  let σ (t : ℝ) := b*t
  have hσ : Continuous σ := continuous_const.mul continuous_id
  have hσmap := ordered_signed_reparameterization b
  obtain ⟨g, hg, hG⟩ := rareReturn_ordered_powerOrbit hE hp
    (stoneOrbit_continuous hU y).continuousOn
    (fun t (ht : t ∈ uIcc 0 b) => hF t (ordered_signed_interval hb ht) hz)
    (fun t (ht : t ∈ uIcc 0 b) => hF₂ t (ordered_signed_interval hb ht) hz₂)
  let q : ℂ := (b : ℂ) * Complex.I
  let F (t : ℝ) := (q • U (σ t) y, q • g (σ t))
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hV : ContinuousOn (fun t => q • U (σ t) y) (Icc 0 1) :=
    (((stoneOrbit_continuous hU y).comp hσ).const_smul q).continuousOn
  have hA : ContinuousOn (fun t => q • g (σ t)) (Icc 0 1) :=
    (hg.comp hσ.continuousOn hσmap).const_smul q
  have hInt : Integrable F μ := by
    rw [← uIcc_of_le zero_le_one] at hV hA
    exact hV.intervalIntegrable.1.prodMk hA.intervalIntegrable.1
  have hMem : ∀ᵐ t ∂μ, F t ∈ (E.power p).graph := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))]
      with t ht
    exact (E.power p).graph.smul_mem q (graphMem.mp (hG (σ t) (hσmap (mem_Icc_of_Ioc ht))).1)
  have hClosed := ((E.power p).graph.restrictScalars ℝ).convex.integral_mem
    (μ := μ) (powerClosed E p) hMem hInt
  have hDeriv (t : ℝ) : HasDerivAt (fun r => U (σ r) v) (q • U (σ t) y) t := by
    have hσ' : HasDerivAt σ b t := by simpa [σ] using (hasDerivAt_id t).const_mul b
    have h := ((stoneAlong hU hy (σ t)).2.scomp t hσ')
    simpa only [Function.comp_def, ← Complex.coe_smul, smul_smul, q] using h
  have hFTC : ∫ t in (0 : ℝ)..1, q • U (σ t) y = U b v - v := by
    simpa only [σ, Function.comp_apply, mul_one, mul_zero, stone_zero hU] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        ((stoneOrbit_continuous hU v).comp hσ).continuousOn (fun t _ => hDeriv t)
        (by rw [← uIcc_of_le zero_le_one] at hV; exact hV.intervalIntegrable)
  have hFirst : (∫ t, F t ∂μ).1 = U b v - v := by
    rw [← hFTC, intervalIntegral.integral_of_le zero_le_one]
    exact ((ContinuousLinearMap.fst ℝ H.E H.E).integral_comp_comm hInt).symm
  have hSecond : (∫ t, F t ∂μ).2 = ∫ t, q • g (σ t) ∂μ :=
    ((ContinuousLinearMap.snd ℝ H.E H.E).integral_comp_comm hInt).symm
  refine ⟨∫ t, q • g (σ t) ∂μ, ?_, ?_⟩
  · rw [← hFirst, ← hSecond]
    exact graphMem.mpr hClosed
  · have hn : ∀ᵐ t ∂μ, ‖q • g (σ t)‖ ≤ |b| * (C * ‖z‖) := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))]
        with t ht
      rw [norm_smul, show ‖q‖ = |b| by simp [q, Real.norm_eq_abs] ]
      exact mul_le_mul_of_nonneg_left (hG (σ t) (hσmap (mem_Icc_of_Ioc ht))).2 (abs_nonneg _)
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hn

/-- Signed quadratic remainder in the same shifted graph. -/
theorem rareReturn_ordered_stone_taylor {E G : Spectrum H} (hE : E.nonnegative)
    {U : ℝ → Unitary H H} (hU : Stone G U)
    {p C C₂ b : ℝ} (hp : 0 ≤ p) (hb : |b| ≤ 1)
    (hF : RareReturnOrderedPowerFlow E U p C)
    (hF₂ : RareReturnOrderedPowerFlow E U (2*p) C₂)
    {v y z w w₂ : H.E} (hy : Graph G.operator v y) (hz : Graph G.operator y z)
    (hw : Graph (E.power p) z w) (hw₂ : Graph (E.power (2*p)) z w₂) :
    E.graphBound p (U b v - v - ((b : ℂ) * Complex.I) • y) ((C * ‖w‖) * b^2 / 2) := by
  obtain ⟨g, hg, hG⟩ := rareReturn_ordered_powerOrbit hE hp
    (stoneOrbit_continuous hU z).continuousOn
    (fun t (ht : t ∈ uIcc 0 b) => hF t (ordered_signed_interval hb ht) hw)
    (fun t (ht : t ∈ uIcc 0 b) => hF₂ t (ordered_signed_interval hb ht) hw₂)
  let g₂ (t : ℝ) := Complex.I • (Complex.I • g t)
  obtain ⟨e, he, hne⟩ := rareReturn_graph_taylor_signed (powerClosed E p)
    (fun t _ => (stoneAlong hU hy t).2.hasDerivWithinAt)
    (fun t _ => ((stoneAlong hU hz t).2.const_smul Complex.I).hasDerivWithinAt)
    ((((stoneOrbit_continuous hU z).const_smul Complex.I).const_smul Complex.I).continuousOn)
    (g := g₂) ((hg.const_smul Complex.I).const_smul Complex.I)
    (fun t ht => ⟨graph_apply_i (graph_apply_i (hG t ht).1),
      by simpa only [g₂, norm_smul, Complex.norm_I, one_mul] using (hG t ht).2⟩)
  exact ⟨e, by simpa only [stone_zero hU, ← sub_sub, ← smul_smul, smul_smul] using he, hne⟩

end QG.Scalar.Fields
