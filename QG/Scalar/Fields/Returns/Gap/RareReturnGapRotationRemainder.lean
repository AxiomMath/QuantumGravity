import QG.Scalar.Fields.Returns.Closing.RareReturnStoneTaylor

/-! First and second graph remainders for the ordered two-colour evolution. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Interval

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private stone_zero from QG.Scalar.Fields.Returns.Closing.RareReturnStoneTaylor

private theorem stoneOrbit_continuous {H : Hilbert} {G : Spectrum H} {U : ℝ → Unitary H H}
    (hU : Stone G U) (z : H.E) : Continuous fun t => U t z := by
  simp_rw [hU.1]
  change Continuous fun t => G.bounded (Recognition.wave t) z
  exact continuousBoundedOrbit G z (by unfold Function.uncurry Recognition.wave; fun_prop)
    zero_le_one fun t e => by rw [waveNorm]

private theorem graph_apply_i {H : Hilbert} {A : PartialOp H} {u z : H.E} (h : Graph A u z) :
    Graph A (Complex.I • u) (Complex.I • z) :=
  graphMem.mpr (A.graph.smul_mem Complex.I (graphMem.mp h))

private theorem graph_add_pair {H : Hilbert} {A : PartialOp H} {u v p q : H.E}
    (hp : Graph A u p) (hq : Graph A v q) : Graph A (u+v) (p+q) :=
  graphMem.mpr (A.graph.add_mem (graphMem.mp hp) (graphMem.mp hq))

/-- The unit-strength first graph remainder is the integral of the
generator orbit. Both vector and applied graph refer to the same carrier. -/
theorem rareReturn_stone_graph_move_unit {H : Hilbert} {A : PartialOp H} {G : Spectrum H}
    {U : ℝ → Unitary H H} (hA : A.IsClosed) (hU : Stone G U) {v y : H.E}
    (hy : Graph G.operator v y) {g : ℝ → H.E} {M : ℝ} (hg : ContinuousOn g (Set.Icc 0 1))
    (hGraph : ∀ t ∈ Set.Icc 0 1, Graph A (U t y) (g t) ∧ ‖g t‖ ≤ M) :
    ∃ z, Graph A (U 1 v - v) z ∧ ‖z‖ ≤ M := by
  let μ := (volume : Measure ℝ).restrict (Set.Ioc 0 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  let F (t : ℝ) : H.E × H.E := (Complex.I • U t y, Complex.I • g t)
  have hF : Integrable F μ := by
    have hv' : ContinuousOn (fun t => Complex.I • U t y) (Set.uIcc 0 1) :=
      ((stoneOrbit_continuous hU y).const_smul Complex.I).continuousOn
    have hg' : ContinuousOn (fun t => Complex.I • g t) (Set.uIcc 0 1) := by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact hg.const_smul Complex.I
    exact (hv'.intervalIntegrable.1).prodMk (hg'.intervalIntegrable.1)
  have hMem : ∀ᵐ t ∂μ, F t ∈ A.graph := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) 1))]
      with t ht
    exact graphMem.mp (graph_apply_i (hGraph t (mem_Icc_of_Ioc ht)).1)
  have hG := ((A.graph.restrictScalars ℝ).convex).integral_mem (μ := μ) hA hMem hF
  have hFTC : ∫ t in (0 : ℝ)..1, Complex.I • U t y = U 1 v - v := by
    simpa only [stone_zero hU] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (stoneOrbit_continuous hU v).continuousOn (fun t _ => (stoneAlong hU hy t).2)
      (((stoneOrbit_continuous hU y).const_smul Complex.I).intervalIntegrable _ _)
  have hFirst : (∫ t, F t ∂μ).1 = U 1 v - v := by
    rw [← hFTC, intervalIntegral.integral_of_le zero_le_one]
    exact ((ContinuousLinearMap.fst ℝ H.E H.E).integral_comp_comm hF).symm
  have hSecond : (∫ t, F t ∂μ).2 = ∫ t, Complex.I • g t ∂μ :=
    ((ContinuousLinearMap.snd ℝ H.E H.E).integral_comp_comm hF).symm
  refine ⟨∫ t, Complex.I • g t ∂μ, ?_, ?_⟩
  · rw [← hFirst, ← hSecond]
    exact graphMem.mpr hG
  · have hn : ∀ᵐ t ∂μ, ‖Complex.I • g t‖ ≤ M := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) 1))]
        with t ht
      simpa only [norm_smul, Complex.norm_I, one_mul] using (hGraph t (mem_Icc_of_Ioc ht)).2
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hn

/-- The unit-strength signed Stone Taylor remainder in a closed graph
costs half the graph bound on the propagated second generator column. -/
theorem rareReturn_stone_graph_taylor_unit {H : Hilbert} {A : PartialOp H} {G : Spectrum H}
    {U : ℝ → Unitary H H} (hA : A.IsClosed) (hU : Stone G U) {v y z : H.E}
    (hy : Graph G.operator v y) (hz : Graph G.operator y z)
    {g : ℝ → H.E} {M : ℝ} (hg : ContinuousOn g (Set.Icc 0 1))
    (hGraph : ∀ t ∈ Set.Icc 0 1, Graph A (U t z) (g t) ∧ ‖g t‖ ≤ M) :
    ∃ p, Graph A (U 1 v - v - Complex.I • y) p ∧ ‖p‖ ≤ M/2 := by
  let v₂ (t : ℝ) := Complex.I • (Complex.I • U t z)
  let g₂ (t : ℝ) := Complex.I • (Complex.I • g t)
  have hg' : ContinuousOn g₂ (Set.uIcc 0 1) := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (hg.const_smul Complex.I).const_smul Complex.I
  obtain ⟨p, hp, hn⟩ := rareReturn_graph_taylor_unit hA
    (fun t _ => (stoneAlong hU hy t).2.hasDerivWithinAt)
    (fun t _ => ((stoneAlong hU hz t).2.const_smul Complex.I).hasDerivWithinAt)
    ((((stoneOrbit_continuous hU z).const_smul Complex.I).const_smul Complex.I).continuousOn.intervalIntegrable)
    hg'.intervalIntegrable (g := g₂)
    (by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) 1))]
        with t ht
      obtain ⟨h, hn⟩ := hGraph t (mem_Icc_of_Ioc ht)
      exact ⟨graph_apply_i (graph_apply_i h), by simpa only [g₂, norm_smul, Complex.norm_I, one_mul] using hn⟩)
  simp only [stone_zero hU, ← sub_sub] at hp
  exact ⟨p, hp, hn⟩

/-- The first opening single keeps the linear columns of the actual
ordered product `U₁(1) U₀(1)`. Only `G₁ G₀` occurs as a cross column. -/
theorem rareReturn_twoColour_graph_taylor {H : Hilbert} {A : PartialOp H} {G₀ G₁ : Spectrum H}
    {U₀ U₁ : ℝ → Unitary H H} (hA : A.IsClosed) (hs₀ : Stone G₀ U₀) (hs₁ : Stone G₁ U₁)
    {a y₀ y₁ z₀ z₁ z₁₀ : H.E}
    (hy₀ : Graph G₀.operator a y₀) (hy₁ : Graph G₁.operator a y₁)
    (hz₀ : Graph G₀.operator y₀ z₀) (hz₁ : Graph G₁.operator y₁ z₁)
    (hz₁₀ : Graph G₁.operator y₀ z₁₀) {g₀ g₁ g₁₀ : ℝ → H.E} {C M₀ M₁ M₁₀ : ℝ}
    (hC : 0 ≤ C) (hc₀ : ContinuousOn g₀ (Set.Icc 0 1)) (hc₁ : ContinuousOn g₁ (Set.Icc 0 1))
    (hc₁₀ : ContinuousOn g₁₀ (Set.Icc 0 1))
    (h₀ : ∀ t ∈ Set.Icc 0 1, Graph A (U₀ t z₀) (g₀ t) ∧ ‖g₀ t‖ ≤ M₀)
    (h₁ : ∀ t ∈ Set.Icc 0 1, Graph A (U₁ t z₁) (g₁ t) ∧ ‖g₁ t‖ ≤ M₁)
    (h₁₀ : ∀ t ∈ Set.Icc 0 1, Graph A (U₁ t z₁₀) (g₁₀ t) ∧ ‖g₁₀ t‖ ≤ M₁₀)
    (hCarry : ∀ {v z}, Graph A v z → ∃ p, Graph A (U₁ 1 v) p ∧ ‖p‖ ≤ C*‖z‖) :
    ∃ p, Graph A (U₁ 1 (U₀ 1 a) - a - Complex.I • (y₀ + y₁)) p ∧
      ‖p‖ ≤ C*(M₀/2) + M₁/2 + M₁₀ := by
  obtain ⟨e₀, he₀, hne₀⟩ := rareReturn_stone_graph_taylor_unit hA hs₀ hy₀ hz₀ hc₀ h₀
  obtain ⟨e₁, he₁, hne₁⟩ := rareReturn_stone_graph_taylor_unit hA hs₁ hy₁ hz₁ hc₁ h₁
  obtain ⟨e₁₀, he₁₀, hne₁₀⟩ := rareReturn_stone_graph_move_unit hA hs₁ hz₁₀ hc₁₀ h₁₀
  obtain ⟨e', he', hne'⟩ := hCarry he₀
  refine ⟨e' + e₁ + Complex.I • e₁₀, ?_, ?_⟩
  · have h := graph_add_pair (graph_add_pair he' he₁) (graph_apply_i he₁₀)
    convert h using 1
    simp only [map_sub, map_smul, smul_add, smul_sub]
    abel
  · calc
      _ ≤ ‖e'‖ + ‖e₁‖ + ‖Complex.I • e₁₀‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by
        rw [norm_smul, Complex.norm_I, one_mul]
        exact add_le_add (add_le_add (hne'.trans (mul_le_mul_of_nonneg_left hne₀ hC)) hne₁) hne₁₀

/-- The shear opening pair requires only the first generator columns
of the same ordered product. -/
theorem rareReturn_twoColour_graph_move {H : Hilbert} {A : PartialOp H} {G₀ G₁ : Spectrum H}
    {U₀ U₁ : ℝ → Unitary H H} (hA : A.IsClosed) (hs₀ : Stone G₀ U₀) (hs₁ : Stone G₁ U₁)
    {b y₀ y₁ : H.E} (hy₀ : Graph G₀.operator b y₀) (hy₁ : Graph G₁.operator b y₁)
    {g₀ g₁ : ℝ → H.E} {C M₀ M₁ : ℝ} (hC : 0 ≤ C)
    (hc₀ : ContinuousOn g₀ (Set.Icc 0 1)) (hc₁ : ContinuousOn g₁ (Set.Icc 0 1))
    (h₀ : ∀ t ∈ Set.Icc 0 1, Graph A (U₀ t y₀) (g₀ t) ∧ ‖g₀ t‖ ≤ M₀)
    (h₁ : ∀ t ∈ Set.Icc 0 1, Graph A (U₁ t y₁) (g₁ t) ∧ ‖g₁ t‖ ≤ M₁)
    (hCarry : ∀ {v z}, Graph A v z → ∃ p, Graph A (U₁ 1 v) p ∧ ‖p‖ ≤ C*‖z‖) :
    ∃ p, Graph A (U₁ 1 (U₀ 1 b) - b) p ∧ ‖p‖ ≤ C*M₀ + M₁ := by
  obtain ⟨e₀, he₀, hne₀⟩ := rareReturn_stone_graph_move_unit hA hs₀ hy₀ hc₀ h₀
  obtain ⟨e₁, he₁, hne₁⟩ := rareReturn_stone_graph_move_unit hA hs₁ hy₁ hc₁ h₁
  obtain ⟨e', he', hne'⟩ := hCarry he₀
  refine ⟨e' + e₁, ?_, (norm_add_le _ _).trans (add_le_add (hne'.trans
    (mul_le_mul_of_nonneg_left hne₀ hC)) hne₁)⟩
  convert graph_add_pair he' he₁ using 1
  rw [map_sub, sub_add_sub_cancel]

end QG.Scalar.Fields
