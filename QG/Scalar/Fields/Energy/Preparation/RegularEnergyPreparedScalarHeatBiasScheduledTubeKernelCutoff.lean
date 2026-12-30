import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasQuantitativeCutoff

/-! A quantitative convolution cutoff from a supplied normalized kernel. -/

noncomputable section

open Filter Function MeasureTheory Metric Set ContinuousLinearMap
open scoped ContDiff Convolution Topology

namespace QG.Scalar.Fields

open private norm_iteratedFDeriv_convolution_le heatCutoffUnitBump
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasQuantitativeCutoff

set_option maxHeartbeats 1000000

variable {E V : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- The current kernel has mass one and finite derivative integrals at
each fixed coefficient dimension. -/
theorem regularHeatScheduledTube_literal_kernel_integrable [HasContDiffBump E] (n : ℕ) :
    Integrable (fun x => ‖iteratedFDeriv ℝ n ((heatCutoffUnitBump E).normed volume) x‖) := by
  have h : ContDiff ℝ ∞ ((heatCutoffUnitBump E).normed volume) :=
    (heatCutoffUnitBump E).contDiff_normed
  exact (h.continuous_iteratedFDeriv (by simp)).norm.integrable_of_hasCompactSupport
    ((heatCutoffUnitBump E).hasCompactSupport_normed.iteratedFDeriv n).norm

theorem regularHeatScheduledTube_literal_kernel_order_zero [HasContDiffBump E] :
    regularHeatCutoffKernelPrice E 0 = 1 := by
  simp only [regularHeatCutoffKernelPrice, norm_iteratedFDeriv_zero,
    Real.norm_of_nonneg ((heatCutoffUnitBump E).nonneg_normed _)]
  exact (heatCutoffUnitBump E).integral_normed

/-- The cutoff geometry and differentiation law use normalized mass,
support radius and Lebesgue derivative integrals of the kernel. -/
theorem regularHeatScheduledTube_cutoff_of_kernel {K : Set E} (hK : IsCompact K)
    {a : ℝ} (ha : 0 < a) (g : E → ℝ) (hg : ContDiff ℝ ∞ g)
    (hgS : tsupport g ⊆ closedBall 0 a) (hgMass : ∫ x, g x = 1) :
    ∃ χ : E → ℝ, (∀ n : ℕ, ContDiff ℝ n χ) ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ cthickening (3 * a) K ∧ EqOn χ 1 (cthickening a K) ∧
      ∀ n x, ‖iteratedFDeriv ℝ n χ x‖ ≤ ∫ y, ‖iteratedFDeriv ℝ n g y‖ := by
  let A := cthickening (2 * a) K
  let h : E → ℝ := A.indicator 1
  let χ := h ⋆[lsmul ℝ ℝ, volume] g
  have hA : IsCompact A := hK.cthickening
  have hh : Integrable h := (integrableOn_const hA.measure_lt_top.ne).integrable_indicator hA.measurableSet
  have hOne (x : E) : ‖h x‖ ≤ 1 := by
    by_cases hx : x ∈ A <;> simp [h, hx]
  have hgK : HasCompactSupport g :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hgS
  have hSupport : tsupport χ ⊆ cthickening (3 * a) K := by
    apply closure_minimal _ isClosed_cthickening
    intro x hx
    by_contra hout
    apply hx
    change (∫ y, h y • g (x - y)) = 0
    apply integral_eq_zero_of_ae
    refine .of_forall fun y => ?_
    by_cases hy : y ∈ A
    · have hdist : x - y ∉ closedBall 0 a := by
        intro hxy
        have hy' : y ∈ cthickening (2 * a) K := hy
        rw [hK.cthickening_eq_biUnion_closedBall (by positivity)] at hy'
        obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp hy'
        apply hout
        apply (closedBall_subset_cthickening hz (3 * a))
        apply mem_closedBall.mpr
        rw [mem_closedBall_zero_iff, ← dist_eq_norm] at hxy
        linarith [dist_triangle x y z, mem_closedBall.mp hyz]
      change h y • g (x - y) = 0
      rw [image_eq_zero_of_notMem_tsupport (fun hs => hdist (hgS hs)), smul_zero]
    · simp [h, hy]
  refine ⟨χ, fun n => hgK.contDiff_convolution_right
    (lsmul ℝ ℝ) hh.locallyIntegrable (hg.of_le (by simp)), ?_, hSupport, ?_, ?_⟩
  · exact hK.cthickening.of_isClosed_subset isClosed_closure hSupport
  · intro x hx
    change (∫ y, h y • g (x - y)) = 1
    calc
      _ = ∫ y, g (x - y) := by
        apply integral_congr_ae
        refine .of_forall fun y => ?_
        by_cases hxy : x - y ∈ closedBall 0 a
        · have hx' := hx
          rw [hK.cthickening_eq_biUnion_closedBall ha.le] at hx'
          obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp hx'
          rw [mem_closedBall_zero_iff, ← dist_eq_norm, dist_comm x y] at hxy
          have hyA : y ∈ A := by
            apply closedBall_subset_cthickening hz (2 * a)
            exact mem_closedBall.mpr (by linarith [dist_triangle y x z, mem_closedBall.mp hxz])
          simp [h, hyA]
        · change h y • g (x - y) = g (x - y)
          rw [image_eq_zero_of_notMem_tsupport (fun hs => hxy (hgS hs)), smul_zero]
      _ = _ := by rw [integral_sub_left_eq_self g volume x, hgMass]
  · intro n x
    exact norm_iteratedFDeriv_convolution_le hh.locallyIntegrable hOne hgK n (hg.of_le (by simp)) x

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasureSpace V] [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
/-- The normalization cancels the Haar Jacobian in every Lebesgue
derivative integral under a continuous linear change of coordinates. -/
theorem regularHeatScheduledTube_kernel_transfer (L : E ≃L[ℝ] V)
    {a : ℝ} (hL : ‖(L.symm : V →L[ℝ] E)‖ ≤ a)
    (f : V → ℝ) (hf : ContDiff ℝ ∞ f) (hf₀ : ∀ z, 0 ≤ f z)
    (hfS : tsupport f ⊆ closedBall 0 1) (hfMass : ∫ z, f z = 1) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, 0 ≤ g x) ∧
      tsupport g ⊆ closedBall 0 a ∧ (∫ x, g x) = 1 ∧
      ∀ n, (∫ x, ‖iteratedFDeriv ℝ n g x‖) ≤
        ‖(L : E →L[ℝ] V)‖ ^ n * ∫ z, ‖iteratedFDeriv ℝ n f z‖ := by
  let μ := (volume : Measure E).map L
  have : μ.IsAddHaarMeasure := L.isAddHaarMeasure_map volume
  let c : ℝ := Measure.addHaarScalarFactor μ volume
  have hChange (F : V → ℝ) (hF : Continuous F) (hK : HasCompactSupport F) :
      (∫ x : E, F (L x)) = c * ∫ z : V, F z := by
    calc
      _ = ∫ z : V, F z ∂μ := (integral_map_equiv L.toHomeomorph.toMeasurableEquiv F).symm
      _ = _ := by
        rw [Measure.integral_isAddLeftInvariant_eq_smul_of_hasCompactSupport μ volume hF hK,
          integral_smul_nnreal_measure]
        rfl
  have hfK : HasCompactSupport f :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hfS
  have hcMass := hChange f hf.continuous hfK
  rw [hfMass, mul_one] at hcMass
  have hc : 0 < c := by
    rw [← hcMass]
    have hNonzero : ∃ z, f z ≠ 0 := by
      by_contra! h
      simp [h] at hfMass
    obtain ⟨z, hz⟩ := hNonzero
    exact (hf.continuous.comp L.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (x := L.symm z) (hfK.comp_homeomorph L.toHomeomorph) (fun x => hf₀ (L x)) (by simpa using hz)
  let g : E → ℝ := fun x => c⁻¹ • f (L x)
  have hg : ContDiff ℝ ∞ g := (hf.comp L.contDiff).const_smul _
  refine ⟨g, hg, fun x => mul_nonneg (inv_nonneg.mpr hc.le) (hf₀ (L x)), ?_, ?_, ?_⟩
  · apply closure_minimal _ isClosed_closedBall
    intro x hx
    have hfSupp : L x ∈ tsupport f := by
      by_contra hn
      apply hx
      simp [g, image_eq_zero_of_notMem_tsupport hn]
    rw [mem_closedBall_zero_iff] at ⊢
    have h : ‖L x‖ ≤ 1 := mem_closedBall_zero_iff.mp (hfS hfSupp)
    calc
      ‖x‖ = ‖L.symm (L x)‖ := by simp
      _ ≤ ‖(L.symm : V →L[ℝ] E)‖ * ‖L x‖ := (L.symm : V →L[ℝ] E).le_opNorm _
      _ ≤ a := (mul_le_of_le_one_right (norm_nonneg _) h).trans hL
  · change (∫ x : E, c⁻¹ * f (L x)) = 1
    rw [integral_const_mul, hcMass, inv_mul_cancel₀ hc.ne']
  · intro n
    let F (z : V) := ‖iteratedFDeriv ℝ n f z‖
    have hF : Continuous F := (hf.continuous_iteratedFDeriv (by simp)).norm
    have hFK : HasCompactSupport F := (hfK.iteratedFDeriv n).norm
    let B := c⁻¹ * ‖(L : E →L[ℝ] V)‖ ^ n
    have hMajor (x : E) : ‖iteratedFDeriv ℝ n g x‖ ≤ B * F (L x) := by
      change ‖iteratedFDeriv ℝ n (fun x => c⁻¹ • (f ∘ (L : E →L[ℝ] V)) x) x‖ ≤ _
      have hDiff : ContDiff ℝ n (f ∘ (L : E →L[ℝ] V)) := (hf.comp L.contDiff).of_le (by simp)
      rw [iteratedFDeriv_const_smul_apply' hDiff.contDiffAt, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hc.le), (L : E →L[ℝ] V).iteratedFDeriv_comp_right hf x (by simp)]
      refine (mul_le_mul_of_nonneg_left ((iteratedFDeriv ℝ n f (L x)).norm_compContinuousLinearMap_le
        (fun _ => (L : E →L[ℝ] V))) (inv_nonneg.mpr hc.le)).trans_eq ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, F, B]
      ring
    have hInt : Integrable (fun x => B * F (L x)) :=
      ((hF.comp L.continuous).integrable_of_hasCompactSupport (hFK.comp_homeomorph L.toHomeomorph)).const_mul _
    refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) hInt (.of_forall hMajor)).trans_eq ?_
    rw [integral_const_mul, hChange F hF hFK]
    dsimp [B, F]
    field_simp

end QG.Scalar.Fields
