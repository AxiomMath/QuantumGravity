import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylHilbert

/-! Sharp norm of the literal projected Weyl sandwich. -/

noncomputable section

open Filter FourierTransform Function Set QG.ScalarModel
open MeasureTheory hiding average
open scoped ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace

namespace QG.Scalar.Binding.PressureFillingWeylSharpNorm

open PressureFillingSemiclassical (Spatial positiveSymbol radialGate radialGate_mem radialGate_support)
open PressureFillingWeylPhaseVolume
  (scalarTTProjection scalarTTProjection_idempotent scalarTTProjection_hermitian)
open PressureFillingWeylProduct (sqrtCorrection sqrtCorrection_square sqrtCorrection_smooth_compact
  weylPosition_adjoint_eq)
open PressureFillingWeylComposition (HasPositionWeylKernel weylPosition_kernel_exists
  weylPosition_product_norm weylPosition_linear_cancel)
open PressureFillingWeylTraceRemainder (fillingTT_gate fillingScalar_symbol)
open PressureFillingWeylHilbert
open private average from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylProduct
open private lp_norm_sq_integral lp_sq_integrable from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylTrace
open private weylPosition_unique from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylTraceRemainder

private abbrev μ : Measure Space3 := volume

private theorem projection_norm_le {p : Space3} (hp : p ≠ 0) (v : EuclideanSpace ℂ Component) :
    ‖(scalarTTProjection p).toEuclideanLin v‖ ≤ ‖v‖ := by
  let P := (scalarTTProjection p).toEuclideanLin
  have hP : P.adjoint = P := by
    dsimp only [P]
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, scalarTTProjection_hermitian p]
  have hPP : P (P v) = P v := by
    change (P.comp P) v = P v
    dsimp only [P, Matrix.toEuclideanLin]
    rw [← Matrix.toLpLin_mul_same, (scalarTTProjection_idempotent hp).eq]
  have hi : ⟪P v,P v⟫_ℂ = ⟪v,P v⟫_ℂ := by
    calc
      _ = ⟪v,P.adjoint (P v)⟫_ℂ := (LinearMap.adjoint_inner_right P v (P v)).symm
      _ = _ := by rw [hP, hPP]
  have hsq : ‖P v‖ ^ 2 ≤ ‖v‖ * ‖P v‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hi]
    exact re_inner_le_norm (𝕜 := ℂ) _ _
  by_cases hv : ‖P v‖ = 0
  · rw [show ‖(scalarTTProjection p).toEuclideanLin v‖ = 0 from hv]
    exact norm_nonneg _
  · apply le_of_not_gt
    intro h
    have hlt := mul_lt_mul_of_pos_right h (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv))
    exact (not_lt_of_ge hsq) (by simpa only [pow_two] using hlt)

private theorem fillingTT_gate_pointwise_sq {α β d : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hd : 0 < d)
    (p : Space3) (v : Component → ℂ) :
    (∑ i, ‖∑ j, fillingTT_gate α β d p i j * v j‖ ^ 2) ≤ ∑ j, ‖v j‖ ^ 2 := by
  by_cases hp : p = 0
  · have hz : radialGate α β d ‖p‖ = 0 := by
      by_contra hn
      have hh := (radialGate_support hβ hd (norm_nonneg _) hn).1
      simp only [hp, norm_zero] at hh
      exact (not_lt_of_ge hα.le) hh
    simp only [fillingTT_gate, hz, Complex.ofReal_zero, zero_smul, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · let x : EuclideanSpace ℂ Component := WithLp.toLp 2 v
    let y := (scalarTTProjection p).toEuclideanLin x
    have hy : ‖y‖ ≤ ‖x‖ := projection_norm_le hp x
    have hg := radialGate_mem α β d ‖p‖
    calc
      _ ≤ ∑ i, ‖y i‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        simp only [fillingTT_gate, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hg.1]
        change radialGate α β d ‖p‖ * ‖y i‖ ≤ ‖y i‖
        exact mul_le_of_le_one_left (norm_nonneg _) hg.2
      _ = ‖y‖ ^ 2 := (PiLp.norm_sq_eq_of_L2 _ _).symm
      _ ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
      _ = _ := PiLp.norm_sq_eq_of_L2 _ _

private theorem Fourier_component_gate_read {α β d K : ℝ}
    {G : Component → Component → Spatial →L[ℂ] Spatial}
    (hG : ∀ i j, PressureFillingWeylTraceRemainder.HasMomentumMultiplier
      (fun p => fillingTT_gate α β d p i j) K (G i j))
    (v : ComponentSpace Component) (i : Component) :
    (𝓕 (componentOperator G v i) : Spatial) =ᵐ[μ]
      fun p => ∑ j, fillingTT_gate α β d (average K p 0) i j * (𝓕 (v j) : Spatial) p := by
  let F := Lp.fourierTransformₗᵢ Space3 ℂ
  change (F (componentOperator G v i) : Space3 → ℂ) =ᵐ[μ] _
  rw [componentOperator_apply, map_sum]
  refine (Lp.coeFn_finsetSum Finset.univ (fun j => F (G i j (v j)))).trans ?_
  filter_upwards [ae_all_iff.mpr fun j => hG i j (v j)] with p hp
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => hp j

private theorem hilbert_fourier_norm_sq (v : ComponentSpace Component) :
    ‖v‖ ^ 2 = ∫ p, ∑ i, ‖(𝓕 (v i) : Spatial) p‖ ^ 2 ∂μ := by
  rw [PiLp.norm_sq_eq_of_L2, integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => by
      rw [← lp_norm_sq_integral, Lp.norm_fourier_eq]
  · exact fun i _ => lp_sq_integrable (𝓕 (v i) : Spatial)

/-- The realized frequency gate is contractive on the complete orthogonal
sum. Its Fourier read acts pointwise by a radial weight times the
orthogonal scalar-plus-TT projection. -/
theorem fillingTT_component_gate_norm_le {α β d K : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hd : 0 < d)
    {G : Component → Component → Spatial →L[ℂ] Spatial}
    (hG : ∀ i j, PressureFillingWeylTraceRemainder.HasMomentumMultiplier
      (fun p => fillingTT_gate α β d p i j) K (G i j)) :
    ‖componentOperator G‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hilbert_fourier_norm_sq, hilbert_fourier_norm_sq v]
  refine integral_mono_ae (integrable_finsetSum _ fun i _ => lp_sq_integrable (𝓕 (componentOperator G v i) : Spatial))
    (integrable_finsetSum _ fun i _ => lp_sq_integrable (𝓕 (v i) : Spatial)) ?_
  filter_upwards [ae_all_iff.mpr fun i => Fourier_component_gate_read hG v i] with p hp
  simp_rw [hp]
  exact fillingTT_gate_pointwise_sq hα hβ hd (average K p 0) fun j => (𝓕 (v j) : Spatial) p


/-- The positive square-sum comparison bounds the ungated operator norm. -/
theorem weyl_norm_sq_of_square_sum {T S E : Spatial →L[ℂ] Spatial} {η C : ℝ}
    (hη : 0 ≤ η) (hE : ‖E‖ ≤ C)
    (h : T.adjoint.comp T + S.adjoint.comp S =
      ((1 + η : ℝ) : ℂ) • ContinuousLinearMap.id ℂ Spatial + E) :
    ‖T‖ ^ 2 ≤ 1 + η + C := by
  have hC := (norm_nonneg E).trans hE
  have hrad : 0 ≤ 1 + η + C := by positivity
  suffices ht : ‖T‖ ≤ Real.sqrt (1 + η + C) by
    exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans_eq (Real.sq_sqrt hrad)
  refine T.opNorm_le_bound (Real.sqrt_nonneg _) fun u => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hrad]
  have he : RCLike.re ⟪E u,u⟫_ℂ ≤ C * ‖u‖ ^ 2 := by
    calc
      _ ≤ ‖E u‖ * ‖u‖ := re_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ (C * ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right (E.le_of_opNorm_le hE u) (norm_nonneg _)
      _ = _ := by ring
  have hsum : ‖T u‖ ^ 2 + ‖S u‖ ^ 2 = (1 + η) * ‖u‖ ^ 2 + RCLike.re ⟪E u,u⟫_ℂ := by
    have hI : RCLike.re ⟪((1 + η : ℝ) : ℂ) • u,u⟫_ℂ = (1 + η) * ‖u‖ ^ 2 := by
      change RCLike.re ⟪(algebraMap ℝ ℂ (1 + η)) • u,u⟫_ℂ = _
      rw [inner_smul_real_left, RCLike.smul_re, inner_self_eq_norm_sq]
    have hu := congrArg (fun L : Spatial →L[ℂ] Spatial => RCLike.re ⟪L u,u⟫_ℂ) h
    simpa only [add_apply, inner_add_left, map_add, smul_apply, ContinuousLinearMap.id_apply, hI,
      ← ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left] using hu
  nlinarith [sq_nonneg ‖S u‖]

set_option maxHeartbeats 900000 in
private theorem weyl_norm_sq_of_square_errors {T R U V : Spatial →L[ℂ] Spatial}
    {η C₁ C₂ : ℝ} (hη : 0 ≤ η) (hT : T.adjoint = T) (hR : R.adjoint = R)
    (hlinear : U + V + ((2 * Real.sqrt (1 + η) : ℝ) : ℂ) • R = 0)
    (hU : ‖T.comp T - U‖ ≤ C₁) (hV : ‖R.comp R - V‖ ≤ C₂) :
    ‖T‖ ^ 2 ≤ 1 + η + (C₁ + C₂) := by
  let c := Real.sqrt (1 + η)
  let I := ContinuousLinearMap.id ℂ Spatial
  let S := (c : ℂ) • I + R
  let E := (T.comp T - U) + (R.comp R - V)
  have hconj : (starRingEnd ℂ) (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
  have hS : S.adjoint = S := by
    simp only [S, I, map_add, map_smulₛₗ, hconj, ContinuousLinearMap.adjoint_id, hR]
  have hcc : (c : ℂ) * (c : ℂ) = ((1 + η : ℝ) : ℂ) := by
    exact_mod_cast (show c * c = 1 + η from Real.mul_self_sqrt (by positivity))
  have hprod : S.comp S = ((1 + η : ℝ) : ℂ) • I + (c : ℂ) • R + (c : ℂ) • R + R.comp R := by
    simp only [S, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, I, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_id]
    rw [smul_add (c : ℂ), ← mul_smul (c : ℂ) (c : ℂ), hcc]
    abel
  have hlin : U + V + (c : ℂ) • R + (c : ℂ) • R = 0 := by
    have hcast : (c : ℂ) + (c : ℂ) = ((2 * Real.sqrt (1 + η) : ℝ) : ℂ) := by
      exact_mod_cast (show c + c = 2 * Real.sqrt (1 + η) from by dsimp [c]; ring)
    rw [add_assoc (U + V), ← add_smul (c : ℂ) (c : ℂ) R, hcast]
    exact hlinear
  refine weyl_norm_sq_of_square_sum (T := T) (S := S) (E := E) hη
    ((norm_add_le _ _).trans (add_le_add hU hV)) ?_
  rw [hT, hS, hprod]
  calc
    _ = ((1 + η : ℝ) : ℂ) • I + E + (U + V + (c : ℂ) • R + (c : ℂ) • R) := by
      dsimp only [E]
      abel
    _ = _ := by rw [hlin, add_zero]

set_option maxHeartbeats 1200000 in
/-- The literal scalar Weyl operator has the sharp upper bound before any frequency cutoff
is applied. -/
theorem positiveSymbol_ungated_norm_sq {b α β δ ε η : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β)
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ C ≥ 0, ∀ K > 0, ∀ T : Spatial →L[ℂ] Spatial,
      HasPositionWeylKernel (positiveSymbol b α β δ ε) K T → ‖T‖ ^ 2 ≤ 1 + η + C / K := by
  let a := positiveSymbol b α β δ ε
  let ar := fun q => (a q).re
  have ha : ContDiff ℝ ∞ a := PressureFillingSemiclassical.positiveSymbol_smooth ..
  have hca : HasCompactSupport a := PressureFillingSemiclassical.positiveSymbol_compact hb hβ hε
  have har : ContDiff ℝ ∞ ar := Complex.reCLM.contDiff.comp ha
  have hcar : HasCompactSupport ar := hca.mono (fun q hq => by
    contrapose! hq
    simp [ar, notMem_support.mp hq])
  have hcast (q : Space3 × Space3) : ((ar q : ℝ) : ℂ) = a q := by
    obtain ⟨r, _, hr⟩ := PressureFillingSemiclassical.positiveSymbol_mem b α β δ ε q
    simp only [ar, a, hr, Complex.ofReal_re]
  have hbound (q : Space3 × Space3) : |ar q| ≤ 1 := by
    obtain ⟨r, hr, hq⟩ := PressureFillingSemiclassical.positiveSymbol_mem b α β δ ε q
    simpa only [ar, a, hq, Complex.ofReal_re, abs_of_nonneg hr.1] using hr.2
  let r := sqrtCorrection η ar
  let P : Space3 × Space3 → ℂ := fun q => (r q : ℂ)
  obtain ⟨hr, hrc⟩ := sqrtCorrection_smooth_compact hη har hcar hbound
  have hP : ContDiff ℝ ∞ P := Complex.ofRealCLM.contDiff.comp hr
  have hPc : HasCompactSupport P := hrc.mono fun q hq => by
    contrapose! hq
    apply notMem_support.mpr
    change (r q : ℂ) = 0
    rw [show r q = 0 from notMem_support.mp hq, Complex.ofReal_zero]
  obtain ⟨C₁, hC₁, hfirst⟩ := weylPosition_product_norm ha hca ha hca
  obtain ⟨C₂, hC₂, hsecond⟩ := weylPosition_product_norm hP hPc hP hPc
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩
  intro K hK T hT
  obtain ⟨R, hR⟩ := weylPosition_kernel_exists hP hPc hK
  obtain ⟨U, hU⟩ := weylPosition_kernel_exists (ha.mul ha) (hca.mul_right (f' := a)) hK
  obtain ⟨V, hV⟩ := weylPosition_kernel_exists (hP.mul hP) (hPc.mul_right (f' := P)) hK
  have hTs : T.adjoint = T := weylPosition_adjoint_eq (a := a)
    (fun q => by rw [← hcast q, Complex.conj_ofReal]) K hT
  have hRs : R.adjoint = R := weylPosition_adjoint_eq (fun q => Complex.conj_ofReal (r q)) K hR
  have hpoint (q : Space3 × Space3) : (a * a) q + (P * P) q +
      ((2 * Real.sqrt (1 + η) : ℝ) : ℂ) * P q = 0 := by
    change a q * a q + (r q : ℂ) * (r q : ℂ) +
      ((2 * Real.sqrt (1 + η) : ℝ) : ℂ) * (r q : ℂ) = 0
    rw [← hcast q]
    exact_mod_cast (show ar q * ar q + r q * r q + (2 * Real.sqrt (1 + η)) * r q = 0 from
      by simpa only [pow_two] using sqrtCorrection_square hη hbound q)
  have hlin := weylPosition_linear_cancel (ha.mul ha) hca.mul_right (hP.mul hP) hPc.mul_right hP hPc
    hK hpoint hU hV hR
  have h := weyl_norm_sq_of_square_errors hη.le hTs hRs hlin
    (hfirst K hK T T U hT hT hU) (hsecond K hK R R V hR hR hV)
  exact h.trans_eq (by ring)

private theorem zero_hasPositionWeylKernel (K : ℝ) :
    HasPositionWeylKernel (fun _ => 0) K (0 : Spatial →L[ℂ] Spatial) := by
  intro u v
  simp [PressureFillingSemiclassical.weylKernel, PressureFillingSemiclassical.kernelIntegrand]

private theorem fillingScalar_entry_eq_diagonal {b α β δ ε αGate βGate d K : ℝ}
    (F : FillingOperators b α β δ ε αGate βGate d K)
    {T : Spatial →L[ℂ] Spatial} (hT : HasPositionWeylKernel (positiveSymbol b α β δ ε) K T)
    (i j : Component) : F.ungated i j = if i = j then T else 0 := by
  classical
  by_cases h : i = j
  · rw [ite_eq_left h]
    apply weylPosition_unique (F.ungated_read i j)
    simpa only [fillingScalar_symbol, Matrix.smul_apply, Matrix.one_apply, h, ite_true, smul_eq_mul,
      mul_one] using hT
  · rw [ite_eq_right h]
    apply weylPosition_unique (F.ungated_read i j)
    simpa only [fillingScalar_symbol, Matrix.smul_apply, Matrix.one_apply, h, ite_false, smul_eq_mul,
      mul_zero] using zero_hasPositionWeylKernel K

/-- The ungated matrix operator acts as the same scalar Weyl operator on every orthonormal
component. -/
theorem fillingScalar_component_apply {b α β δ ε αGate βGate d K : ℝ}
    (F : FillingOperators b α β δ ε αGate βGate d K)
    {T : Spatial →L[ℂ] Spatial} (hT : HasPositionWeylKernel (positiveSymbol b α β δ ε) K T)
    (v : ComponentSpace Component) (i : Component) :
    componentOperator F.ungated v i = T (v i) := by
  classical
  rw [componentOperator_apply, Finset.sum_eq_single i]
  · rw [fillingScalar_entry_eq_diagonal F hT, ite_eq_left rfl]
  · intro j _ hj
    rw [fillingScalar_entry_eq_diagonal F hT, ite_eq_right (Ne.symm hj), zero_apply]
  · simp

private theorem fillingScalar_component_norm_le {b α β δ ε αGate βGate d K : ℝ}
    (F : FillingOperators b α β δ ε αGate βGate d K)
    {T : Spatial →L[ℂ] Spatial} (hT : HasPositionWeylKernel (positiveSymbol b α β δ ε) K T) :
    ‖componentOperator F.ungated‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2 _ v, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [fillingScalar_component_apply F hT, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2

/-- The physical squared sandwich norm has the desired asymptotic bound.
The constant is uniform over positive scales and all exact realizations
of the literal Fourier and Weyl entries. -/
theorem fillingTT_sandwich_gram_norm {b α β δ ε αGate βGate d η : ℝ}
    (hb : 0 ≤ b) (hβ : 0 ≤ β) (hε : 0 < ε) (hαGate : 0 < αGate)
    (hβGate : 0 ≤ βGate) (hd : 0 < d) (hη : 0 < η) :
    ∃ C ≥ 0, ∀ K > 0, ∀ F : FillingOperators b α β δ ε αGate βGate d K,
      ‖F.sandwich.adjoint.comp F.sandwich‖ ≤ 1 + η + C / K := by
  obtain ⟨C, hC, hScalar⟩ := positiveSymbol_ungated_norm_sq (α := α) (δ := δ) hb hβ hε hη
  refine ⟨C, hC, ?_⟩
  intro K hK F
  obtain ⟨T, hT⟩ := weylPosition_kernel_exists
    (PressureFillingSemiclassical.positiveSymbol_smooth b α β δ ε)
    (PressureFillingSemiclassical.positiveSymbol_compact hb hβ hε) hK
  have hgate := fillingTT_component_gate_norm_le hαGate hβGate hd F.gate_read
  have hTcomp := fillingScalar_component_norm_le F hT
  have hB : ‖F.sandwich‖ ≤ ‖T‖ := by
    unfold FillingOperators.sandwich
    calc
      _ ≤ ‖componentOperator F.gate‖ * ‖(componentOperator F.ungated).comp (componentOperator F.gate)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖T‖ * 1) := mul_le_mul hgate
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hTcomp hgate (norm_nonneg _) (norm_nonneg _)))
        (norm_nonneg _) zero_le_one
      _ = _ := by ring
  rw [ContinuousLinearMap.norm_adjoint_comp_self, ← pow_two]
  exact (pow_le_pow_left₀ (norm_nonneg _) hB 2).trans (hScalar K hK T hT)

end QG.Scalar.Binding.PressureFillingWeylSharpNorm
