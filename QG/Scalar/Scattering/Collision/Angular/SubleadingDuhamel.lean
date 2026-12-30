import QG.Scalar.Scattering.Collision.Mixed.MixedPacketTriangle

/-! Exact two-crossing Duhamel formula for a bounded column in a strong group. -/

noncomputable section

open Filter MeasureTheory NormedSpace
open scoped ComplexConjugate InnerProductSpace Interval Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private integral_mixedDuhamelMeasure from QG.Scalar.Scattering.Collision.Mixed.MixedPacketTriangle
open private continuous_exp_time from QG.Scalar.Scattering.Collision.Mixed.MixedDuhamel

private theorem hasDerivAt_subleadingGroup_apply {H : Hilbert}
    (G : BoundedInteraction.Group H) (a t : ℝ) {f : ℝ → H.E} {f' g' : H.E}
    (hf : HasDerivAt f f' t)
    (hg : HasDerivAt (fun r => G.U (a-r) (f t)) g' t) :
    HasDerivAt (fun r => G.U (a-r) (f r)) (G.U (a-t) f' + g') t := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have ht : Tendsto (fun r : ℝ => a-r) (𝓝[≠] t) (𝓝 (a-t)) :=
    (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hmove := (G.continuous_joint.tendsto (a-t, f')).comp
    (ht.prodMk_nhds (hasDerivAt_iff_tendsto_slope.mp hf))
  refine (hmove.add (hasDerivAt_iff_tendsto_slope.mp hg)).congr' (Eventually.of_forall fun r => ?_)
  change G.U (a-r) (slope f t r) + slope (fun r => G.U (a-r) (f t)) t r =
    slope (fun r => G.U (a-r) (f r)) t r
  have hsmul (k : ℝ) (w : H.E) : G.U (a-r) (k • w) = k • G.U (a-r) w :=
    ((unitaryOp (G.U (a-r))).restrictScalars ℝ).map_smul k w
  simp only [slope_def_module, hsmul, map_sub, ← smul_add, sub_add_sub_cancel]

/-- Orthogonality of the exit to the incident range forces the exact
matrix-element defect to have two crossings. The middle group acts on the
full Hilbert space, with strong continuity and a derivative on the column. -/
theorem subleading_two_crossing {H : Hilbert} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (G : BoundedInteraction.Group H) (B : E →L[ℂ] E) (hB : IsSelfAdjoint B)
    (J V : E →L[ℂ] H.E)
    (hD : ∀ w, HasDerivAt (fun t => G.U t (J w)) (Complex.I • (J (B w) + V w)) 0)
    (hO : ∀ w z, ⟪V w, J z⟫_ℂ = 0)
    (u v : E) (hu : ∀ w, ⟪J w, J u⟫_ℂ = ⟪w, u⟫_ℂ) :
    let U (s : ℝ) : E →L[ℂ] E := exp (s • (Complex.I • B))
    ⟪J v, G.U 1 (J u)⟫_ℂ - ⟪v, U 1 u⟫_ℂ =
      -(∫ s, ⟪V (U (s.2-1) v), G.U (s.2-s.1) (V (U s.1 u))⟫_ℂ ∂mixedDuhamelMeasure) := by
  intro U
  have hU : Continuous U := continuous_exp_time (Complex.I • B)
  have h0 (z : E) : U 0 z = z := by simp [U, one_apply_eq_self]
  have hUder (z : E) (t : ℝ) :
      HasDerivAt (fun r => U r z) (Complex.I • B (U t z)) t := by
    have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Complex.I • B) t
    have he := ((ContinuousLinearMap.apply ℂ E z).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h
    simpa only [U, Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.apply_apply, mul_apply_eq_comp, smul_apply] using he
  have hmotion (a b t : ℝ) (z : E) :
      HasDerivAt (fun r => G.U (a-r) (J (U (r-b) z)))
        (-Complex.I • G.U (a-t) (V (U (t-b) z))) t := by
    let w := U (t-b) z
    have hUt : HasDerivAt (fun r => U (r-b) z) (Complex.I • B w) t := by
      simpa only [w, Function.comp_def, id_eq, one_smul] using
        (hUder z (t-b)).scomp t ((hasDerivAt_id' t).sub_const b)
    have hJt : HasDerivAt (fun r => J (U (r-b) z)) (Complex.I • J (B w)) t := by
      simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', map_smul] using
        (J.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hUt
    have hg₀ : HasDerivAt (fun r => G.U (t-r) (J w))
        (-(Complex.I • (J (B w) + V w))) t := by
      simpa only [Function.comp_def, Pi.sub_apply, id_eq, zero_sub, neg_smul, one_smul] using
        (hD w).scomp_of_eq t ((hasDerivAt_const t t).sub (hasDerivAt_id' t)) (sub_self t).symm
    have hg : HasDerivAt (fun r => G.U (a-r) (J w))
        (-(Complex.I • G.U (a-t) (J (B w) + V w))) t := by
      have h := ((unitaryOp (G.U (a-t))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hg₀
      change HasDerivAt (fun r => G.U (a-t) (G.U (t-r) (J w)))
        (G.U (a-t) (-(Complex.I • (J (B w) + V w)))) t at h
      have he (r : ℝ) : G.U (a-t) (G.U (t-r) (J w)) = G.U (a-r) (J w) := by
        rw [G.add, show a-t+(t-r) = a-r by ring]
      simpa only [he, map_neg, map_smul] using h
    convert hasDerivAt_subleadingGroup_apply G a t hJt hg using 1
    simp only [w, neg_smul, map_smul, map_add, smul_add]
    abel
  let F (s : ℝ) := ⟪G.U (-s) (J (U (s-1) v)), J u⟫_ℂ
  let L (s : ℝ) := ⟪G.U (-s) (V (U (s-1) v)), J u⟫_ℂ
  let K (s : ℝ × ℝ) :=
    ⟪V (U (s.2-1) v), G.U (s.2-s.1) (V (U s.1 u))⟫_ℂ
  have hL : Continuous L :=
    (G.continuous_joint.comp (continuous_neg.prodMk
      (V.continuous.comp ((hU.comp (continuous_id.sub continuous_const)).clm_apply
        continuous_const)))).inner continuous_const
  have hK : Continuous K :=
    (V.continuous.comp ((hU.comp (continuous_snd.sub continuous_const)).clm_apply
      continuous_const)).inner
      (G.continuous_joint.comp ((continuous_snd.sub continuous_fst).prodMk
        (V.continuous.comp ((hU.comp continuous_fst).clm_apply continuous_const))))
  have hF (s : ℝ) : HasDerivAt F (Complex.I * L s) s := by
    simpa only [F, L, zero_sub, inner_zero_right, zero_add, inner_smul_left, map_neg,
      Complex.conj_I, neg_neg] using
      (hmotion 0 1 s v).inner ℂ (hasDerivAt_const s (J u))
  have hOuter : Complex.I * (∫ s in (0 : ℝ)..1, L s) = F 1 - F 0 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s)
      ((continuous_const.mul hL).intervalIntegrable _ _)
  have hInner (s₂ : ℝ) : L s₂ = Complex.I * (∫ s₁ in (0 : ℝ)..s₂, K (s₁,s₂)) := by
    let w := V (U (s₂-1) v)
    let f (s₁ : ℝ) := ⟪w, G.U (s₂-s₁) (J (U s₁ u))⟫_ℂ
    have hf (s₁ : ℝ) : HasDerivAt f (-Complex.I * K (s₁,s₂)) s₁ := by
      simpa only [f, K, w, sub_zero, inner_zero_left, add_zero, inner_smul_right] using
        (hasDerivAt_const s₁ w).inner ℂ (hmotion s₂ 0 s₁ u)
    have hfirst : f 0 = L s₂ := by
      dsimp only [f, L]
      rw [sub_zero, h0, ← (G.U s₂).inner_map_map (G.U (-s₂) w) (J u),
        G.add, add_neg_cancel, G.zero]
    have hlast : f s₂ = 0 := by
      dsimp only [f]
      rw [sub_self, G.zero]
      exact hO _ _
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s₁ _ => hf s₁)
      ((continuous_const.mul (hK.comp (continuous_id.prodMk continuous_const))).intervalIntegrable
        (μ := volume) 0 s₂)
    rw [hfirst, hlast, zero_sub, intervalIntegral.integral_const_mul, neg_mul] at h
    exact (neg_inj.mp h).symm
  have hFone : F 1 = ⟪J v, G.U 1 (J u)⟫_ℂ := by
    dsimp only [F]
    rw [sub_self, h0, ← (G.U 1).inner_map_map, G.add, add_neg_cancel, G.zero]
  have hAdj : (U (-1)).adjoint = U 1 := by
    let : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
    change star (exp ((-1 : ℝ) • (Complex.I • B))) = exp ((1 : ℝ) • (Complex.I • B))
    rw [star_exp, star_smul, star_smul, hB.star_eq]
    change exp ((-1 : ℝ) • (starRingEnd ℂ Complex.I • B)) = _
    simp only [Complex.conj_I, neg_smul, one_smul, smul_neg, neg_neg]
  have hFzero : F 0 = ⟪v, U 1 u⟫_ℂ := by
    dsimp only [F]
    rw [neg_zero, G.zero, hu, zero_sub, ← (U (-1)).adjoint_inner_right, hAdj]
  rw [← hFone, ← hFzero, ← hOuter, integral_mixedDuhamelMeasure hK]
  simp_rw [hInner]
  rw [intervalIntegral.integral_const_mul, ← mul_assoc, Complex.I_mul_I, neg_one_mul]

end QG.Scalar.Scattering
