import QG.Scalar.Scattering.SoftLimits.Packets.SoftRestSpin
import QG.Scalar.Scattering.Radial.OccupationRadialAdjoint
import QG.Scalar.Scattering.Radial.RadialProductFree

/-! The signed free radial limit in the moving dual pairing on the zoomed rest chart. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

private abbrev restMeasure := softRestBaseMeasure.prod (volume : Measure ℝ)
private abbrev RestL2 := RadialProductL2 softRestBaseMeasure

private theorem memLp_restMul {m : SoftRestBase × ℝ → ℂ} (hm : Measurable m)
    (hb : ∀ z, ‖m z‖ ≤ 1) (f : RestL2) :
    MemLp (fun z => m z * f z) 2 restMeasure := by
  refine (Lp.memLp f).of_le_mul (c := 1)
    (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) (ae_of_all _ fun z => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)

private def restMul {m : SoftRestBase × ℝ → ℂ} (hm : Measurable m)
    (hb : ∀ z, ‖m z‖ ≤ 1) (f : RestL2) : RestL2 :=
  (memLp_restMul hm hb f).toLp _

private theorem restMul_ae {m : SoftRestBase × ℝ → ℂ} (hm : Measurable m)
    (hb : ∀ z, ‖m z‖ ≤ 1) (f : RestL2) :
    ⇑(restMul hm hb f) =ᵐ[restMeasure] fun z => m z * f z :=
  (memLp_restMul hm hb f).coeFn_toLp

/-- Multiply by a zoomed spin coefficient on the product of the rest base and log mass. -/
def softRestMultiply (ϑ : Cutoff) (a : ℝ) (i j : Spins 3)
    (f : RadialProductL2 softRestBaseMeasure) : RadialProductL2 softRestBaseMeasure :=
  restMul (measurable_softRestSpin ϑ a i j) (norm_softRestSpin_le_one ϑ a i j) f

theorem softRestMultiply_ae (ϑ : Cutoff) (a : ℝ) (i j : Spins 3)
    (f : RadialProductL2 softRestBaseMeasure) :
    ⇑(softRestMultiply ϑ a i j f) =ᵐ[softRestBaseMeasure.prod (volume : Measure ℝ)]
      fun z => softRestSpin ϑ a i j z * f z :=
  restMul_ae (measurable_softRestSpin ϑ a i j) (norm_softRestSpin_le_one ϑ a i j) f

private def conjRestMul (ϑ : Cutoff) (a : ℝ) (i j : Spins 3) (f : RestL2) : RestL2 :=
  restMul (m := fun z => conj (softRestSpin ϑ a i j z))
    (Complex.continuous_conj.measurable.comp (measurable_softRestSpin ϑ a i j))
    (fun z => (Complex.norm_conj _).le.trans (norm_softRestSpin_le_one ϑ a i j z)) f

private theorem conjRestMul_ae (ϑ : Cutoff) (a : ℝ) (i j : Spins 3) (f : RestL2) :
    ⇑(conjRestMul ϑ a i j f) =ᵐ[restMeasure] fun z => conj (softRestSpin ϑ a i j z) * f z :=
  restMul_ae _ _ _

private theorem softRestMultiply_inner (ϑ : Cutoff) (a : ℝ) (i j : Spins 3) (f g : RestL2) :
    ⟪softRestMultiply ϑ a i j f, g⟫_ℂ = ⟪f, conjRestMul ϑ a i j g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [softRestMultiply_ae ϑ a i j f, conjRestMul_ae ϑ a i j g] with z hf hg
  rw [hf, hg]
  simp only [RCLike.inner_apply, map_mul]
  ring

private theorem norm_conjRestMul_sub_le (ϑ : Cutoff) (a : ℝ) (i j : Spins 3) (f g : RestL2) :
    ‖conjRestMul ϑ a i j f - conjRestMul ϑ a i j g‖ ≤ ‖f - g‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (conjRestMul ϑ a i j f) (conjRestMul ϑ a i j g),
    conjRestMul_ae ϑ a i j f, conjRestMul_ae ϑ a i j g, Lp.coeFn_sub f g]
    with z hsub hf hg hfg
  rw [hsub, hfg, Pi.sub_apply, Pi.sub_apply, hf, hg, ← mul_sub, norm_mul, Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_softRestSpin_le_one ϑ a i j z)

private theorem restL2_norm_sq (f : RestL2) :
    ‖f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂restMeasure := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  exact integral_congr_ae (ae_of_all _ fun z => (norm_sq_eq_re_inner (𝕜 := ℂ) (f z)).symm)

private theorem conjRestMul_fixed_tendsto (ϑ : Cutoff) (i j : Spins 3)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (g : RestL2) :
    Tendsto (fun n => conjRestMul ϑ (a n) i j g) atTop (𝓝 (conjRestMul ϑ 0 i j g)) := by
  let d (n : ℕ) := conjRestMul ϑ (a n) i j g - conjRestMul ϑ 0 i j g
  have hcoe (n : ℕ) : ∀ᵐ z ∂restMeasure,
      d n z = (conj (softRestSpin ϑ (a n) i j z) - conj (softRestSpin ϑ 0 i j z)) * g z := by
    filter_upwards [Lp.coeFn_sub (conjRestMul ϑ (a n) i j g) (conjRestMul ϑ 0 i j g),
      conjRestMul_ae ϑ (a n) i j g, conjRestMul_ae ϑ 0 i j g] with z hz hn h0
    dsimp only [d]
    rw [hz, Pi.sub_apply, hn, h0, sub_mul]
  have hdom : Integrable (fun z => (2 * ‖g z‖) ^ 2) restMeasure := by
    simpa only [mul_pow] using ((Lp.memLp g).integrable_norm_pow (by decide : 2 ≠ 0)).const_mul (2^2)
  have hbound (n : ℕ) : ∀ᵐ z ∂restMeasure, ‖‖d n z‖ ^ 2‖ ≤ (2 * ‖g z‖) ^ 2 := by
    filter_upwards [hcoe n] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _), hz]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_conj, Complex.norm_conj]
    exact (add_le_add (norm_softRestSpin_le_one ϑ (a n) i j z)
      (norm_softRestSpin_le_one ϑ 0 i j z)).trans_eq (by norm_num)
  have hlim : ∀ᵐ z ∂restMeasure, Tendsto (fun n => ‖d n z‖ ^ 2) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr hcoe] with z hz
    have h := Complex.continuous_conj.continuousAt.tendsto.comp ((softRestSpin_limit ϑ i j z).comp ha)
    simpa only [Function.comp_apply, hz, sub_self, zero_mul, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
      (((h.sub_const (conj (softRestSpin ϑ 0 i j z))).mul_const (g z)).norm.pow 2)
  have hint := tendsto_integral_of_dominated_convergence (fun z => (2 * ‖g z‖) ^ 2)
    (fun n => (Lp.aestronglyMeasurable (d n)).norm.pow 2) hdom hbound hlim
  have hsquare : Tendsto (fun n => ‖d n‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [restL2_norm_sq]
    simpa only [Pi.pow_apply, integral_zero] using hint
  have hnorm := Real.continuous_sqrt.continuousAt.tendsto.comp hsquare
  rw [Real.sqrt_zero] at hnorm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact hnorm.congr' (Eventually.of_forall fun n => Real.sqrt_sq (norm_nonneg _))

private theorem conjRestMul_tendsto (ϑ : Cutoff) (i j : Spins 3)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    {G : ℕ → RestL2} {g : RestL2} (hG : Tendsto G atTop (𝓝 g)) :
    Tendsto (fun n => conjRestMul ϑ (a n) i j (G n)) atTop (𝓝 (conjRestMul ϑ 0 i j g)) := by
  have hdiff : Tendsto (fun n => conjRestMul ϑ (a n) i j (G n) - conjRestMul ϑ (a n) i j g)
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun n => norm_conjRestMul_sub_le ϑ (a n) i j (G n) g)
      (tendsto_iff_norm_sub_tendsto_zero.mp hG)
  simpa only [sub_add_cancel, zero_add] using hdiff.add (conjRestMul_fixed_tendsto ϑ i j ha g)

/-- The signed radial residual vanishes in the zoomed dual pairing for bounded inputs
and strongly convergent tests. -/
theorem softRestDual_tendsto (ϑ : Cutoff) {w : ℝ} (hw : 0 < w) (i j : Spins 3)
    {a t : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (out : Bool) (ht : Tendsto t atTop (if out then atTop else atBot))
    {F G : ℕ → RadialProductL2 softRestBaseMeasure}
    {g : RadialProductL2 softRestBaseMeasure} {L : ℝ}
    (hF : ∀ n, ‖F n‖ ≤ L) (hG : Tendsto G atTop (𝓝 g)) :
    Tendsto (fun n =>
      ⟪softRestMultiply ϑ (a n) i j
        (productRadialConjugate ϑ measurable_fst (radialFourierOperator ϑ w)
          (t n) (F n) - (if out then Complex.I else -Complex.I) • F n),
        G n⟫_ℂ) atTop (𝓝 0) := by
  let σ : ℂ := if out then Complex.I else -Complex.I
  let T := radialProductOperator softRestBaseMeasure (radialFourierOperator ϑ w)
  let U (s : ℝ) : RestL2 ≃ₗᵢ[ℂ] RestL2 := productRadialPhaseUnitary ϑ measurable_fst s
  let K (s : ℝ) : RestL2 →L[ℂ] RestL2 :=
    ((U s).symm : RestL2 →L[ℂ] RestL2).comp (T.comp (U s : RestL2 →L[ℂ] RestL2))
  let D (s : ℝ) : RestL2 →L[ℂ] RestL2 := K s - σ • (1 : RestL2 →L[ℂ] RestL2)
  have hK (s : ℝ) (x y : RestL2) : ⟪K s x, y⟫_ℂ = -⟪x, K s y⟫_ℂ := by
    change ⟪(U s).symm (T (U s x)), y⟫_ℂ = -⟪x, (U s).symm (T (U s y))⟫_ℂ
    rw [← (U s).inner_map_map ((U s).symm (T (U s x))) y,
      ← (U s).inner_map_map x ((U s).symm (T (U s y))), LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply]
    exact radialProductOperator_skew_inner _ _ (radialFourierOperator_adjoint ϑ w) _ _
  have hD (s : ℝ) (x y : RestL2) : ⟪D s x, y⟫_ℂ = -⟪x, D s y⟫_ℂ := by
    have hs : conj σ = -σ := by cases out <;> simp [σ]
    change ⟪K s x - σ • x, y⟫_ℂ = -⟪x, K s y - σ • y⟫_ℂ
    rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hK]
    change -⟪x, K s y⟫_ℂ - conj σ * ⟪x, y⟫_ℂ = -(⟪x, K s y⟫_ℂ - σ * ⟪x, y⟫_ℂ)
    rw [hs]
    ring
  have hbound (s : ℝ) (x : RestL2) : ‖D s x‖ ≤ (‖T‖ + 1) * ‖x‖ := by
    have hs : ‖σ‖ = 1 := by cases out <;> simp [σ]
    change ‖(U s).symm (T (U s x)) - σ • x‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    rw [(U s).symm.norm_map, norm_smul, hs, add_mul]
    exact add_le_add (by simpa only [(U s).norm_map] using T.le_opNorm (U s x)) le_rfl
  let H (n : ℕ) := conjRestMul ϑ (a n) i j (G n)
  let h := conjRestMul ϑ 0 i j g
  have hH : Tendsto H atTop (𝓝 h) := conjRestMul_tendsto ϑ i j ha hG
  have hfixed : Tendsto (fun n => D (t n) h) atTop (𝓝 0) := by
    have hlim := (productRadialFourierOperator_free_conjugates ϑ measurable_fst hw out h).comp ht
    change Tendsto (fun n => productRadialConjugate ϑ measurable_fst
      (radialFourierOperator ϑ w) (t n) h - σ • h) atTop (𝓝 0)
    simpa only [σ, sub_self, Function.comp_apply] using hlim.sub_const (σ • h)
  have hdiff : Tendsto (fun n => D (t n) (H n - h)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => hbound (t n) (H n - h)) ?_
    simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hH).const_mul (‖T‖ + 1)
  have hmoving : Tendsto (fun n => D (t n) (H n)) atTop (𝓝 0) := by
    simpa only [← map_add, sub_add_cancel, zero_add] using hdiff.add hfixed
  have hupper : Tendsto (fun n => L * ‖D (t n) (H n)‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_zero_iff_norm_tendsto_zero.mp hmoving).const_mul L
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hupper
  change ‖⟪softRestMultiply ϑ (a n) i j (D (t n) (F n)), G n⟫_ℂ‖ ≤ L * ‖D (t n) (H n)‖
  rw [softRestMultiply_inner]
  change ‖⟪D (t n) (F n), H n⟫_ℂ‖ ≤ _
  rw [hD, norm_neg]
  exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
    (mul_le_mul_of_nonneg_right (hF n) (norm_nonneg _))

end QG.Scalar.Scattering
