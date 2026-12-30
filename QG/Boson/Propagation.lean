import QG.Boson.Propagation.Duality
import QG.Recognition.Energy
import QG.Recognition.Stone
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Propagation in the range of a bounded weight using a commutator estimate. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Boson
open ScalarModel Recognition

private theorem exp_growth {f : ℝ → ℝ} {c : ℝ} (hf : Differentiable ℝ f)
    (hb : ∀ s, |deriv f s| ≤ c * f s) (t : ℝ) :
    f t ≤ Real.exp (c * |t|) * f 0 := by
  have hD (k s : ℝ) : HasDerivAt (fun u => Real.exp (k * u) * f u)
      (Real.exp (k * s) * (k * f s + deriv f s)) s := by
    convert (((hasDerivAt_id' s).const_mul k).exp.mul (hf s).hasDerivAt) using 1
    ring
  have hw : Real.exp (-c * |t|) * f t ≤ f 0 := by
    rcases le_total 0 t with ht | ht
    · have ha := antitone_of_hasDerivAt_nonpos (hD (-c)) (fun s =>
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [(abs_le.mp (hb s)).2]))
      have he := ha ht
      simpa only [abs_of_nonneg ht, mul_zero, Real.exp_zero, one_mul] using he
    · have hm := monotone_of_hasDerivAt_nonneg (hD c) (fun s =>
        mul_nonneg (Real.exp_pos _).le (by linarith [(abs_le.mp (hb s)).1]))
      have he := hm ht
      simpa only [abs_of_nonpos ht, neg_mul_neg, mul_zero, Real.exp_zero, one_mul] using he
  calc
    _ = Real.exp (c * |t|) * (Real.exp (-c * |t|) * f t) := by
      rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le

private theorem group_zero {H : Hilbert} {U : ℝ → Unitary H H}
    (hu : ∀ s t v, U s (U t v) = U (s + t) v) (v : H.E) : U 0 v = v := by
  apply (U 0).injective
  rw [hu, zero_add]

private theorem orbit_graph {H : Hilbert} {A : Spectrum H} {U : ℝ → Unitary H H}
    (hU : Stone A U) (hu : ∀ s t v, U s (U t v) = U (s + t) v)
    {u w : H.E} (hw : Graph A.operator u w) (s : ℝ) :
    HasDerivAt (fun t => U t u) (Complex.I • U s w) s ∧
      Graph A.operator (U s u) (U s w) := by
  let T := (unitaryOp (U s)).restrictScalars ℝ
  have h₀ := ((hU.2 u w).mpr hw).tendsto_slope_zero
  simp only [zero_add, group_zero hu] at h₀
  have h₁ : Tendsto (fun t => T (t⁻¹ • (U t u - u))) (𝓝[≠] (0 : ℝ))
      (𝓝 (T (Complex.I • w))) := (T.continuous.tendsto (Complex.I • w)).comp h₀
  have he (t : ℝ) : T (t⁻¹ • (U t u - u)) = t⁻¹ • (U (s + t) u - U s u) := by
    rw [map_smul, map_sub]
    change t⁻¹ • (U s (U t u) - U s u) = _
    rw [hu]
  simp only [he] at h₁
  change Tendsto (fun t => t⁻¹ • (U (s + t) u - U s u)) (𝓝[≠] (0 : ℝ))
    (𝓝 (U s (Complex.I • w))) at h₁
  rw [map_smul] at h₁
  refine ⟨hasDerivAt_iff_tendsto_slope_zero.mpr h₁, (hU.2 _ _).mp ?_⟩
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  simpa only [zero_add, group_zero hu, hu, add_comm s] using h₁

private theorem graph_inner {H : Hilbert} (A : Spectrum H) {v w v' w' : H.E}
    (hv : Graph A.operator v v') (hw : Graph A.operator w w') :
    ⟪v', w⟫_ℂ = ⟪v, w'⟫_ℂ := by
  obtain ⟨hv, hv'⟩ := hv
  obtain ⟨hw, hw'⟩ := hw
  have h := realSymmetric A (f := id) measurable_id ⟨v, hv⟩ ⟨w, hw⟩
  change ⟪A.operator ⟨v, hv⟩, w⟫_ℂ = ⟪v, A.operator ⟨w, hw⟩⟫_ℂ at h
  rwa [hv', hw'] at h

private theorem weighted_inner_bound {H : Hilbert} (A : Spectrum H)
    (K L : Op H) (hk : IsSelfAdjoint K)
    (hl : ∀ v, Graph A.operator (K v) (L v)) {C : ℝ}
    (hb : ∀ v w, ‖⟪L v, w⟫_ℂ - ⟪v, L w⟫_ℂ‖ ≤ C * ‖v‖ * ‖K w‖)
    {y z : H.E} (hy : Graph A.operator y z) :
    |(Complex.I * ⟪K y, K z⟫_ℂ).re| ≤ C * ‖K y‖ ^ 2 := by
  have hK := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hk
  have hmain : ⟪K y, K z⟫_ℂ = ⟪L (K y), y⟫_ℂ :=
    (hK (K y) z).symm.trans (graph_inner A (hl (K y)) hy).symm
  have hconj : conj ⟪K y, L y⟫_ℂ = ⟪K y, L y⟫_ℂ :=
    (inner_conj_symm (L y) (K y)).trans (graph_inner A (hl y) (hl y))
  have him : (⟪K y, L y⟫_ℂ).im = 0 := by
    have he := congrArg Complex.im hconj
    simp only [Complex.conj_im] at he
    linarith
  have hdiff : (Complex.I * ⟪K y, K z⟫_ℂ).re =
      (Complex.I * (⟪L (K y), y⟫_ℂ - ⟪K y, L y⟫_ℂ)).re := by
    rw [hmain]
    simp [Complex.mul_re, him]
  rw [hdiff]
  calc
    _ ≤ ‖Complex.I * (⟪L (K y), y⟫_ℂ - ⟪K y, L y⟫_ℂ)‖ := Complex.abs_re_le_norm _
    _ = ‖⟪L (K y), y⟫_ℂ - ⟪K y, L y⟫_ℂ‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ _ := by simpa only [pow_two, mul_assoc] using hb (K y) y

private theorem weighted_norm_bound {H : Hilbert} {A : Spectrum H} {U : ℝ → Unitary H H}
    (hU : Stone A U) (hu : ∀ s t v, U s (U t v) = U (s + t) v)
    (K L : Op H) (hk : IsSelfAdjoint K) (hd : DenseRange K)
    (hl : ∀ v, Graph A.operator (K v) (L v)) {C : ℝ}
    (hb : ∀ v w, ‖⟪L v, w⟫_ℂ - ⟪v, L w⟫_ℂ‖ ≤ C * ‖v‖ * ‖K w‖)
    (t : ℝ) (v : H.E) : ‖K (U t v)‖ ≤ Real.exp (C * |t|) * ‖K v‖ := by
  apply hd.induction_on (p := fun v => ‖K (U t v)‖ ≤ Real.exp (C * |t|) * ‖K v‖) v
  · exact isClosed_le (K.continuous.comp (U t).continuous).norm
      (continuous_const.mul K.continuous.norm)
  intro a
  let f (s : ℝ) := ‖K (U s (K a))‖ ^ 2
  have hf (s : ℝ) : HasDerivAt f
      (2 * (Complex.I * ⟪K (U s (K a)), K (U s (L a))⟫_ℂ).re) s := by
    let : InnerProductSpace ℝ H.E := InnerProductSpace.rclikeToReal ℂ H.E
    have hK : HasDerivAt (fun t => K (U t (K a))) (K (Complex.I • U s (L a))) s :=
      (K.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (orbit_graph hU hu (hl a) s).1
    have h := hK.norm_sq
    change HasDerivAt f (2 * ⟪K (U s (K a)), K (Complex.I • U s (L a))⟫_ℝ) s at h
    rwa [map_smul, real_inner_eq_re_inner ℂ, RCLike.re_to_complex, inner_smul_right] at h
  have hderiv (s : ℝ) : |deriv f s| ≤ (2 * C) * f s := by
    rw [(hf s).deriv, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (weighted_inner_bound A K L hk hl hb (orbit_graph hU hu (hl a) s).2) (by norm_num)
  have hsq := exp_growth (fun s => (hf s).differentiableAt) hderiv t
  change ‖K (U t (K a))‖ ^ 2 ≤ Real.exp ((2 * C) * |t|) * ‖K (U 0 (K a))‖ ^ 2 at hsq
  rw [group_zero hu, show Real.exp ((2 * C) * |t|) = Real.exp (C * |t|)^2 by
    rw [pow_two, ← Real.exp_add]; congr 1; ring, ← mul_pow] at hsq
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))

/-- The Stone group preserves the range of the weight with an exponential bound. -/
theorem propagate {H : Hilbert} {A : Spectrum H} {U : ℝ → Unitary H H}
    (hU : Stone A U) (hu : ∀ s t v, U s (U t v) = U (s + t) v)
    (K L : Op H) (hk : IsSelfAdjoint K) (hd : DenseRange K)
    (hl : ∀ v, Graph A.operator (K v) (L v)) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ v w, ‖⟪L v, w⟫_ℂ - ⟪v, L w⟫_ℂ‖ ≤ C * ‖v‖ * ‖K w‖)
    (t : ℝ) (v : H.E) : ∃ w : H.E, U t (K v) = K w ∧
      ‖w‖ ≤ Real.exp (C * |t|) * ‖v‖ := by
  have he : 0 ≤ Real.exp (C * |t|) :=
    zero_le_one.trans (Real.one_le_exp (mul_nonneg hc (abs_nonneg t)))
  apply exists_of_inner_le K hk hd (mul_nonneg he (norm_nonneg _))
  intro y
  have h := (U t).inner_map_map (U (-t) y) (K v)
  rw [hu, add_neg_cancel, group_zero hu] at h
  have hK : ⟪K (U (-t) y), v⟫_ℂ = ⟪U (-t) y, K v⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hk) (U (-t) y) v
  rw [h, ← hK]
  calc
    _ ≤ ‖K (U (-t) y)‖ * ‖v‖ := norm_inner_le_norm _ _
    _ ≤ (Real.exp (C * |-t|) * ‖K y‖) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (weighted_norm_bound hU hu K L hk hd hl hb (-t) y) (norm_nonneg _)
    _ = _ := by rw [abs_neg, mul_right_comm]

end QG.Boson
