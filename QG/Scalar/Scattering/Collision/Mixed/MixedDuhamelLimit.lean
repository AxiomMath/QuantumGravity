import QG.Scalar.Scattering.Collision.Mixed.MixedDuhamel

/-! Cutoff limits for the two-crossing formula, evaluated on columns. -/

noncomputable section
open Filter NormedSpace MeasureTheory Set
open scoped Interval Topology

namespace QG.Scalar.Scattering

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem continuous_triangle_inner {f : ℝ → ℝ → E}
    (hf : Continuous (Function.uncurry f)) :
    Continuous (fun s : ℝ => ∫ u in 0..s, f s u) := by
  let g (s u : ℝ) := f s (s * u)
  have hg : Continuous (Function.uncurry g) :=
    hf.comp (continuous_fst.prodMk (continuous_fst.mul continuous_snd))
  have hc : Continuous (fun s : ℝ => ∫ u in (0 : ℝ)..1, g s u) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact continuous_parametric_integral_of_continuous hg isCompact_Icc
  convert continuous_id.smul hc using 1
  funext s
  symm
  change (s • ∫ u in (0 : ℝ)..1, g s u) = ∫ u in 0..s, f s u
  simpa only [g, mul_zero, mul_one] using
    intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (f s) s

private theorem tendsto_interval_integral_of_const_bound {a b M : ℝ} (hab : a ≤ b)
    {f : ℕ → ℝ → E} {g : ℝ → E} (hf : ∀ n, Continuous (f n))
    (hbound : ∀ᶠ n in atTop, ∀ x ∈ Ioc a b, ‖f n x‖ ≤ M)
    (hlim : ∀ x ∈ Ioc a b, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x in a..b, f n x) atTop (𝓝 (∫ x in a..b, g x)) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
  · exact Eventually.of_forall fun n => (hf n).aestronglyMeasurable
  · filter_upwards [hbound] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hn x hx
  · exact integrableOn_const measure_Ioc_lt_top.ne
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hlim x hx

private theorem tendsto_triangle_integral {t C : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C)
    {Fn : ℕ → ℝ → ℝ → E} {F : ℝ → ℝ → E}
    (hFn : ∀ n, Continuous (Function.uncurry (Fn n)))
    (hpoint : ∀ s₂ s₁, Tendsto (fun n => Fn n s₂ s₁) atTop (𝓝 (F s₂ s₁)))
    (hbound : ∀ᶠ n in atTop, ∀ s₂ s₁, ‖Fn n s₂ s₁‖ ≤ C) :
    Tendsto (fun n => ∫ s₂ in 0..t, ∫ s₁ in 0..s₂, Fn n s₂ s₁) atTop
      (𝓝 (∫ s₂ in 0..t, ∫ s₁ in 0..s₂, F s₂ s₁)) := by
  have hinner (s₂ : ℝ) (hs₂ : 0 ≤ s₂) :
      Tendsto (fun n => ∫ s₁ in 0..s₂, Fn n s₂ s₁) atTop
        (𝓝 (∫ s₁ in 0..s₂, F s₂ s₁)) :=
    tendsto_interval_integral_of_const_bound hs₂
      (fun n => (hFn n).comp (continuous_const.prodMk continuous_id))
      (hbound.mono fun n hn s₁ _ => hn s₂ s₁) (fun s₁ _ => hpoint s₂ s₁)
  refine tendsto_interval_integral_of_const_bound (M := t * C) ht
    (fun n => continuous_triangle_inner (hFn n)) ?_ (fun s₂ hs₂ => hinner s₂ hs₂.1.le)
  filter_upwards [hbound] with n hn s₂ hs₂
  calc
    _ ≤ ∫ s₁ in 0..s₂, C :=
      intervalIntegral.norm_integral_le_of_norm_le hs₂.1.le
        (ae_of_all _ fun s₁ _ => hn s₂ s₁) intervalIntegrable_const
    _ = s₂ * C := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hs₂.2 hC

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "Op" => H →L[ℂ] H
local notation "U" => fun (A : Op) (s : ℝ) => exp (s • (Complex.I • A))

omit [CompleteSpace H] in
private theorem tendsto_contraction_apply {ι : Type*} {l : Filter ι}
    {A : ι → Op} {v : ι → H} {v₀ w : H}
    (hA : ∀ i, ‖A i‖ ≤ 1)
    (hstrong : Tendsto (fun i => A i v₀) l (𝓝 w))
    (hv : Tendsto v l (𝓝 v₀)) : Tendsto (fun i => A i (v i)) l (𝓝 w) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ (show
      Tendsto (fun i => ‖v i - v₀‖ + ‖A i v₀ - w‖) l (𝓝 0) from by
        simpa only [zero_add] using
          (tendsto_iff_norm_sub_tendsto_zero.mp hv).add
            (tendsto_iff_norm_sub_tendsto_zero.mp hstrong))
  intro i
  calc
    ‖A i (v i) - w‖ = ‖A i (v i - v₀) + (A i v₀ - w)‖ := by rw [map_sub]; abel_nf
    _ ≤ ‖A i (v i - v₀)‖ + ‖A i v₀ - w‖ := norm_add_le _ _
    _ ≤ ‖v i - v₀‖ + ‖A i v₀ - w‖ := by
      gcongr
      simpa only [one_mul] using
        ((A i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA i) (norm_nonneg _))

private theorem continuous_imaginary_exponential (A : Op) : Continuous (U A) := by
  let : NormedAlgebra ℚ Op := NormedAlgebra.restrictScalars ℚ ℂ Op
  exact exp_continuous.comp (continuous_id.smul continuous_const)

private theorem norm_imaginary_exponential_apply (A : Op) (hA : IsSelfAdjoint A)
    (t : ℝ) (v : H) : ‖U A t v‖ = ‖v‖ := by
  let : NormedAlgebra ℚ Op := NormedAlgebra.restrictScalars ℚ ℂ Op
  have hskew : t • (Complex.I • A) ∈ skewAdjoint Op := by
    rw [skewAdjoint.mem_iff, star_smul, star_smul, hA.star_eq]
    simp [Complex.conj_I]
  have hu := (Unitary.mem_iff.mp (exp_mem_unitary_of_mem_skewAdjoint hskew)).1
  exact ((U A t).norm_map_iff_adjoint_comp_self.mpr hu) v

private theorem norm_imaginary_exponential_le (A : Op) (hA : IsSelfAdjoint A) (t : ℝ) :
    ‖U A t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [norm_imaginary_exponential_apply A hA t v, one_mul]

omit [CompleteSpace H] in
private theorem tendsto_op_apply {ι : Type*} {l : Filter ι}
    {A : ι → Op} {V : Op} {v : ι → H} {w : H}
    (hA : Tendsto A l (𝓝 V)) (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun i => A i (v i)) l (𝓝 (V w)) := by
  have hc : Continuous (fun q : Op × H => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hc.tendsto (V, w)).comp (hA.prodMk_nhds hv)

private def crossing (B V : Op) (G : ℝ → Op) (t s₂ s₁ : ℝ) : Op :=
  U B (t - s₂) * V.adjoint * G (s₂ - s₁) * V * U B s₁

private theorem continuous_crossing (B V : Op) {G : ℝ → Op}
    (hG : Continuous G) (t : ℝ) : Continuous (Function.uncurry (crossing B V G t)) := by
  have hU := continuous_imaginary_exponential B
  exact ((((hU.comp (continuous_const.sub continuous_fst)).mul continuous_const).mul
    (hG.comp (continuous_fst.sub continuous_snd))).mul continuous_const).mul
    (hU.comp continuous_snd)

omit [CompleteSpace H] in
private theorem tendsto_compression_apply (K : ℕ → Op) (P B : Op) (G : ℝ → Op)
    (hG : ∀ s v, Tendsto (fun n => U (K n) s v) atTop (𝓝 (G s v))) (t : ℝ) (w : H) :
    Tendsto (fun n => (P * (U (K n) t - 1) * P - (U B t - 1)) w) atTop
      (𝓝 ((P * (G t - 1) * P - (U B t - 1)) w)) := by
  simp only [sub_apply, mul_apply_eq_comp, one_apply_eq_self]
  exact (P.continuous.tendsto _ |>.comp ((hG t (P w)).sub tendsto_const_nhds)).sub
    tendsto_const_nhds

private theorem tendsto_crossing_apply (K Vn : ℕ → Op) (B V : Op) (G : ℝ → Op)
    (hK : ∀ n, IsSelfAdjoint (K n)) (hV : Tendsto Vn atTop (𝓝 V))
    (hG : ∀ s v, Tendsto (fun n => U (K n) s v) atTop (𝓝 (G s v)))
    (t s₂ s₁ : ℝ) (w : H) :
    Tendsto (fun n => crossing B (Vn n) (U (K n)) t s₂ s₁ w) atTop
      (𝓝 (crossing B V G t s₂ s₁ w)) := by
  let x := U B s₁ w
  have hright : Tendsto (fun n => Vn n x) atTop (𝓝 (V x)) :=
    tendsto_op_apply hV tendsto_const_nhds
  have hmiddle := tendsto_contraction_apply
    (fun n => norm_imaginary_exponential_le (K n) (hK n) (s₂ - s₁))
    (hG (s₂ - s₁) (V x)) hright
  have hleft : Tendsto (fun n => (Vn n).adjoint) atTop (𝓝 V.adjoint) :=
    (ContinuousLinearMap.adjoint.continuous.tendsto V).comp hV
  have houter : Tendsto (fun _ : ℕ => U B (t - s₂)) atTop (𝓝 (U B (t - s₂))) :=
    tendsto_const_nhds
  simpa only [crossing, mul_apply_eq_comp, x] using
    tendsto_op_apply houter (tendsto_op_apply hleft hmiddle)

private theorem norm_crossing_apply_le (K B V : Op)
    (hK : IsSelfAdjoint K) (hB : IsSelfAdjoint B) (t s₂ s₁ : ℝ) (w : H) :
    ‖crossing B V (U K) t s₂ s₁ w‖ ≤ ‖V‖ ^ 2 * ‖w‖ := by
  let x := U B s₁ w
  let y := U K (s₂ - s₁) (V x)
  change ‖U B (t - s₂) (V.adjoint y)‖ ≤ _
  rw [norm_imaginary_exponential_apply B hB, pow_two, mul_assoc]
  calc
    _ ≤ ‖V.adjoint‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := by
      rw [ContinuousLinearMap.adjoint.norm_map,
        show ‖y‖ = ‖V x‖ from norm_imaginary_exponential_apply K hK _ _]
      have hx : ‖x‖ = ‖w‖ := norm_imaginary_exponential_apply B hB _ _
      have hv := V.le_opNorm x
      rw [hx] at hv
      exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)

omit [CompleteSpace H] in
private theorem triangle_integral_apply (C : ℝ → ℝ → Op)
    (hc : Continuous (Function.uncurry C)) (t : ℝ) (w : H) :
    (∫ s₂ in 0..t, ∫ s₁ in 0..s₂, C s₂ s₁) w =
      ∫ s₂ in 0..t, ∫ s₁ in 0..s₂, C s₂ s₁ w := by
  let T (s₂ : ℝ) := ∫ s₁ in 0..s₂, C s₂ s₁
  have hT : IntervalIntegrable T volume 0 t := (continuous_triangle_inner hc).intervalIntegrable 0 t
  change (∫ s₂ in 0..t, T s₂) w = _
  calc
    _ = ∫ s₂ in 0..t, T s₂ w := ContinuousLinearMap.intervalIntegral_apply hT w
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro s₂ _
      have hcs : Continuous (C s₂) := hc.comp (continuous_const.prodMk continuous_id)
      exact ContinuousLinearMap.intervalIntegral_apply (hcs.intervalIntegrable 0 s₂) w

private theorem cutoff_duhamel_apply (K P : Op) (hK : IsSelfAdjoint K)
    (hP : IsStarProjection P) (t : ℝ) (w : H) :
    let B := P * K * P
    let V := (1 - P) * K * P
    (P * (U K t - 1) * P - (U B t - 1)) w =
      -(∫ s₂ in 0..t, ∫ s₁ in 0..s₂, crossing B V (U K) t s₂ s₁ w) := by
  dsimp only
  let B := P * K * P
  let V := (1 - P) * K * P
  let C := crossing B V (U K) t
  have hc : Continuous (Function.uncurry C) :=
    continuous_crossing B V (continuous_imaginary_exponential K) t
  have h₀ := exponential_compression_duhamel K P hK hP t
  change P * (U K t - 1) * P - (U B t - 1) = -(∫ s₂ in 0..t, ∫ s₁ in 0..s₂, C s₂ s₁) at h₀
  exact (congrArg (fun L : Op => L w) h₀).trans
    (congrArg Neg.neg (triangle_integral_apply C hc t w))

set_option maxHeartbeats 400000 in
/-- The two-crossing identity passes to a strong limit on each vector when
the diagonal is fixed and the two crossing maps converge in operator norm.
The limit group appears between the two crossings. -/
theorem strong_limit_exponential_compression_duhamel
    (K : ℕ → Op) (P B V : Op) (G : ℝ → Op)
    (hK : ∀ n, IsSelfAdjoint (K n)) (hP : IsStarProjection P)
    (hB : ∀ᶠ n in atTop, P * K n * P = B)
    (hV : Tendsto (fun n => (1 - P) * K n * P) atTop (𝓝 V))
    (hG : ∀ s v, Tendsto (fun n => U (K n) s v) atTop (𝓝 (G s v)))
    {t : ℝ} (ht : 0 ≤ t) (w : H) :
    (P * (G t - 1) * P - (U B t - 1)) w =
      -(∫ s₂ in 0..t, ∫ s₁ in 0..s₂, (U B (t - s₂) * V.adjoint *
        G (s₂ - s₁) * V * U B s₁) w) := by
  let Vn (n : ℕ) := (1 - P) * K n * P
  let Fn (n : ℕ) (s₂ s₁ : ℝ) := crossing B (Vn n) (U (K n)) t s₂ s₁ w
  let F (s₂ s₁ : ℝ) := crossing B V G t s₂ s₁ w
  have hBself : IsSelfAdjoint B := by
    obtain ⟨n, hn⟩ := hB.exists
    rw [← hn]
    simp only [IsSelfAdjoint, star_mul, hP.isSelfAdjoint.star_eq, (hK n).star_eq, mul_assoc]
  have hFn (n : ℕ) : Continuous (Function.uncurry (Fn n)) :=
    (continuous_crossing B (Vn n) (continuous_imaginary_exponential (K n)) t).clm_apply
      continuous_const
  have hpoint (s₂ s₁ : ℝ) : Tendsto (fun n => Fn n s₂ s₁) atTop (𝓝 (F s₂ s₁)) :=
    tendsto_crossing_apply K Vn B V G hK hV hG t s₂ s₁ w
  let C := (‖V‖ + 1) ^ 2 * ‖w‖
  have hbound : ∀ᶠ n in atTop, ∀ s₂ s₁, ‖Fn n s₂ s₁‖ ≤ C := by
    have hVn : ∀ᶠ n in atTop, ‖Vn n‖ < ‖V‖ + 1 :=
      hV.norm.eventually (gt_mem_nhds (lt_add_one ‖V‖))
    filter_upwards [hVn] with n hn s₂ s₁
    exact (norm_crossing_apply_le (K n) B (Vn n) (hK n) hBself t s₂ s₁ w).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn.le 2) (norm_nonneg _))
  have houter := tendsto_triangle_integral ht (show 0 ≤ C by dsimp [C]; positivity)
    hFn hpoint hbound
  have heq : ∀ᶠ n in atTop, -(∫ s₂ in 0..t, ∫ s₁ in 0..s₂, Fn n s₂ s₁) =
      (P * (U (K n) t - 1) * P - (U B t - 1)) w := by
    filter_upwards [hB] with n hn
    have hh := cutoff_duhamel_apply (K n) P (hK n) hP t w
    dsimp only at hh
    rw [hn] at hh
    exact hh.symm
  exact tendsto_nhds_unique (tendsto_compression_apply K P B G hG t w)
    (houter.neg.congr' heq)

/-- The quadratic operator norm bound survives the strong cutoff limit. -/
theorem strong_limit_norm_exponential_compression_le
    (K : ℕ → Op) (P B V : Op) (G : ℝ → Op)
    (hK : ∀ n, IsSelfAdjoint (K n)) (hP : IsStarProjection P)
    (hB : ∀ᶠ n in atTop, P * K n * P = B)
    (hV : Tendsto (fun n => (1 - P) * K n * P) atTop (𝓝 V))
    (hG : ∀ s v, Tendsto (fun n => U (K n) s v) atTop (𝓝 (G s v)))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖P * (G t - 1) * P - (U B t - 1)‖ ≤ t ^ 2 / 2 * ‖V‖ ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have hright : Tendsto (fun n => t ^ 2 / 2 * ‖(1 - P) * K n * P‖ ^ 2 * ‖w‖)
      atTop (𝓝 (t ^ 2 / 2 * ‖V‖ ^ 2 * ‖w‖)) :=
    ((tendsto_const_nhds.mul (hV.norm.pow 2)).mul tendsto_const_nhds)
  apply le_of_tendsto_of_tendsto (tendsto_compression_apply K P B G hG t w).norm hright
  filter_upwards [hB] with n hn
  calc
    _ ≤ ‖P * (U (K n) t - 1) * P - (U B t - 1)‖ * ‖w‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := by
      rw [← hn]
      exact mul_le_mul_of_nonneg_right (norm_exponential_compression_le (K n) P (hK n) hP ht)
        (norm_nonneg _)

end QG.Scalar.Scattering
