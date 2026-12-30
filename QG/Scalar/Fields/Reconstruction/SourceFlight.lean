import QG.Scalar.Fields.Reconstruction.StrongSourceODE
import QG.Scalar.Fields.Reconstruction.SourceSymbol
import QG.Spectral.Translations

/-! Interaction-picture evolution and the first variation of the stress-source flight. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff ComplexConjugate InnerProductSpace NNReal Topology

namespace QG.Scalar.Fields
open ScalarModel

variable {H : Hilbert}

/-- Operator-norm boundedness on every compact time interval. -/
private def TimeBounded (B : ℝ → Op H) : Prop :=
  ∀ s t : ℝ, ∃ M : ℝ≥0, ∀ u ∈ Icc s t, ‖B u‖ ≤ M

private theorem applied_continuous {B : ℝ → Op H}
    (hc : ∀ v, Continuous (fun t => B t v)) (hb : TimeBounded B)
    {z : ℝ → H.E} (hz : Continuous z) : Continuous (fun t => B t (z t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨M, hM⟩ := hb (t - 1) (t + 1)
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h₁ : Tendsto (fun s => dist (z s) (z t)) (𝓝 t) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp (hz.continuousAt (x := t))
  have h₂ : Tendsto (fun s => dist (B s (z t)) (B t (z t))) (𝓝 t) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp ((hc (z t)).continuousAt (x := t))
  have hbound : Tendsto (fun s => (M : ℝ) * dist (z s) (z t) +
      dist (B s (z t)) (B t (z t))) (𝓝 t) (𝓝 0) := by
    simpa only [mul_zero, zero_add] using (h₁.const_mul (M : ℝ)).add h₂
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hbound
  filter_upwards [Icc_mem_nhds (show t - 1 < t by linarith)
    (show t < t + 1 by linarith)] with s hs
  apply (dist_triangle _ (B s (z t)) _).trans
  apply add_le_add_left
  exact ((B s).lipschitzWith.dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_right (hM s hs) dist_nonneg)

private theorem duhamel {B : ℝ → Op H} (hc : ∀ v, Continuous (fun t => B t v))
    (hb : TimeBounded B) {V : ℝ → Unitary H H} (hzero : ∀ v, V 0 v = v)
    (hd : ∀ t v, HasDerivAt (fun s => V s v) (B t (V t v)) t) (t : ℝ) (v : H.E) :
    V t v - v = ∫ s in (0 : ℝ)..t, B s (V s v) := by
  have hcont := applied_continuous hc hb
    (continuous_iff_continuousAt.mpr fun s => (hd s v).continuousAt)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hd s v) (hcont.intervalIntegrable 0 t), hzero]

private theorem norm_evolution_sub_le {B : ℝ → Op H} (hc : ∀ v, Continuous (fun t => B t v))
    (hb : TimeBounded B) {V : ℝ → Unitary H H} (hzero : ∀ v, V 0 v = v)
    (hd : ∀ t v, HasDerivAt (fun s => V s v) (B t (V t v)) t) {t C : ℝ}
    (hC : ∀ s ∈ uIcc 0 t, ‖B s‖ ≤ C) (v : H.E) :
    ‖V t v - v‖ ≤ C * ‖v‖ * |t| := by
  rw [duhamel hc hb hzero hd t v]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s => B s (V s v)) (C := C * ‖v‖) (a := 0) (b := t) (fun s hs => by
      simpa only [LinearIsometryEquiv.norm_map] using
        ((B s).le_opNorm (V s v)).trans
          (mul_le_mul_of_nonneg_right (hC s (uIoc_subset_uIcc hs)) (norm_nonneg _)))
  simpa only [sub_zero] using h

private theorem abs_le_of_mem_uIcc_zero {s t : ℝ} (h : s ∈ uIcc 0 t) : |s| ≤ |t| := by
  rcases le_total 0 t with ht | ht
  · rw [uIcc_of_le ht] at h
    simpa only [abs_of_nonneg h.1, abs_of_nonneg ht] using h.2
  · rw [uIcc_of_ge ht] at h
    rw [abs_of_nonpos h.2, abs_of_nonpos ht]
    exact neg_le_neg h.1

private theorem norm_generator_le {B D : Op H} {a M ε : ℝ} (ha : a ≠ 0)
    (hB : ‖a⁻¹ • B - D‖ ≤ ε) (hD : ‖D‖ ≤ M) :
    ‖B‖ ≤ |a| * (M + ε) := by
  calc
    ‖B‖ = ‖a • (a⁻¹ • B)‖ := by rw [smul_smul, mul_inv_cancel₀ ha, one_smul]
    _ ≤ |a| * (M + ε) := by
      rw [norm_smul, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      calc
        ‖a⁻¹ • B‖ ≤ ‖a⁻¹ • B - D‖ + ‖D‖ := norm_le_norm_sub_add _ _
        _ ≤ M + ε := by linarith

private theorem normalized_integrand_bound {B D : Op H} {a M ε : ℝ}
    (hB : ‖a⁻¹ • B - D‖ ≤ ε) (hD : ‖D‖ ≤ M) (u v : H.E) :
    ‖a⁻¹ • B u - D v‖ ≤ ε * ‖u‖ + M * ‖u - v‖ := by
  have h : a⁻¹ • B u - D v = (a⁻¹ • B - D) u + D (u - v) := by
    simp only [map_sub, sub_apply, smul_apply]
    abel
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add
    (((a⁻¹ • B - D).le_opNorm u).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _)))
    ((D.le_opNorm (u - v)).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))))

private theorem evolution_variation {B : ℝ → ℝ → Op H} {D : ℝ → Op H}
    (hc : ∀ a v, Continuous (fun t => B a t v)) (hb : ∀ a, TimeBounded (B a))
    (hDc : ∀ v, Continuous (fun t => D t v)) (hDb : TimeBounded D)
    (hscale : ∀ t ε : ℝ, 0 < ε → ∀ᶠ a in 𝓝[≠] (0 : ℝ),
      ∀ s ∈ uIcc 0 t, ‖a⁻¹ • B a s - D s‖ ≤ ε)
    {V : ℝ → ℝ → Unitary H H} (hzero : ∀ a v, V a 0 v = v)
    (hfree : ∀ t v, V 0 t v = v)
    (hd : ∀ a t v, HasDerivAt (fun s => V a s v) (B a t (V a t v)) t)
    (t : ℝ) (v : H.E) :
    HasDerivAt (fun a => V a t v) (∫ s in (0 : ℝ)..t, D s v) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add, hfree]
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨M, hM⟩ := hDb (min 0 t) (max 0 t)
  let ε := min 1 (δ / (2 * (‖v‖ * |t| + 1)))
  have hε : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hεsmall : ε * (‖v‖ * |t|) < δ / 2 := by
    have hε' : ε ≤ δ / (2 * (‖v‖ * |t| + 1)) := min_le_right _ _
    have hε'' := (le_div_iff₀ (by positivity : 0 < 2 * (‖v‖ * |t| + 1))).1 hε'
    linarith
  let C := (M : ℝ) * ((M : ℝ) + 1) * ‖v‖ * |t| ^ 2
  have hsmall : ∀ᶠ a : ℝ in 𝓝[≠] (0 : ℝ), |a| * C < δ / 2 := by
    have h : ContinuousAt (fun a : ℝ => |a| * C) 0 := by fun_prop
    exact (h.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const
      (by simpa using half_pos hδ)
  filter_upwards [hscale t ε hε, hsmall, self_mem_nhdsWithin] with a ha ha' ha₀
  have ha_ne : a ≠ 0 := ha₀
  have hB (s : ℝ) (hs : s ∈ uIcc 0 t) : ‖B a s‖ ≤ |a| * ((M : ℝ) + 1) :=
    (norm_generator_le ha_ne (ha s hs) (hM s hs)).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hε₁ _) (abs_nonneg _))
  have hV (s : ℝ) (hs : s ∈ uIcc 0 t) :
      ‖V a s v - v‖ ≤ |a| * ((M : ℝ) + 1) * ‖v‖ * |t| :=
    (norm_evolution_sub_le (hc a) (hb a) (hzero a) (hd a)
      (fun q hq => hB q (uIcc_subset_uIcc_left hs hq)) v).trans
        (mul_le_mul_of_nonneg_left (abs_le_of_mem_uIcc_zero hs) (by positivity))
  rw [dist_eq_norm, duhamel (hc a) (hb a) (hzero a) (hd a) t v,
    ← intervalIntegral.integral_smul, ← intervalIntegral.integral_sub]
  · have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s => a⁻¹ • B a s (V a s v) - D s v)
      (C := ε * ‖v‖ + (M : ℝ) * (|a| * ((M : ℝ) + 1) * ‖v‖ * |t|))
      (fun s h => by
        have hs := uIoc_subset_uIcc h
        have hh := normalized_integrand_bound (ha s hs) (hM s hs) (V a s v) v
        rw [LinearIsometryEquiv.norm_map] at hh
        exact hh.trans (add_le_add_right (mul_le_mul_of_nonneg_left (hV s hs) M.2) _))
    apply hnorm.trans_lt
    rw [sub_zero]
    calc
      _ = ε * (‖v‖ * |t|) + |a| * C := by dsimp [C]; ring
      _ < δ := by linarith
  · exact ((applied_continuous (hc a) (hb a)
      (continuous_iff_continuousAt.mpr fun s => (hd a s v).continuousAt)).const_smul
        (a⁻¹ : ℝ)).intervalIntegrable 0 t
  · exact (hDc v).intervalIntegrable 0 t

private theorem timeBounded_of_continuous {B : ℝ → Op H} (hB : Continuous B) : TimeBounded B := by
  intro s t
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hB.norm.continuousOn
  exact ⟨⟨max M 0, le_max_right _ _⟩, fun u hu =>
    (hM ⟨u, hu, rfl⟩).trans (le_max_left _ _)⟩

private theorem exists_interval_operator (D : ℝ → Op H) (hDc : ∀ v, Continuous (fun t => D t v))
    (hDb : TimeBounded D) (t : ℝ) :
    ∃ T : Op H, ∀ v, T v = ∫ s in (0 : ℝ)..t, D s v := by
  obtain ⟨M, hM⟩ := hDb (min 0 t) (max 0 t)
  let T : H.E →ₗ[ℂ] H.E :=
    { toFun := fun v => ∫ s in (0 : ℝ)..t, D s v
      map_add' := fun u v => by
        simp only [map_add, intervalIntegral.integral_add
          ((hDc u).intervalIntegrable 0 t) ((hDc v).intervalIntegrable 0 t)]
      map_smul' := fun z v => by
        simp only [map_smul, intervalIntegral.integral_smul, RingHom.id_apply] }
  have hb (v : H.E) : ‖T v‖ ≤ ((M : ℝ) * |t|) * ‖v‖ := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s => D s v) (C := (M : ℝ) * ‖v‖) (a := 0) (b := t)
      (fun s hs => ((D s).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hM s (uIoc_subset_uIcc hs)) (norm_nonneg _)))
    simpa only [T, LinearMap.coe_mk, AddHom.coe_mk, sub_zero, mul_right_comm] using hb
  exact ⟨T.mkContinuous _ hb, fun _ => rfl⟩

private theorem unitaryOp_bound (W : Unitary H H) : ‖unitaryOp W‖ ≤ 1 :=
  (unitaryOp W).opNorm_le_bound zero_le_one fun v => by
    change ‖W v‖ ≤ 1 * ‖v‖
    rw [W.norm_map, one_mul]

private theorem pullOp_bound (W : Unitary H H) (Q : Op H) : ‖pullOp W Q‖ ≤ ‖Q‖ :=
  (pullOp W Q).opNorm_le_bound (norm_nonneg _) fun v => by
    change ‖W.symm (Q (W v))‖ ≤ ‖Q‖ * ‖v‖
    simpa only [LinearIsometryEquiv.norm_map] using Q.le_opNorm (W v)

private theorem unitary_moving {W : ℝ → Unitary H H}
    (hW : ∀ v, Continuous (fun t => W t v)) {z : ℝ → H.E} (hz : Continuous z) :
    Continuous (fun t => W t (z t)) :=
  applied_continuous (B := fun t => unitaryOp (W t)) hW
    (fun _ _ => ⟨1, fun t _ => unitaryOp_bound (W t)⟩) hz

private theorem pullOp_continuous {W : ℝ → Unitary H H}
    (hW : ∀ v, Continuous (fun t => W t v))
    (hWi : ∀ v, Continuous (fun t => (W t).symm v))
    {Q : ℝ → Op H} (hQ : Continuous Q) (v : H.E) :
    Continuous (fun t => pullOp (W t) (Q t) v) := by
  exact unitary_moving hWi (applied_continuous (fun u => hQ.clm_apply continuous_const)
    (timeBounded_of_continuous hQ) (hW v))

private theorem scaled_pull_skew (W : Unitary H H) {Q : Op H}
    (hQ : IsSelfAdjoint Q) {k : ℂ} (hk : conj k = -k) :
    (k • pullOp W Q).adjoint = -(k • pullOp W Q) := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro u v
  change ⟪-(k • W.symm (Q (W u))), v⟫_ℂ = ⟪u, k • W.symm (Q (W v))⟫_ℂ
  rw [inner_neg_left, inner_smul_left, hk, neg_mul, neg_neg, inner_smul_right,
    W.symm.inner_map_eq_flip, LinearIsometryEquiv.symm_symm, ← W.inner_map_eq_flip]
  exact congrArg (fun z => k * z) (hQ.isSymmetric (W u) (W v))

variable {c : Constants} {x : Realized c} {n : ℕ}

open Recognition in
private theorem physicalWait_zero (v : x.H.E) : x.wait 0 v = v := by
  rw [Realized.wait, x.D.wait, forwardWave, neg_zero, zero_div, waveZero, boundedOne]

open Recognition Spectral in
private theorem physicalWait_continuous (v : x.H.E) : Continuous (fun t => x.wait t v) := by
  simp only [Realized.wait, Dynamics.wait]
  apply continuous_iff_continuousAt.mpr
  intro t
  refine boundedTendsto x.D.energy (forwardBB c.hbar) (forwardBB c.hbar t) v (C := 1)
    (Eventually.of_forall fun s => Eventually.of_forall fun e => by rw [forwardWave, waveNorm]) ?_
  filter_upwards with e
  have h : Continuous (fun s => forward c.hbar s e) := by unfold forward; fun_prop
  exact h.continuousAt

private theorem physicalWait_symm (t : ℝ) (v : x.H.E) : (x.wait t).symm v = x.wait (-t) v := by
  apply (x.wait t).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  change v = x.D.S.act (.wait t) (x.D.S.act (.wait (-t)) v)
  rw [x.D.S.wait_add, add_neg_cancel]
  exact (physicalWait_zero v).symm

/-- A norm-continuous family of quantized sources with a first-order expansion uniform on
each signed time interval gives the actual interaction-picture source flight. The
integrated response is minus twice the free conjugate of the source derivative. -/
theorem sourceFlight_of_uniform_derivative (w : Field x) (b : ℕ → Amp) (L η : ℝ)
    (hη : 0 < η) (A : ℝ → ℝ → (Fin n → ℝ) → ℝ) (Q : ℝ → ℝ → Op x.H)
    (D : ℝ → Op x.H) (hquant : ∀ a, |a| < η → ∀ t, PositiveQuant w b L (A a t) (Q a t))
    (hQc : ∀ a, |a| < η → Continuous (Q a)) (hDc : Continuous D)
    (hQ0 : ∀ t, Q 0 t = 0)
    (hscale : ∀ t ε : ℝ, 0 < ε → ∀ᶠ a in 𝓝[≠] (0 : ℝ),
      ∀ s ∈ uIcc 0 t, ‖a⁻¹ • Q a s - D s‖ ≤ ε) :
    ∃ (U : ℝ → ℝ → Unitary x.H x.H) (R : ℝ → Op x.H),
      SourceFlight w b L η A U ∧
      (∀ t v, R t v = (-2 : ℝ) • ∫ s in (0 : ℝ)..t, (x.wait (L * s)).symm (D s (x.wait (L * s) v))) ∧
      ∀ t v, HasDerivAt (fun a => (U 0 t).symm (U a t v))
        ((Complex.I * (L ^ 2 / (2 * c.hbar) : ℝ)) • R t v) 0 := by
  let W (t : ℝ) := x.wait (L * t)
  have hW (v : x.H.E) : Continuous (fun t => W t v) :=
    (physicalWait_continuous v).comp (continuous_const.mul continuous_id)
  have hWi (v : x.H.E) : Continuous (fun t => (W t).symm v) := by
    simp only [W, physicalWait_symm]
    exact (physicalWait_continuous v).comp (continuous_const.mul continuous_id).neg
  let P (a t : ℝ) := if |a| < η then Q a t else 0
  have hP (a : ℝ) : Continuous (P a) := by
    by_cases ha : |a| < η
    · simpa only [P, ite_eq_left ha] using hQc a ha
    · simpa only [P, ite_eq_right ha] using (continuous_const : Continuous (fun _ : ℝ => (0 : Op x.H)))
  have hPsa (a t : ℝ) : IsSelfAdjoint (P a t) := by
    by_cases ha : |a| < η
    · simpa only [P, ite_eq_left ha] using (hquant a ha t).2.2.1
    · simp [P, ha]
  let k := -Complex.I * (L ^ 2 / c.hbar : ℝ)
  let B (a t : ℝ) := k • pullOp (W t) (P a t)
  let G (t : ℝ) := pullOp (W t) (D t)
  let E (t : ℝ) := k • G t
  have hk : conj k = -k := by simp [k]
  have hBskew (a t : ℝ) : (B a t).adjoint = -B a t := scaled_pull_skew _ (hPsa a t) hk
  have hBc (a : ℝ) (v : x.H.E) : Continuous (fun t => B a t v) :=
    (pullOp_continuous hW hWi (hP a) v).const_smul k
  have hGc (v : x.H.E) : Continuous (fun t => G t v) := pullOp_continuous hW hWi hDc v
  have hEc (v : x.H.E) : Continuous (fun t => E t v) := (hGc v).const_smul k
  have hBb (a : ℝ) : TimeBounded (B a) := by
    intro s t
    obtain ⟨M, hM⟩ := timeBounded_of_continuous (hP a) s t
    refine ⟨‖k‖₊ * M, fun u hu => ?_⟩
    simp only [B, norm_smul, NNReal.coe_mul, coe_nnnorm]
    exact mul_le_mul_of_nonneg_left ((pullOp_bound _ _).trans (hM u hu)) (norm_nonneg _)
  have hGb : TimeBounded G := by
    intro s t
    obtain ⟨M, hM⟩ := timeBounded_of_continuous hDc s t
    exact ⟨M, fun u hu => (pullOp_bound _ _).trans (hM u hu)⟩
  have hEb : TimeBounded E := by
    intro s t
    obtain ⟨M, hM⟩ := hGb s t
    refine ⟨‖k‖₊ * M, fun u hu => ?_⟩
    simp only [E, norm_smul, NNReal.coe_mul, coe_nnnorm]
    exact mul_le_mul_of_nonneg_left (hM u hu) (norm_nonneg _)
  have hsc (t ε : ℝ) (hε : 0 < ε) : ∀ᶠ a in 𝓝[≠] (0 : ℝ),
      ∀ s ∈ uIcc 0 t, ‖a⁻¹ • B a s - E s‖ ≤ ε := by
    have hnear : ∀ᶠ a in 𝓝[≠] (0 : ℝ), |a| < η :=
      (continuous_abs.continuousAt.tendsto.eventually_lt_const
        (by simpa only [abs_zero] using hη)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hscale t (ε / (‖k‖ + 1)) (by positivity), hnear] with a ha ha'
    intro s hs
    have heq : a⁻¹ • B a s - E s = k • pullOp (W s) (a⁻¹ • Q a s - D s) := by
      apply ContinuousLinearMap.ext
      intro v
      change a⁻¹ • (k • (W s).symm (P a s (W s v))) -
        k • (W s).symm (D s (W s v)) =
        k • (W s).symm ((a⁻¹ • Q a s - D s) (W s v))
      simp only [P, ite_eq_left ha', sub_apply, smul_apply, map_sub, ← Complex.coe_smul,
        map_smul, smul_sub, smul_comm (a⁻¹ : ℂ) k, Complex.ofReal_inv]
    rw [heq, norm_smul]
    calc
      _ ≤ ‖k‖ * (ε / (‖k‖ + 1)) :=
        mul_le_mul_of_nonneg_left ((pullOp_bound _ _).trans (ha s hs)) (norm_nonneg _)
      _ ≤ ε := by
        rw [← mul_div_assoc]
        refine (div_le_iff₀ (by positivity)).mpr ?_
        nlinarith [norm_nonneg k]
  choose V hV hV' using fun a => exists_strongUnitaryEvolution (B a) (hBskew a) (hBc a) (hBb a) 0
  have hV0 (t : ℝ) (v : x.H.E) : V 0 t v = v := by
    have hz (s : ℝ) : HasDerivAt (fun t => V 0 t v) 0 s := by
      simpa [B, P, hη, hQ0, pullOp] using hV' 0 s v
    exact (is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt)
      (fun s => (hz s).deriv) t 0).trans (hV 0 v)
  choose T hT using exists_interval_operator G hGc hGb
  let U (a t : ℝ) := (V a t).trans (W t)
  let R (t : ℝ) := (-2 : ℝ) • T t
  refine ⟨U, R, ?_, ?_, ?_⟩
  · intro a ha
    refine ⟨fun v => ?_, fun t => ⟨Q a t, hquant a ha t, fun v => ?_⟩⟩
    · change x.wait (L * 0) (V a 0 v) = v
      rw [mul_zero, hV, physicalWait_zero]
    · have hd := hV' a t v
      simp only [B, P, ite_eq_left ha] at hd
      change HasDerivAt (fun s => V a s v)
        (k • (W t).symm (Q a t (W t (V a t v)))) t at hd
      simpa only [U, W, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
        using hd
  · intro t v
    change (-2 : ℝ) • T t v = (-2 : ℝ) • ∫ s in (0 : ℝ)..t, G s v
    rw [hT]
  · intro t v
    have hd := evolution_variation hBc hBb hEc hEb hsc hV hV0 hV' t v
    have hUt (a : ℝ) : (U 0 t).symm (U a t v) = V a t v := by
      apply (U 0 t).injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      simp only [U, LinearIsometryEquiv.trans_apply, hV0]
    simp_rw [hUt]
    have hR : (∫ s in (0 : ℝ)..t, E s v) =
        (Complex.I * (L ^ 2 / (2 * c.hbar) : ℝ)) • R t v := by
      change (∫ s in (0 : ℝ)..t, k • G s v) =
        (Complex.I * (L ^ 2 / (2 * c.hbar) : ℝ)) • ((-2 : ℝ) • T t v)
      rw [intervalIntegral.integral_smul, ← hT, ← Complex.coe_smul, smul_smul]
      congr 1
      dsimp [k]
      push_cast
      field_simp [show (c.hbar : ℂ) ≠ 0 from by exact_mod_cast c.quantum.ne']
    exact hR ▸ hd

/-- Construct the exact sourced physical flight directly from a jointly smooth
input symbol with common compact spatial support. Its derivative is the
oriented integral of the quantization of the scalar source derivative. -/
theorem sourceFlight_of_smooth_symbol (w : Field x) {b : ℕ → Amp} (hb : XBasis b)
    {L η : ℝ} (hL : 0 < L) (hη : 0 < η) (A : ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (hA : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × (Fin n → ℝ) => A p.1.1 p.1.2 p.2))
    {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hAz : ∀ a t z, z ∉ K → A a t z = 0) (hA0 : ∀ t z, A 0 t z = 0) :
    ∃ (U : ℝ → ℝ → Unitary x.H x.H) (R D : ℝ → Op x.H),
      SourceFlight w b L η A U ∧
      (∀ t, PositiveQuant w b L (fun z => deriv (fun a => A a t z) 0) (D t)) ∧
      Continuous D ∧
      (∀ t v, R t v = (-2 : ℝ) • ∫ s in (0 : ℝ)..t, (x.wait (L * s)).symm (D s (x.wait (L * s) v))) ∧
      ∀ t v, HasDerivAt (fun a => (U 0 t).symm (U a t v))
        ((Complex.I * (L ^ 2 / (2 * c.hbar) : ℝ)) • R t v) 0 := by
  obtain ⟨Q, D, hQ, hD, hQc, hDc, h0, hscale⟩ :=
    positiveQuant_source_family w hb hL A hA hK hAz hA0
  obtain ⟨U, R, hU, hR, hdiff⟩ :=
    sourceFlight_of_uniform_derivative w b L η hη A Q D (fun a _ => hQ a)
      (fun a _ => hQc a) hDc h0 hscale
  exact ⟨U, R, D, hU, hD, hDc, hR, hdiff⟩

end QG.Scalar.Fields
