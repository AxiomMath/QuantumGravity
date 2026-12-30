import QG.Scalar.BlackHoles.Binding.Pressure.PressureHardReference

/-! Joint Cartesian derivative interpolation for the smooth hard reference. -/

noncomputable section

open Filter LineDeriv MeasureTheory NormedSpace
open scoped Classical ComplexOrder ENNReal InnerProductSpace Laplacian LineDeriv SchwartzMap Topology
open QG.ScalarModel QG.Witness QG.Recognition QG.Scalar.Geometry
open QG.Scalar.Binding.PressureSymmetricCounts
open QG.Scalar.Binding.PressureHardPhase QG.Scalar.Binding.PressureHardReference
open QG.Scalar.Binding.PressureHardExterior QG.Scalar.Binding.PressureExteriorReference
open QG.Scalar.Binding.PressureFourierThreshold (ambientSpace)

namespace QG.Scalar.Binding.PressureHardInterpolation

open private integral_sq_eq_lpNorm_sq lpNorm_nonneg_smul from QG.Scalar.BlackHoles.Binding.Pressure.PressureHardReference

variable {X : Type} [MeasurableSpace X] {m : Measure X}

/-- Repeated derivatives in one coordinate direction of the physical chart. -/
def axisPower (i : Axis) : ℕ → Wave → Wave
  | 0, f => f
  | n + 1, f => ∂_{axis i} (axisPower i n f)

private theorem inner_toLp (f g : Wave) :
    ⟪f.toLp 2, g.toLp 2⟫_ℂ = ∫ x, ⟪f x, g x⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp 2 volume, g.coeFn_toLp 2 volume] with x hf hg
  change ⟪f.toLp 2 volume x, g.toLp 2 volume x⟫_ℂ = _
  rw [hf, hg]

private theorem re_inner_toLp (f g : Wave) :
    (⟪f.toLp 2, g.toLp 2⟫_ℂ).re = ∫ x, ⟪f x, g x⟫_ℝ := by
  have hIntegrable : Integrable (fun x => ⟪f x, g x⟫_ℂ) volume := by
    apply (L2.integrable_inner (𝕜 := ℂ) (f.toLp 2 volume) (g.toLp 2 volume)).congr
    filter_upwards [f.coeFn_toLp 2 volume, g.coeFn_toLp 2 volume] with x hf hg
    change ⟪f.toLp 2 volume x, g.toLp 2 volume x⟫_ℂ = _
    rw [hf, hg]
  rw [inner_toLp, ← RCLike.re_eq_complex_re, ← integral_re hIntegrable]
  simp only [real_inner_eq_re_inner (𝕜 := ℂ)]

private theorem axisPower_inner (i : Axis) (j k : ℕ) (f g : Wave) :
    (⟪(axisPower i j f).toLp 2, (axisPower i k g).toLp 2⟫_ℂ).re =
      (-1 : ℝ) ^ j * (⟪f.toLp 2, (axisPower i (j + k) g).toLp 2⟫_ℂ).re := by
  induction j generalizing k with
  | zero => simp [axisPower]
  | succ j ih =>
    let L : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
      (ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap
    have hL (x y : ℂ) : L x y = ⟪x, y⟫_ℂ := by
      simp [L, RCLike.inner_apply, mul_comm]
    have hComplex : ⟪(axisPower i j f).toLp 2, (axisPower i (k + 1) g).toLp 2⟫_ℂ =
        -⟪(axisPower i (j + 1) f).toLp 2, (axisPower i k g).toLp 2⟫_ℂ := by
      rw [inner_toLp, inner_toLp]
      simpa only [axisPower, hL] using
        (SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left
          (μ := (volume : Measure Space3)) (axisPower i j f) (axisPower i k g) L (axis i))
    have hb := congrArg Complex.re hComplex
    rw [Complex.neg_re] at hb
    have hc := congrArg Neg.neg hb
    rw [neg_neg] at hc
    rw [← hc, ih, pow_succ, show j + 1 + k = j + (k + 1) by omega]
    ring

set_option maxHeartbeats 800000 in
/-- One dyadic step of derivative interpolation, by integration by parts
and the (L^2) inner-product estimate on the Cartesian leg. -/
theorem axisPower_norm_sq_le (i : Axis) (j : ℕ) (f : Wave) :
    ‖(axisPower i j f).toLp 2‖ ^ 2 ≤ ‖f.toLp 2‖ * ‖(axisPower i (2 * j) f).toLp 2‖ := by
  let x : FourierLp := f.toLp 2
  let y : FourierLp := (axisPower i (2 * j) f).toLp 2
  let z : FourierLp := (axisPower i j f).toLp 2
  have h : (⟪z, z⟫_ℂ).re = (-1 : ℝ) ^ j * (⟪x, y⟫_ℂ).re := by
    simpa only [x, y, z, two_mul] using axisPower_inner i j j f f
  have hs : (⟪z, z⟫_ℂ).re = ‖z‖ ^ 2 := by
    simpa only [RCLike.re_eq_complex_re] using (inner_self_eq_norm_sq (𝕜 := ℂ) z)
  change ‖z‖ ^ 2 ≤ ‖x‖ * ‖y‖
  calc
    ‖z‖ ^ 2 ≤ |(-1 : ℝ) ^ j * (⟪x, y⟫_ℂ).re| := (hs.symm.trans h).le.trans (le_abs_self _)
    _ = |(⟪x, y⟫_ℂ).re| := by simp [abs_mul, abs_pow]
    _ ≤ ‖⟪x, y⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖x‖ * ‖y‖ := norm_inner_le_norm x y

/-- The norm along the one leg, retaining every spectator in the outer measure. -/
def derivativeNorm (u : X → Wave) (i : Axis) (j : ℕ) (s : X) : ℝ :=
  ‖(axisPower i j (u s)).toLp 2‖

private theorem integral_sq_eq {a : X → ℝ} (ha : MemLp a 2 m) :
    Integrable (fun s => a s ^ 2) m := by
  simpa only [Real.norm_eq_abs, sq_abs] using ha.integrable_norm_pow (p := 2) (by decide)

private theorem integral_mul_bound {a b : X → ℝ} (ha : MemLp a 2 m) (hb : MemLp b 2 m) :
    Integrable (fun s => a s * b s) m ∧
      (∫ s, a s * b s ∂m) ≤ lpNorm a 2 m * lpNorm b 2 m := by
  let u := ha.toLp a
  let v := hb.toLp b
  have h : (fun s => ⟪u s, v s⟫_ℝ) =ᵐ[m] fun s => a s * b s := by
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with s hs ht
    change u s = a s at hs
    change v s = b s at ht
    simp [hs, ht, RCLike.inner_apply, mul_comm]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) u v).congr h, ?_⟩
  rw [← integral_congr_ae h, ← L2.inner_def (𝕜 := ℝ) u v]
  change ⟪u, v⟫_ℝ ≤ (eLpNorm a 2 m).toReal * (eLpNorm b 2 m).toReal
  rw [← Lp.norm_toLp a ha, ← Lp.norm_toLp b hb]
  exact real_inner_le_norm u v

/-- The dyadic interpolation step on the entire spectator measure. -/
theorem derivativeNorm_joint_sq_le (u : X → Wave) (i : Axis) (j : ℕ)
    (hu : ∀ k, MemLp (derivativeNorm u i k) 2 m) :
    lpNorm (derivativeNorm u i j) 2 m ^ 2 ≤
      lpNorm (derivativeNorm u i 0) 2 m * lpNorm (derivativeNorm u i (2 * j)) 2 m := by
  obtain ⟨hi, h⟩ := integral_mul_bound (hu 0) (hu (2 * j))
  rw [← integral_sq_eq_lpNorm_sq (hu j)]
  exact (integral_mono_ae (integral_sq_eq (hu j)) hi
    (Eventually.of_forall fun s => axisPower_norm_sq_le i j (u s))).trans h

private theorem dyadic_power_bound (A : ℕ → ℝ) (hA : ∀ j, 0 ≤ A j)
    (hSq : ∀ j, A j ^ 2 ≤ A 0 * A (2 * j)) (r j : ℕ) :
    A j ^ (2 ^ r) ≤ A 0 ^ (2 ^ r - 1) * A (2 ^ r * j) := by
  induction r generalizing j with
  | zero => simp
  | succ r ih =>
    have hr : 0 < (2 : ℕ) ^ r := by positivity
    calc
      _ = (A j ^ 2) ^ (2 ^ r) := by rw [← pow_mul, pow_succ']
      _ ≤ (A 0 * A (2 * j)) ^ (2 ^ r) := pow_le_pow_left₀ (sq_nonneg _) (hSq j) _
      _ ≤ A 0 ^ (2 ^ r) * (A 0 ^ (2 ^ r - 1) * A (2 ^ r * (2 * j))) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (ih (2 * j)) (pow_nonneg (hA _) _)
      _ = _ := by
        rw [← mul_assoc, ← pow_add, pow_succ']
        rw [show 2 ^ r + (2 ^ r - 1) = 2 * 2 ^ r - 1 by omega]
        congr 2
        ring

theorem derivativeNorm_joint_dyadic (u : X → Wave) (i : Axis) (r j : ℕ)
    (hu : ∀ k, MemLp (derivativeNorm u i k) 2 m) :
    lpNorm (derivativeNorm u i j) 2 m ^ (2 ^ r) ≤
      lpNorm (derivativeNorm u i 0) 2 m ^ (2 ^ r - 1) *
        lpNorm (derivativeNorm u i (2 ^ r * j)) 2 m :=
  dyadic_power_bound (fun k => lpNorm (derivativeNorm u i k) 2 m)
    (fun _ => lpNorm_nonneg) (fun k => derivativeNorm_joint_sq_le u i k hu) r j

private def inverseDilation {R : ℝ} (hR : 0 < R) : Space3 ≃L[ℝ] Space3 :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 R⁻¹ (inv_ne_zero hR.ne'))

/-- The unitary change from one physical momentum to its comoving momentum,
holding every spectator fixed. -/
def comovingWave {R : ℝ} (hR : 0 < R) (u : Wave) : Wave :=
  (Real.sqrt (R ^ 3))⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (inverseDilation hR) u

theorem comovingWave_apply {R : ℝ} (hR : 0 < R) (u : Wave) (k : Space3) :
    comovingWave hR u k = (Real.sqrt (R ^ 3))⁻¹ • u (R⁻¹ • k) := rfl

private theorem wave_norm_sq (u : Wave) :
    ‖u.toLp 2‖ ^ 2 = ∫ k, ‖u k‖ ^ 2 := by
  have hs : (⟪u.toLp 2, u.toLp 2⟫_ℂ).re = ‖u.toLp 2‖ ^ 2 :=
    by simpa only [RCLike.re_eq_complex_re] using (inner_self_eq_norm_sq (𝕜 := ℂ) _)
  rw [← hs, re_inner_toLp]
  simp only [real_inner_self_eq_norm_sq]

theorem comovingWave_norm {R : ℝ} (hR : 0 < R) (u : Wave) :
    ‖(comovingWave hR u).toLp 2‖ = ‖u.toLp 2‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp_rw [wave_norm_sq, comovingWave_apply, norm_smul, Real.norm_of_nonneg
    (inv_nonneg.mpr (Real.sqrt_nonneg (R ^ 3))), mul_pow]
  rw [integral_const_mul]
  change (Real.sqrt (R ^ 3))⁻¹ ^ 2 * (∫ k, (fun p => ‖u p‖ ^ 2) (R⁻¹ • k)) = _
  rw [Measure.integral_comp_inv_smul volume (fun p => ‖u p‖ ^ 2) R]
  rw [finrank_euclideanSpace_fin, abs_of_pos (pow_pos hR _), smul_eq_mul,
    inv_pow, Real.sq_sqrt (by positivity), ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hR.ne'), one_mul]

private theorem comovingWave_lineDeriv {R : ℝ} (hR : 0 < R) (i : Axis) (u : Wave) :
    ∂_{axis i} (comovingWave hR u) = R⁻¹ • comovingWave hR (∂_{axis i} u) := by
  unfold comovingWave
  rw [lineDerivOp_smul, SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv]
  change (Real.sqrt (R ^ 3))⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (inverseDilation hR)
      (∂_{R⁻¹ • axis i} u) = _
  rw [lineDerivOp_left_smul, ContinuousLinearMap.map_smul_of_tower, smul_comm]

theorem axisPower_comovingWave {R : ℝ} (hR : 0 < R) (i : Axis) (j : ℕ) (u : Wave) :
    axisPower i j (comovingWave hR u) = (R⁻¹) ^ j • comovingWave hR (axisPower i j u) := by
  induction j with
  | zero => simp [axisPower]
  | succ j ih =>
    rw [axisPower, ih, lineDerivOp_smul, comovingWave_lineDeriv, axisPower, pow_succ, smul_smul]

theorem axisPower_comovingWave_norm {R : ℝ} (hR : 0 < R) (i : Axis) (j : ℕ) (u : Wave) :
    ‖(axisPower i j (comovingWave hR u)).toLp 2‖ = (R⁻¹) ^ j * ‖(axisPower i j u).toLp 2‖ := by
  rw [axisPower_comovingWave]
  change ‖SchwartzMap.toLpCLM ℝ ℂ 2 volume ((R⁻¹) ^ j • comovingWave hR (axisPower i j u))‖ = _
  rw [map_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hR.le) _)]
  rw [SchwartzMap.toLpCLM_apply, comovingWave_norm]

theorem comovingWave_laplacian_norm_le {R : ℝ} (hR : 0 < R) (u : Wave) :
    ‖(Δ (comovingWave hR u)).toLp 2‖ ≤ (R⁻¹) ^ 2 * ∑ i : Axis, ‖(axisPower i 2 u).toLp 2‖ := by
  rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun Axis ℝ)]
  have hAxis (i : Axis) : (EuclideanSpace.basisFun Axis ℝ) i = axis i := by
    rw [EuclideanSpace.basisFun_apply]
    rfl
  simp only [hAxis]
  change ‖SchwartzMap.toLpCLM ℝ ℂ 2 volume (∑ i : Axis, axisPower i 2 (comovingWave hR u))‖ ≤ _
  rw [map_sum, Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    le_of_eq (axisPower_comovingWave_norm hR i 2 u))

section Decay

variable {I : Type} {l : Filter I} {R : I → ℝ}

/-- The full L² norm of the order-`j` derivative after the unitary dilation. -/
def scaledDerivativeNorm (R : ℝ) (u : X → Wave) (i : Axis) (j : ℕ) : ℝ :=
  (R⁻¹) ^ j * lpNorm (derivativeNorm u i j) 2 m

private theorem scaledDerivative_power_le {R : ℝ} (hR : 0 < R) (C B K : ℝ)
    (hB : 0 ≤ B) (u : X → Wave) (i : Axis) (r j : ℕ)
    (hu : ∀ n, MemLp (derivativeNorm u i n) 2 m)
    (hBase : lpNorm (derivativeNorm u i 0) 2 m ≤ B)
    (hHigh : lpNorm (derivativeNorm u i (2 ^ r * j)) 2 m ≤ K * R ^ ((2 ^ r * j : ℕ) / 2 + C : ℝ)) :
    scaledDerivativeNorm (m := m) R u i j ^ (2 ^ r) ≤
      (B ^ (2 ^ r - 1) * K) * R ^ (C - (2 ^ r * j : ℕ) / 2 : ℝ) := by
  let N : ℕ := 2 ^ r * j
  have hs : ((R⁻¹) ^ j) ^ (2 ^ r) = R ^ (-(N : ℝ)) := by
    rw [← pow_mul, Real.rpow_neg hR.le, Real.rpow_natCast, inv_pow]
    congr 2
    exact Nat.mul_comm _ _
  unfold scaledDerivativeNorm
  rw [mul_pow, hs]
  calc
    _ ≤ R ^ (-(N : ℝ)) * (lpNorm (derivativeNorm u i 0) 2 m ^ (2 ^ r - 1) *
        lpNorm (derivativeNorm u i N) 2 m) :=
      mul_le_mul_of_nonneg_left (derivativeNorm_joint_dyadic u i r j hu) (Real.rpow_nonneg hR.le _)
    _ ≤ R ^ (-(N : ℝ)) * (B ^ (2 ^ r - 1) * (K * R ^ ((N : ℝ) / 2 + C))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_left₀ lpNorm_nonneg hBase _) hHigh lpNorm_nonneg
          (pow_nonneg hB _)) (Real.rpow_nonneg hR.le _)
    _ = _ := by
      change _ = (B ^ (2 ^ r - 1) * K) * R ^ (C - (N : ℝ) / 2)
      calc
        _ = (B ^ (2 ^ r - 1) * K) * (R ^ (-(N : ℝ)) * R ^ ((N : ℝ) / 2 + C)) := by ring
        _ = _ := by rw [← Real.rpow_add hR]; congr 2; ring

/-- An order `N = 2^r j` estimate of size `R^(N/2+C)` yields a strictly
vanishing order-`j` comoving norm whenever `N/2 > C`. -/
theorem scaledDerivative_tendsto_of_high_order (hR : ∀ t, 0 < R t)
    (hRt : Tendsto R l atTop) (C : ℝ) (u : I → X → Wave) (i : Axis) (r j : ℕ)
    (hOrder : C < ((2 ^ r * j : ℕ) : ℝ) / 2)
    (hu : ∀ t n, MemLp (derivativeNorm (u t) i n) 2 m)
    (hBase : ∃ B > 0, ∀ᶠ t in l, lpNorm (derivativeNorm (u t) i 0) 2 m ≤ B)
    (hHigh : ∃ K > 0, ∀ᶠ t in l, lpNorm (derivativeNorm (u t) i (2 ^ r * j)) 2 m ≤
      K * (R t) ^ (((2 ^ r * j : ℕ) : ℝ) / 2 + C)) :
    Tendsto (fun t => scaledDerivativeNorm (m := m) (R t) (u t) i j) l (𝓝 0) := by
  obtain ⟨B, hB, hBase⟩ := hBase
  obtain ⟨K, _, hHigh⟩ := hHigh
  let M : ℕ := 2 ^ r
  let N : ℕ := M * j
  have hPow : 0 < M := by dsimp [M]; positivity
  have hNN (t : I) : 0 ≤ scaledDerivativeNorm (m := m) (R t) (u t) i j :=
    mul_nonneg (pow_nonneg (inv_nonneg.mpr (hR t).le) _) lpNorm_nonneg
  have hRate : Tendsto (fun t => (B ^ (M - 1) * K) * (R t) ^ (C - (N : ℝ) / 2)) l (𝓝 0) := by
    simpa only [Function.comp_apply, N, M, neg_sub, mul_zero] using
      (tendsto_const_nhds (x := B ^ (M - 1) * K)).mul
        ((tendsto_rpow_neg_atTop (sub_pos.mpr hOrder)).comp hRt)
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun t => ha.trans_le (hNN t), ?_⟩
  intro a ha
  have hSmall := (tendsto_order.1 hRate).2 (a ^ M) (pow_pos ha _)
  filter_upwards [hSmall, hBase, hHigh] with t ht hb hh
  apply (pow_lt_pow_iff_left₀ (hNN t) ha.le hPow.ne').mp
  exact (scaledDerivative_power_le (hR t) C B K hB.le _ i r j (hu t) hb hh).trans_lt ht

/-- The same dyadic order is used for each axis and for both the first and
second derivatives. The choice depends only on the fixed excess power `C`. -/
theorem first_second_scaledDerivative_tendsto (hR : ∀ t, 0 < R t)
    (hRt : Tendsto R l atTop) (C : ℝ) (u : I → X → Wave)
    (hu : ∀ t i n, MemLp (derivativeNorm (u t) i n) 2 m)
    (hBase : ∃ B > 0, ∀ᶠ t in l, ∀ i, lpNorm (derivativeNorm (u t) i 0) 2 m ≤ B)
    (hHigh : ∀ N : ℕ, ∃ K > 0, ∀ᶠ t in l, ∀ i, lpNorm (derivativeNorm (u t) i N) 2 m ≤
      K * (R t) ^ ((N : ℝ) / 2 + C)) :
    ∀ i,
      Tendsto (fun t => scaledDerivativeNorm (m := m) (R t) (u t) i 1) l (𝓝 0) ∧
      Tendsto (fun t => scaledDerivativeNorm (m := m) (R t) (u t) i 2) l (𝓝 0) := by
  obtain ⟨r, hr⟩ := exists_nat_gt C
  let N : ℕ := 2 ^ (r + 1)
  have hOrder : C < (N : ℝ) / 2 := by
    have hTwo : (r : ℝ) < ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast r.lt_two_pow_self
    rw [show (N : ℝ) / 2 = ((2 ^ r : ℕ) : ℝ) by
      simp only [N, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
      ring]
    exact hr.trans hTwo
  obtain ⟨B, hB, hBase⟩ := hBase
  obtain ⟨K, hK, hHigh⟩ := hHigh N
  intro i
  have hBase' : ∃ B > 0, ∀ᶠ t in l, lpNorm (derivativeNorm (u t) i 0) 2 m ≤ B :=
    ⟨B, hB, hBase.mono fun _ h => h i⟩
  have hN : N = 2 ^ r * 2 := pow_succ _ _
  refine ⟨scaledDerivative_tendsto_of_high_order hR hRt C u i (r + 1) 1 ?_
    (fun t n => hu t i n) hBase' ?_,
    scaledDerivative_tendsto_of_high_order hR hRt C u i r 2 ?_
      (fun t n => hu t i n) hBase' ?_⟩
  · simpa only [mul_one] using hOrder
  · exact ⟨K, hK, hHigh.mono fun _ h => by simpa only [mul_one] using h i⟩
  · rwa [← hN]
  · exact ⟨K, hK, hHigh.mono fun _ h => by simpa only [hN] using h i⟩

end Decay

/-- The full product derivative coefficient gives exactly the spectator norm
used by interpolation. The law is stated for the physical selected leg and
with the supplied spectator measure unchanged. -/
theorem derivativeNorm_of_product (u : X → Wave) (i : Axis) (j : ℕ)
    (F : Lp ℂ 2 (m.prod (volume : Measure Space3)))
    (hF : ∀ᵐ z ∂m.prod (volume : Measure Space3), F z = axisPower i j (u z.1) z.2) :
    MemLp (derivativeNorm u i j) 2 m ∧ lpNorm (derivativeNorm u i j) 2 m = ‖F‖ := by
  let V := QG.Scalar.Binding.BindingSourceFubini.productFubini m (volume : Measure Space3) F
  have hV : (fun s => ‖V s‖) =ᵐ[m] derivativeNorm u i j := by
    filter_upwards [QG.Scalar.Binding.BindingSourceFubini.ae_productFubini_coe F,
      Measure.ae_ae_of_ae_prod hF] with s hSlice hDeriv
    unfold derivativeNorm
    congr 1
    exact Lp.ext (hSlice.trans (EventuallyEq.trans hDeriv ((axisPower i j (u s)).coeFn_toLp 2 volume).symm))
  have hVnorm : MemLp (fun s => ‖V s‖) 2 m := MemLp.norm (Lp.memLp V)
  refine ⟨(memLp_congr_ae hV).mp hVnorm, ?_⟩
  calc
    lpNorm (derivativeNorm u i j) 2 m = lpNorm (fun s => ‖V s‖) 2 m := by
      simp only [← toReal_eLpNorm, eLpNorm_congr_ae hV]
    _ = ‖V‖ := by rw [← toReal_eLpNorm, eLpNorm_norm _ (Lp.aestronglyMeasurable V), Lp.norm_def]
    _ = ‖F‖ := LinearIsometryEquiv.norm_map _ _

/-- Data for one selected leg in physical momentum. The support and coefficient
laws are given in the comoving coordinate of the actual comparison vector. -/
structure PhysicalPhaseSections (v : Lp FourierLp 2 m) (b R μ ε D : ℝ) (hR : 0 < R) where
  wave : X → Wave
  energy : X → ℝ
  derivative_mem : ∀ i j, MemLp (derivativeNorm wave i j) 2 m
  coefficient : ∀ᵐ s ∂m,
    let u := comovingWave hR (wave s)
    (⇑(v s) =ᵐ[volume] fun k => hardPhase b (energy s) R k * u k) ∧
    tsupport (⇑u) ⊆ hardBand R ∧
    (∀ k ∈ tsupport (⇑u), |(energy s + ‖k‖ / R) / R - μ| ≤ ε) ∧
    (∀ k ∈ tsupport (⇑u), |(energy s + ‖k‖ / R) / R| ≤ D)

private def derivativeMajorant (R : ℝ) (u : X → Wave) (j : ℕ) (s : X) : ℝ :=
  (R⁻¹) ^ j * ∑ i : Axis, derivativeNorm u i j s

private theorem derivativeMajorant_mem (R : ℝ) (u : X → Wave) (j : ℕ)
    (hu : ∀ i, MemLp (derivativeNorm u i j) 2 m) :
    MemLp (derivativeMajorant R u j) 2 m := by
  change MemLp ((R⁻¹) ^ j • (fun s => ∑ i : Axis, derivativeNorm u i j s)) 2 m
  exact (memLp_finsetSum (f := fun i => derivativeNorm u i j) Finset.univ
    (fun i _ => hu i)).const_smul ((R⁻¹) ^ j)

private theorem lpNorm_derivativeMajorant_le {R : ℝ} (hR : 0 < R) (u : X → Wave) (j : ℕ)
    (hu : ∀ i, MemLp (derivativeNorm u i j) 2 m) :
    lpNorm (derivativeMajorant R u j) 2 m ≤ ∑ i : Axis, scaledDerivativeNorm (m := m) R u i j := by
  let a := (R⁻¹) ^ j
  have ha : 0 ≤ a := pow_nonneg (inv_nonneg.mpr hR.le) _
  have hMajorant : derivativeMajorant R u j = a • (∑ i : Axis, derivativeNorm u i j) := by
    ext s
    simp [derivativeMajorant, a, Finset.sum_apply]
  rw [hMajorant, lpNorm_nonneg_smul _ ha]
  change a * _ ≤ ∑ i : Axis, a * lpNorm (derivativeNorm u i j) 2 m
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (lpNorm_sum_le (fun i _ => hu i) one_le_two) ha

/-- The phase estimate uses the unitary zeroth norm, the pointwise sum of
first-derivative norms and the corresponding majorant for the Laplacian. -/
def PhysicalPhaseSections.toPhaseSections {v : Lp FourierLp 2 m} {b R μ ε D : ℝ}
    {hR : 0 < R} (P : PhysicalPhaseSections v b R μ ε D hR) : PhaseSections v b R μ ε D :=
  PhaseSections.of_unphased hR P.energy (derivativeNorm P.wave 0 0)
    (derivativeMajorant R P.wave 1) (derivativeMajorant R P.wave 2)
    (P.derivative_mem 0 0) (derivativeMajorant_mem R P.wave 1 (fun i => P.derivative_mem i 1))
    (derivativeMajorant_mem R P.wave 2 (fun i => P.derivative_mem i 2)) (by
      filter_upwards [P.coefficient] with s hs
      refine ⟨comovingWave hR (P.wave s), hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, ?_, ?_, ?_⟩
      · exact (comovingWave_norm hR (P.wave s)).le
      · unfold derivativeMajorant
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => (axisPower_comovingWave_norm hR i 1 (P.wave s)).le
      · exact comovingWave_laplacian_norm_le hR (P.wave s))

section PhaseDecay

variable {I : Type} {L : Filter I} {R b μ ε D : I → ℝ}

set_option maxHeartbeats 1000000 in
/-- The physical-order bounds make the integrated phase estimate vanish at any uniform
strict exterior collar. The bounds on phase and energy are uniform, and the relative shell
tolerance tends to zero. -/
theorem PhysicalPhaseSections.amplitudeBound_tendsto {v : I → Lp FourierLp 2 m}
    (hR : ∀ t, 0 < R t) (hRt : Tendsto R L atTop) (hεt : Tendsto ε L (𝓝 0))
    (P : ∀ t, PhysicalPhaseSections (v t) (b t) (R t) (μ t) (ε t) (D t) (hR t))
    {B M E gap : ℝ} (hgap : 0 < gap)
    (hParams : ∀ᶠ t in L, |b t| ≤ B ∧ |μ t| ≤ M ∧ 0 ≤ D t ∧ D t ≤ E ∧
      0 ≤ ε t ∧ gap ≤ 16 - (b t * μ t) ^ 2)
    (C : ℝ)
    (hBase : ∃ A > 0, ∀ᶠ t in L, ∀ i, lpNorm (derivativeNorm (P t).wave i 0) 2 m ≤ A)
    (hHigh : ∀ N : ℕ, ∃ K > 0, ∀ᶠ t in L, ∀ i,
      lpNorm (derivativeNorm (P t).wave i N) 2 m ≤ K * (R t) ^ ((N : ℝ) / 2 + C)) :
    Tendsto (fun t => (P t).toPhaseSections.amplitudeBound) L (𝓝 0) := by
  have hDecay := first_second_scaledDerivative_tendsto hR hRt C (fun t => (P t).wave)
    (fun t => (P t).derivative_mem) hBase hHigh
  obtain ⟨A, hA, hBase⟩ := hBase
  let S (j : ℕ) (t : I) := ∑ i : Axis, scaledDerivativeNorm (m := m) (R t) (P t).wave i j
  have hS1 : Tendsto (S 1) L (𝓝 0) := by
    simpa only [S, Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun i _ => (hDecay i).1)
  have hS2 : Tendsto (S 2) L (𝓝 0) := by
    simpa only [S, Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun i _ => (hDecay i).2)
  have hInv : Tendsto (fun t => ((R t) ^ 2)⁻¹) L (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp hRt
    convert h using 1
    funext t
    simp [Function.comp_apply]
  let error (t : I) := B ^ 2 * ε t * (E + M) + (B + 25 * B * E) * ((R t) ^ 2)⁻¹
  have hError : Tendsto error L (𝓝 0) := by
    simpa only [error, mul_zero, zero_mul, add_zero] using
      ((tendsto_const_nhds (x := B ^ 2)).mul hεt |>.mul
        (tendsto_const_nhds (x := E + M))).add
      ((tendsto_const_nhds (x := B + 25 * B * E)).mul hInv)
  have hUpper : Tendsto (fun t => (S 2 t + 2 * (B * E) * S 1 t + error t * A) / gap) L (𝓝 0) := by
    simpa only [mul_zero, zero_mul, add_zero, zero_div] using
      ((hS2.add ((tendsto_const_nhds (x := 2 * (B * E))).mul hS1)).add
        (hError.mul (tendsto_const_nhds (x := A)))).div_const gap
  refine squeeze_zero' ?_ ?_ hUpper
  · filter_upwards [hParams] with t ⟨_, _, hD, _, hε, hgap'⟩
    have hden := hgap.le.trans hgap'
    unfold PhaseSections.amplitudeBound
    apply div_nonneg _ hden
    exact add_nonneg (add_nonneg lpNorm_nonneg (mul_nonneg (by positivity) lpNorm_nonneg))
      (mul_nonneg (by unfold shellMomentError; positivity) lpNorm_nonneg)
  · filter_upwards [hParams, hBase] with t ⟨hb, hμ, hD, hE, hε, hgap'⟩ ht
    let Q := (P t).toPhaseSections
    have hB₀ := (abs_nonneg (b t)).trans hb
    have hE₀ := hD.trans hE
    have hL : 2 * (|b t| * D t) ≤ 2 * (B * E) := by
      gcongr
    have hErr : shellMomentError (b t) (R t) (μ t) (ε t) (D t) ≤ error t := by
      unfold shellMomentError error
      rw [div_eq_mul_inv]
      gcongr
    have hnnE : 0 ≤ shellMomentError (b t) (R t) (μ t) (ε t) (D t) := by
      unfold shellMomentError
      positivity
    have hnnL : 0 ≤ 2 * (|b t| * D t) := by positivity
    have h1 : lpNorm Q.first 2 m ≤ S 1 t :=
      lpNorm_derivativeMajorant_le (hR t) (P t).wave 1 (fun i => (P t).derivative_mem i 1)
    have h2 : lpNorm Q.second 2 m ≤ S 2 t :=
      lpNorm_derivativeMajorant_le (hR t) (P t).wave 2 (fun i => (P t).derivative_mem i 2)
    have h0 : lpNorm Q.zeroth 2 m ≤ A := ht 0
    change Q.amplitudeBound ≤ _
    unfold PhaseSections.amplitudeBound
    exact (div_le_div_of_nonneg_right
      (add_le_add (add_le_add h2 (mul_le_mul hL h1 lpNorm_nonneg (hnnL.trans hL)))
        (mul_le_mul hErr h0 lpNorm_nonneg (hnnE.trans hErr))) (hgap.le.trans hgap')).trans
      (div_le_div_of_nonneg_left
        (add_nonneg (add_nonneg (lpNorm_nonneg.trans h2)
          (mul_nonneg (hnnL.trans hL) (lpNorm_nonneg.trans h1)))
          (mul_nonneg (hnnE.trans hErr) hA.le)) hgap hgap')

end PhaseDecay

section TwoCountDecay

open QG.Scalar.Binding.PressureFockCounts (twoCountGenerator)
open private tensorGenerator_nonneg tensorGenerator_le_count from QG.Scalar.BlackHoles.Binding.Pressure.PressureExteriorReference

variable {G H K : Hilbert}

private theorem norm_sandwich_le (V : H.E →L[ℂ] K.E) (hV : ‖V‖ ≤ 1) (A : Op K) :
    ‖sandwich V A‖ ≤ ‖A‖ := by
  have hInner : ‖A.comp V‖ ≤ ‖A‖ := (A.opNorm_comp_le V).trans
    (mul_le_of_le_one_right (norm_nonneg _) hV)
  change ‖V.adjoint.comp (A.comp V)‖ ≤ ‖A‖
  refine (V.adjoint.opNorm_comp_le _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) hV).trans hInner

/-- The exterior generator has a uniform bound on the two embedded counts. -/
theorem twoCountGenerator_norm_le (T : TensorModel ambientSpace) (F : CountEmbeddings T G) (R : ℝ) :
    ‖twoCountGenerator T F (oneBodyExterior R)‖ ≤ 17 := by
  have hCount (n : ℕ) : ‖tensorGenerator T (oneBodyExterior R) n‖ ≤ (n : ℝ) := by
    apply (CStarAlgebra.norm_le_iff_le_algebraMap _ (Nat.cast_nonneg _)
      (tensorGenerator_nonneg T (oneBodyExterior_contraction R).1 n)).2
    rw [Algebra.algebraMap_eq_smul_one]
    exact tensorGenerator_le_count T (oneBodyExterior_contraction R).2 n
  have hEmbed (n : ℕ) (J : Iso (symmetricHilbert T n) G) :
      ‖includeOp J (onSymmetric T n (tensorGenerator T (oneBodyExterior R) n))‖ ≤ (n : ℝ) := by
    let V := J.toContinuousLinearMap
    have hV : ‖V.adjoint‖ ≤ 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact J.norm_toContinuousLinearMap_le
    let B := tensorGenerator T (oneBodyExterior R) n
    let A := onSymmetric T n B
    have hA : ‖A‖ ≤ ‖B‖ := norm_sandwich_le _ (symmetricInclusion T n).norm_toContinuousLinearMap_le _
    have hInclude : includeOp J A = sandwich V.adjoint A := by
      ext x
      change V (A (V.adjoint x)) = V.adjoint.adjoint (A (V.adjoint x))
      rw [ContinuousLinearMap.adjoint_adjoint]
    rw [show includeOp J (onSymmetric T n (tensorGenerator T (oneBodyExterior R) n)) = _ from hInclude]
    exact (norm_sandwich_le _ hV A).trans (hA.trans (hCount n))
  unfold twoCountGenerator
  refine (norm_add_le _ _).trans ?_
  simpa only [Nat.cast_ofNat, show (8 : ℝ) + 9 = 17 by norm_num] using
    (add_le_add (hEmbed 8 F.eight) (hEmbed 9 F.nine))

set_option maxHeartbeats 1200000 in
/-- A vanishing smooth phase bound and norm comparison transfer the exterior
loss to the actual reference vector at fixed nonnegative pressure parameter. -/
theorem twoCount_loss_tendsto_of_approx {I : Type} {L : Filter I} {R b μ ε D : I → ℝ}
    (T : TensorModel ambientSpace) (F : CountEmbeddings T G) {l : ℝ} (hl : 0 ≤ l)
    (v : I → G.E) (u₈ : I → (symmetricHilbert T 8).E) (u₉ : I → (symmetricHilbert T 9).E)
    (P₈ : ∀ t (i : Fin 8), PhaseSections
      (cartesianChart T (n := 7) i (symmetricInclusion T 8 (u₈ t))) (b t) (R t) (μ t) (ε t) (D t))
    (P₉ : ∀ t (i : Fin 9), PhaseSections
      (cartesianChart T (n := 8) i (symmetricInclusion T 9 (u₉ t))) (b t) (R t) (μ t) (ε t) (D t))
    (hParams : ∀ᶠ t in L, 0 < R t ∧ 0 ≤ ε t ∧ 0 ≤ D t ∧ (b t * μ t) ^ 2 < 16)
    (h₈ : ∀ i, Tendsto (fun t => (P₈ t i).amplitudeBound) L (𝓝 0))
    (h₉ : ∀ i, Tendsto (fun t => (P₉ t i).amplitudeBound) L (𝓝 0))
    (hApprox : Tendsto (fun t => ‖v t - (F.eight (u₈ t) + F.nine (u₉ t))‖) L (𝓝 0))
    (hNorm : ∃ B > 0, ∀ᶠ t in L, ‖v t‖ + ‖F.eight (u₈ t) + F.nine (u₉ t)‖ ≤ B) :
    Tendsto (fun t =>
      (⟪v t, (1 - exp ((-l) • twoCountGenerator T F (oneBodyExterior (R t)))) (v t)⟫_ℂ).re)
      L (𝓝 0) := by
  obtain ⟨B, hB, hNorm⟩ := hNorm
  let w (t : I) := F.eight (u₈ t) + F.nine (u₉ t)
  let c (t : I) := (∑ i, (P₈ t i).amplitudeBound ^ 2) + (∑ i, (P₉ t i).amplitudeBound ^ 2)
  let A (t : I) := twoCountGenerator T F (oneBodyExterior (R t))
  have h₈' : Tendsto (fun t => ∑ i, (P₈ t i).amplitudeBound ^ 2) L (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun i _ => (h₈ i).pow 2)
  have h₉' : Tendsto (fun t => ∑ i, (P₉ t i).amplitudeBound ^ 2) L (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun i _ => (h₉ i).pow 2)
  have hc : Tendsto c L (𝓝 0) := by simpa only [c, add_zero] using h₈'.add h₉'
  have hUpper : Tendsto (fun t => l * (c t + 17 * ‖v t - w t‖ * B)) L (𝓝 0) := by
    simpa only [mul_zero, zero_mul, add_zero] using
      (tendsto_const_nhds (x := l)).mul (hc.add
        (((tendsto_const_nhds (x := (17 : ℝ))).mul hApprox).mul (tendsto_const_nhds (x := B))))
  refine squeeze_zero' (.of_forall fun t =>
    (exponential_loss_le (A t) (twoCountGenerator_nonneg T F (R t)) hl (v t)).1) ?_ hUpper
  filter_upwards [hParams, hNorm] with t ⟨hR, hε, hD, hStrict⟩ hNorm'
  have hMoment : (⟪w t, A t (w t)⟫_ℂ).re ≤ c t := by
    rw [show ⟪w t, A t (w t)⟫_ℂ = _ from twoCount_moment T F (oneBodyExterior (R t)) (u₈ t) (u₉ t),
      Complex.add_re]
    exact add_le_add (cartesian_count_moment_le T hR hε hD hStrict _ (P₈ t))
      (cartesian_count_moment_le T hR hε hD hStrict _ (P₉ t))
  have hErr : ‖A t‖ * ‖v t - w t‖ * (‖v t‖ + ‖w t‖) ≤ 17 * ‖v t - w t‖ * B :=
    mul_le_mul (mul_le_mul_of_nonneg_right (twoCountGenerator_norm_le T F (R t)) (norm_nonneg _))
      hNorm' (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
  exact (loss_of_approx_moment (A t) (twoCountGenerator_nonneg T F (R t)) hl _ _ hMoment).2.trans
    (mul_le_mul_of_nonneg_left (add_le_add_right hErr _) hl)

end TwoCountDecay

end QG.Scalar.Binding.PressureHardInterpolation
