import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularCoefficients
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularLiteral

/-! Finite angular coefficient tails of a signed scalar bump on the exact
solid-angle measure, uniformly in the radius of the evaluation sphere. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace SchwartzMap

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel ScalarModel.Null
open private carrierPhase_smooth chart_partial from QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensor

set_option autoImplicit false
set_option maxHeartbeats 2000000

local instance : IsFiniteMeasure solid := by unfold solid; infer_instance
local instance : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

private theorem angular_dilate {f : Space3 → ℂ} (hf : ContDiff ℝ ∞ f)
    (r : ℝ) (i : Axis) :
    grazingAngular i (fun x => f (r • x)) = fun x => grazingAngular i f (r • x) := by
  have hD (x : Space3) (j : Axis) :
      grazingD j (fun x => f (r • x)) x = (r : ℂ) * grazingD j f (r • x) := by
    simpa only [zero_add, grazingD] using chart_partial (hf.differentiable (by simp)) 0 x r j
  have hCross (x : Space3) (j : Axis) :
      crossMatrix (r • x) i j = r * crossMatrix x i j := by
    fin_cases i <;> fin_cases j <;> simp [crossMatrix, PiLp.smul_apply]
  funext x
  unfold grazingAngular
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hD, hCross, Complex.ofReal_mul]
  ring

private theorem centered_dilate {f : Space3 → ℂ} (hf : ContDiff ℝ ∞ f)
    (r center : ℝ) :
    grazingAngularCentered center (fun x => f (r • x)) =
      fun x => grazingAngularCentered center f (r • x) := by
  funext x
  unfold grazingAngularCentered
  have h (i : Axis) :
      grazingAngular i (grazingAngular i (fun x => f (r • x))) x =
        grazingAngular i (grazingAngular i f) (r • x) := by
    rw [angular_dilate hf r i, angular_dilate (grazingAngular_smooth hf i) r i]
  simp only [h]

private theorem centered_iterate_smooth {f : Space3 → ℂ} (hf : ContDiff ℝ ∞ f)
    (center : ℝ) (m : ℕ) : ContDiff ℝ ∞ ((grazingAngularCentered center)^[m] f) := by
  induction m with
  | zero => exact hf
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact grazingAngularCentered_smooth ih center

private theorem centered_iterate_dilate {f : Space3 → ℂ} (hf : ContDiff ℝ ∞ f)
    (r center : ℝ) (m : ℕ) :
    (grazingAngularCentered center)^[m] (fun x => f (r • x)) =
      fun x => (grazingAngularCentered center)^[m] f (r • x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply', ih]
    exact centered_dilate (centered_iterate_smooth hf center m) r center

local notation "HarmonicIndex" => (Σ l : ℕ, Fin (2*l+1))

private theorem solid_memLp {f : Angle → ℂ} (hf : Continuous f) : MemLp f 2 solid :=
  hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem solid_norm_sq_integral {f : Angle → ℂ} (hf : MemLp f 2 solid) :
    ‖hf.toLp f‖ ^ 2 = ∫ n, ‖f n‖ ^ 2 ∂solid := by
  have h : ⟪hf.toLp f, hf.toLp f⟫_ℂ = ∫ n, ((‖f n‖ ^ 2 : ℝ) : ℂ) ∂solid := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with n hn
    rw [hn, inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
  rw [integral_complex_ofReal, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] at h
  exact Complex.ofReal_injective h

private theorem angular_coefficient_bessel (H : Harmonics) (s : Finset HarmonicIndex)
    {f : Space3 → ℂ} (hf : Continuous f) :
    (∑ j ∈ s, ‖grazingScalarAngularCoefficient H j.1 j.2 f‖ ^ 2) ≤
      ∫ n : Angle, ‖f n.val‖ ^ 2 ∂solid := by
  let Y (j : HarmonicIndex) (n : Angle) := (H.Y j.1 j.2 n.val : ℂ)
  have hY (j : HarmonicIndex) : MemLp (Y j) 2 solid :=
    solid_memLp (Complex.continuous_ofReal.comp ((H.smooth j.1 j.2 0).continuous.comp
      continuous_subtype_val))
  let v (j : HarmonicIndex) := (hY j).toLp (Y j)
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [L2.inner_def]
    calc
      _ = ∫ n : Angle, ((H.Y i.1 i.2 n.val * H.Y j.1 j.2 n.val : ℝ) : ℂ) ∂solid := by
        apply integral_congr_ae
        filter_upwards [(hY i).coeFn_toLp, (hY j).coeFn_toLp] with n hi hj
        rw [show v i n = Y i n from hi, show v j n = Y j n from hj]
        simp [Y, RCLike.inner_apply, Complex.ofReal_mul, mul_comm]
      _ = _ := by
        rw [integral_complex_ofReal, H.orthogonal]
        cases i with
        | mk li ji =>
          cases j with
          | mk lj jj =>
            by_cases hl : li = lj
            · subst lj
              by_cases h : ji = jj <;> simp [Fin.val_inj, h]
            · simp [hl]
  let g := fun n : Angle => f n.val
  have hg : MemLp g 2 solid := solid_memLp (hf.comp continuous_subtype_val)
  have h (j : HarmonicIndex) :
      ⟪v j, hg.toLp g⟫_ℂ = grazingScalarAngularCoefficient H j.1 j.2 f := by
    rw [L2.inner_def, grazingScalarAngularCoefficient]
    apply integral_congr_ae
    filter_upwards [(hY j).coeFn_toLp, hg.coeFn_toLp] with n hj hn
    rw [show v j n = Y j n from hj, hn]
    simp [Y, g, RCLike.inner_apply, mul_comm]
  simpa only [h, solid_norm_sq_integral hg] using hv.sum_inner_products_le (s := s) (hg.toLp g)

/-- Bessel bounds the sum of the squared original scalar coefficients on any
finite set separated from the centered angular eigenvalue by the stated gap. -/
theorem grazingScalarAngularTail_of_gap (H : Harmonics) (s : Finset HarmonicIndex)
    {f : Space3 → ℂ} (hf : ContDiff ℝ ∞ f) (r center : ℝ)
    {gap : ℝ} (hgap : 0 < gap) (m : ℕ)
    (hs : ∀ j ∈ s, gap ≤ |(j.1 : ℝ) * (j.1 + 1) - center|) :
    gap ^ (2*m) * (∑ j ∈ s,
      ‖grazingScalarAngularCoefficient H j.1 j.2 (fun x => f (r • x))‖ ^ 2) ≤
      ∫ n : Angle, ‖(grazingAngularCentered center)^[m] f (r • n.val)‖ ^ 2 ∂solid := by
  have hf' : ContDiff ℝ ∞ (fun x => f (r • x)) :=
    hf.comp (show ContDiff ℝ ∞ (fun x : Space3 => r • x) from by fun_prop)
  have hB := angular_coefficient_bessel H s
    (centered_iterate_smooth hf' center m).continuous
  calc
    _ ≤ ∑ j ∈ s, ‖grazingScalarAngularCoefficient H j.1 j.2
        ((grazingAngularCentered center)^[m] (fun x => f (r • x)))‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [grazingScalarAngularCoefficient_centered_iterate H j.1 j.2 center m hf',
        norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow, ← pow_mul]
      rw [mul_comm m 2]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hgap.le (hs j hj) _) (sq_nonneg _)
    _ ≤ _ := by
      simpa only [centered_iterate_dilate hf r center m] using hB

/-- At the physical scales, any finite group of scalar harmonics separated
by at least a fixed multiple of K² ε⁴ leaks at order ε^(2m) in norm.
The constant is uniform in the radius and in the retained indices. -/
theorem grazingLiteralModulatedBump_angularTail
    (Harm : Harmonics) (b : Test) {H : Set Space3} (hH : IsCompact H)
    (hb : ∀ y ∉ H, b y = 0) {A : Set GrazingAngularParameters}
    (hA : IsCompact A) {η : ℝ} (hη : 0 < η) (m : ℕ) :
    ∃ D ≥ 0, ∀ (z v q : Space3) {δ ε κ : ℝ},
      0 < δ → 0 < ε → 0 < κ →
      (z, v, q, δ, ε, (κ * δ)⁻¹) ∈ A →
      (∀ i, grazingCross z q i = ε^2 * v i) →
      let d := δ * ε^4
      let K := κ * (ε^9)⁻¹
      let center := (K * ε^2)^2 * ‖v‖^2
      let wave := fun x => grazingCarrierPhase (K • q) x * (b (d⁻¹ • (x - z)) : ℂ)
      ∀ (r : ℝ) (s : Finset HarmonicIndex),
        (∀ j ∈ s, η * (K * ε^2)^2 ≤ |(j.1 : ℝ) * (j.1 + 1) - center|) →
        ∑ j ∈ s, ‖grazingScalarAngularCoefficient Harm j.1 j.2 (fun x => wave (r • x))‖ ^ 2
          ≤ D * (ε^2 / η)^(2*m) := by
  obtain ⟨S, hS, hEnvelopes⟩ :=
    grazingLiteralModulatedBump_angularEnvelopes b hH hb hA m
  refine ⟨solid.real univ * S (0, 0)^2, by positivity, ?_⟩
  intro z v q δ ε κ hδ hε hκ hParams hCross d K center wave r s hs
  obtain ⟨e, he, heval⟩ := hEnvelopes z v q hδ hε hκ hParams hCross
  have hd : 0 < d := by dsimp only [d]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  have hphase : ContDiff ℝ ∞ (grazingCarrierPhase (K • q)) := by
    simpa only [zero_add, one_smul] using carrierPhase_smooth 0 (K • q) 1
  have hchart : ContDiff ℝ ∞ (fun x : Space3 => d⁻¹ • (x - z)) := by fun_prop
  have hwave : ContDiff ℝ ∞ wave :=
    hphase.mul ((Complex.ofRealCLM.contDiff.comp (b.smooth ⊤)).comp hchart)
  let gap := η * (K * ε^2)^2
  have hgap : 0 < gap := by dsimp only [gap]; positivity
  have hslice := grazingScalarAngularTail_of_gap Harm s hwave r center hgap m hs
  have hNorm (x : Space3) :
      ‖(grazingAngularCentered center)^[m] wave x‖ ≤ (K^2 * ε^6)^m * S (0, 0) := by
    have hx : z + d • (d⁻¹ • (x - z)) = x := by
      rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul, add_comm, sub_add_cancel]
    have h := heval (d⁻¹ • (x - z))
    change (grazingAngularCentered center)^[m] wave (z + d • (d⁻¹ • (x - z))) =
      grazingCarrierPhase (K • q) (z + d • (d⁻¹ • (x - z))) *
        ((K^2 * ε^6 : ℝ) : ℂ)^m * e (d⁻¹ • (x - z)) at h
    rw [hx] at h
    rw [h, norm_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), grazingCarrierPhase,
      Complex.norm_exp_I_mul_ofReal, one_mul]
    exact mul_le_mul_of_nonneg_left
      ((SchwartzMap.norm_le_seminorm ℝ e _).trans (he (0, 0))) (by positivity)
  have hi :
      (∫ n : Angle, ‖(grazingAngularCentered center)^[m] wave (r • n.val)‖ ^ 2 ∂solid)
        ≤ solid.real univ * ((K^2 * ε^6)^m * S (0, 0))^2 := by
    rw [← smul_eq_mul, ← integral_const]
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _)
      (ae_of_all _ fun _ => pow_le_pow_left₀ (norm_nonneg _) (hNorm _) 2)
  have hscale : K^2 * ε^6 = gap * (ε^2 / η) := by
    dsimp only [gap]
    field_simp
  apply le_of_mul_le_mul_left _ (show 0 < gap^(2*m) by positivity)
  calc
    _ ≤ solid.real univ * ((K^2 * ε^6)^m * S (0, 0))^2 := hslice.trans hi
    _ = _ := by rw [hscale, mul_pow, mul_comm 2 m, pow_mul, pow_mul]; ring

/-- A fixed enlargement of the degree band for carriers whose scaled
central angular momentum has norm between μ and M. -/
theorem grazingAngularGap_outsideDegreeBand {μ M Q u : ℝ} {l : ℕ}
    (hμ : 0 < μ) (hQ : 0 ≤ Q) (hmin : μ ≤ u) (hmax : u ≤ M)
    (hoff : (l : ℝ) + 1 ≤ Q * μ / 2 ∨ 2 * Q * M ≤ l) :
    (min (μ^2) 1 / 4) * (Q^2 + (l : ℝ)^2) ≤
      |(l : ℝ) * (l + 1) - Q^2 * u^2| := by
  have hl : 0 ≤ (l : ℝ) := Nat.cast_nonneg l
  have hLo := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hμ.le hmin 2) (sq_nonneg Q)
  have hHi := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hμ.le.trans hmin) hmax 2) (sq_nonneg Q)
  have hQfee := mul_le_mul_of_nonneg_right (min_le_left (μ^2) (1 : ℝ)) (sq_nonneg Q)
  have hLfee := mul_le_mul_of_nonneg_right (min_le_right (μ^2) (1 : ℝ)) (sq_nonneg (l : ℝ))
  rcases hoff with hlo | hhi
  · have hb := pow_le_pow_left₀ (by positivity : 0 ≤ (l : ℝ) + 1) hlo 2
    rw [abs_of_nonpos (by nlinarith only [hl, hb, hLo])]
    nlinarith only [hl, hb, hLo, hQfee, hLfee]
  · have hM : 0 ≤ M := hμ.le.trans (hmin.trans hmax)
    have hb := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * Q * M) hhi 2
    have hQM := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hμ.le (hmin.trans hmax) 2) (sq_nonneg Q)
    rw [abs_of_nonneg (by nlinarith only [hl, hb, hHi])]
    nlinarith only [hl, hb, hHi, hQM, hQfee, hLfee]

/-- For the literal signed bump, the sum of squared coefficients outside
the enlarged degree band is O(ε^(4m)) at every fixed order m. -/
theorem grazingLiteralModulatedBump_outsideDegreeBand
    (Harm : Harmonics) (b : Test) {H : Set Space3} (hH : IsCompact H)
    (hb : ∀ y ∉ H, b y = 0) {A : Set GrazingAngularParameters}
    (hA : IsCompact A) {μ M : ℝ} (hμ : 0 < μ) (m : ℕ) :
    ∃ D ≥ 0, ∀ (z v q : Space3) {δ ε κ : ℝ},
      0 < δ → 0 < ε → 0 < κ →
      (z, v, q, δ, ε, (κ * δ)⁻¹) ∈ A →
      (∀ i, grazingCross z q i = ε^2 * v i) →
      μ ≤ ‖v‖ → ‖v‖ ≤ M →
      let d := δ * ε^4
      let K := κ * (ε^9)⁻¹
      let Q := K * ε^2
      let wave := fun x => grazingCarrierPhase (K • q) x * (b (d⁻¹ • (x - z)) : ℂ)
      ∀ r : ℝ,
        let tail := fun j : HarmonicIndex =>
          if (j.1 : ℝ) + 1 ≤ Q * μ / 2 ∨ 2 * Q * M ≤ j.1 then
            ‖grazingScalarAngularCoefficient Harm j.1 j.2 (fun x => wave (r • x))‖ ^ 2
          else 0
        Summable tail ∧ ∑' j, tail j ≤ D * ε^(4*m) := by
  let η := min (μ^2) 1 / 4
  have hη : 0 < η := div_pos (lt_min (by positivity) zero_lt_one) (by norm_num)
  obtain ⟨D, hD, htail⟩ :=
    grazingLiteralModulatedBump_angularTail Harm b hH hb hA hη m
  refine ⟨D / η^(2*m), by positivity, ?_⟩
  intro z v q δ ε κ hδ hε hκ hp hcross hmin hmax d K Q wave r tail
  classical
  let outside (j : HarmonicIndex) : Prop := (j.1 : ℝ) + 1 ≤ Q * μ / 2 ∨ 2 * Q * M ≤ j.1
  have hQ : 0 ≤ Q := by dsimp only [Q, K]; positivity
  have hgap (j : HarmonicIndex) (hj : outside j) :
      η * Q^2 ≤ |(j.1 : ℝ) * (j.1 + 1) - Q^2 * ‖v‖^2| :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg (j.1 : ℝ))) hη.le).trans
      (grazingAngularGap_outsideDegreeBand hμ hQ hmin hmax hj)
  have hnonneg : 0 ≤ tail := by
    intro j
    dsimp only [tail]
    split <;> positivity
  have hsum (s : Finset HarmonicIndex) : ∑ j ∈ s, tail j ≤ D / η^(2*m) * ε^(4*m) := by
    have hfilter : (∑ j ∈ s.filter outside,
          ‖grazingScalarAngularCoefficient Harm j.1 j.2 (fun x => wave (r • x))‖ ^ 2) =
        ∑ j ∈ s, tail j := by
      rw [Finset.sum_filter]
    rw [← hfilter]
    calc
      _ ≤ D * (ε^2 / η)^(2*m) :=
        htail z v q hδ hε hκ hp hcross r _ (fun j hj => hgap j (Finset.mem_filter.mp hj).2)
      _ = _ := by rw [div_pow, ← pow_mul]; ring
  exact ⟨summable_of_sum_le hnonneg hsum, Real.tsum_le_of_sum_le hnonneg hsum⟩

end QG.Scalar.Laboratory.NativePilotAdmission
