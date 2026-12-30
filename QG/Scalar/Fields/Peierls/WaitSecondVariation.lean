import QG.Scalar.Fields.Peierls.WaitFirstVariation
import QG.Scalar.Fields.Operators.InfraredWait
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Oriented Duhamel identities for the actual canonical wait and its vacuum variation. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped ContDiff Topology Interval

namespace QG.Scalar.Fields
open ScalarModel Canonical.TangentBuffer Canonical.BH.RegularFlow Boson
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

private def flightSymbol (t : ℝ) (k : Space3) : ℂ :=
  Complex.exp (-Complex.I * (t * ‖k‖ : ℝ))

private def speedSymbol (k : Space3) : ℂ := -Complex.I * (‖k‖ : ℂ)

private def regularizer (k : Space3) : ℝ := (bracket k ^ 2)⁻¹

private theorem regularizer_pos (k : Space3) : 0 < regularizer k := by
  unfold regularizer bracket
  positivity

private theorem regularizer_bound (k : Space3) : regularizer k ≤ 1 := by
  unfold regularizer
  apply inv_le_one_iff₀.mpr
  right
  unfold bracket
  rw [Real.sq_sqrt (by positivity)]
  linarith [sq_nonneg ‖k‖]

private theorem regularizer_speed_sq_le (k : Space3) : regularizer k * ‖k‖ ^ 2 ≤ 1 := by
  unfold regularizer bracket
  rw [Real.sq_sqrt (by positivity), inv_mul_eq_div]
  exact (div_le_one (by positivity)).mpr (by linarith)

private theorem regularizer_speed_le (k : Space3) : regularizer k * ‖k‖ ≤ 1 := by
  by_cases h : ‖k‖ ≤ 1
  · exact (mul_le_mul_of_nonneg_left h (regularizer_pos k).le).trans
      (by simpa only [mul_one] using regularizer_bound k)
  · refine (mul_le_mul_of_nonneg_left ?_ (regularizer_pos k).le).trans
      (regularizer_speed_sq_le k)
    nlinarith [show 1 < ‖k‖ from lt_of_not_ge h]

private theorem norm_flightSymbol (t : ℝ) (k : Space3) : ‖flightSymbol t k‖ = 1 := by
  simp [flightSymbol, Complex.norm_exp, Complex.mul_re]

private theorem norm_speedSymbol (k : Space3) : ‖speedSymbol k‖ = ‖k‖ := by simp [speedSymbol]

/-- Exact Fourier free evolution on the completed phase coordinates. -/
def phaseFreeFlight (t : ℝ) : Phase →L[ℝ] Phase :=
  mulPhase (w := flightSymbol t) (by unfold flightSymbol; fun_prop)
    (fun k => (norm_flightSymbol t k).le)

private def flightTwoSymbol (t : ℝ) (k : Space3) : ℂ := flightSymbol t k * (regularizer k : ℂ)

private def flightSpeedSymbol (t : ℝ) (k : Space3) : ℂ := flightTwoSymbol t k * speedSymbol k

private def flightTwo (t : ℝ) : Phase →L[ℝ] Phase :=
  mulPhase (w := flightTwoSymbol t)
    (by unfold flightTwoSymbol flightSymbol regularizer bracket; fun_prop)
    (fun k => by
      rw [flightTwoSymbol, norm_mul, norm_flightSymbol, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (regularizer_pos k)]
      exact regularizer_bound k)

/-- The ordinary free flight composed with the Hamiltonian generator from
order two to order zero. -/
def flightSpeed (t : ℝ) : Phase →L[ℝ] Phase :=
  mulPhase (w := flightSpeedSymbol t)
    (by unfold flightSpeedSymbol flightTwoSymbol flightSymbol regularizer bracket speedSymbol; fun_prop)
    (fun k => by
      rw [flightSpeedSymbol, norm_mul, flightTwoSymbol, norm_mul, norm_flightSymbol,
        one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (regularizer_pos k), norm_speedSymbol]
      exact regularizer_speed_le k)

private theorem flightTwo_ae (t : ℝ) (p : Phase) (i : Component) :
    ⇑(flightTwo t p i) =ᵐ[volume] fun k => flightTwoSymbol t k * p i k :=
  mulPhase_ae _ _ _ _

private theorem flightSpeed_ae (t : ℝ) (p : Phase) (i : Component) :
    ⇑(flightSpeed t p i) =ᵐ[volume] fun k => flightSpeedSymbol t k * p i k :=
  mulPhase_ae _ _ _ _

private theorem phaseFreeFlight_ae (t : ℝ) (p : Phase) (i : Component) :
    ⇑(phaseFreeFlight t p i) =ᵐ[volume] fun k => flightSymbol t k * p i k :=
  mulPhase_ae _ _ _ _

private theorem op_bound_from_symbol {A : Phase →L[ℝ] Phase} {w : Space3 → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hw : ∀ k, ‖w k‖ ≤ B)
    (ha : ∀ (p : Phase) (i : Component), ⇑(A p i) =ᵐ[volume] fun k => w k * p i k) :
    ‖A‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro p
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hB (norm_nonneg _))).mpr
  intro i
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (ha p i |>.mono (fun k hk => ?_))).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm p i) hB)
  rw [hk, norm_mul]
  exact mul_le_mul_of_nonneg_right (hw k) (norm_nonneg _)

private theorem flightSymbol_add (t h : ℝ) (k : Space3) :
    flightSymbol (t+h) k = flightSymbol t k * flightSymbol h k := by
  rw [flightSymbol, add_mul, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

private theorem flightSymbol_norm_sub_one (h : ℝ) (k : Space3) :
    ‖flightSymbol h k - 1‖ ≤ |h| * ‖k‖ := by
  have he : flightSymbol h k = Complex.exp (Complex.I * (-(h * ‖k‖) : ℝ)) := by
    simp [flightSymbol]
  rw [he]
  simpa only [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (norm_nonneg k)] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(h * ‖k‖)))

private theorem flightSymbol_error (h : ℝ) (k : Space3) :
    ‖flightSymbol h k - 1 - (h : ℂ) * speedSymbol k‖ ≤ 3 * (|h| * ‖k‖) ^ 2 := by
  let z := (h : ℂ) * speedSymbol k
  have hz : ‖z‖ = |h| * ‖k‖ := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_speedSymbol]
  have he : Complex.exp z = flightSymbol h k := by
    unfold z speedSymbol flightSymbol
    push_cast
    ring_nf
  rw [← hz, ← he]
  change ‖Complex.exp z - 1 - z‖ ≤ _
  by_cases hsmall : ‖z‖ ≤ 1
  · exact (Complex.norm_exp_sub_one_sub_id_le hsmall).trans (by nlinarith [sq_nonneg ‖z‖])
  · have h1 : 1 ≤ ‖z‖ := (lt_of_not_ge hsmall).le
    calc
      ‖Complex.exp z - 1 - z‖ ≤ ‖Complex.exp z - 1‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ 2 * ‖z‖ := by
        have hb := flightSymbol_norm_sub_one h k
        rw [← he, ← hz] at hb
        linarith
      _ ≤ 3 * ‖z‖ ^ 2 := by nlinarith

private theorem flightSpeed_continuous : Continuous flightSpeed := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  refine ⟨ε, hε, fun s hs => ?_⟩
  rw [dist_eq_norm] at hs ⊢
  have hbound : ‖flightSpeed s - flightSpeed t‖ ≤ |s - t| := by
    apply op_bound_from_symbol (w := fun k => flightSpeedSymbol s k - flightSpeedSymbol t k)
      (abs_nonneg _)
    · intro k
      have he : flightSpeedSymbol s k - flightSpeedSymbol t k =
          flightSymbol t k * (flightSymbol (s-t) k - 1) * (regularizer k : ℂ) * speedSymbol k := by
        rw [flightSpeedSymbol, flightSpeedSymbol, flightTwoSymbol, flightTwoSymbol,
          show s = t + (s-t) by linarith, flightSymbol_add]
        ring
      rw [he, norm_mul, norm_mul, norm_mul, norm_flightSymbol, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (regularizer_pos k), norm_speedSymbol]
      calc
        _ ≤ (|s-t| * ‖k‖) * regularizer k * ‖k‖ := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (flightSymbol_norm_sub_one _ _) (regularizer_pos k).le) (norm_nonneg _)
        _ = |s-t| * (regularizer k * ‖k‖ ^ 2) := by ring
        _ ≤ _ := by nlinarith [abs_nonneg (s-t), regularizer_speed_sq_le k]
    · intro p i
      filter_upwards [flightSpeed_ae s p i, flightSpeed_ae t p i,
        Lp.coeFn_sub (flightSpeed s p i) (flightSpeed t p i)] with k h₁ h₂ h₃
      change (flightSpeed s p i - flightSpeed t p i) k = _
      rw [h₃, Pi.sub_apply, h₁, h₂, sub_mul]
  exact hbound.trans_lt (by simpa only [Real.norm_eq_abs] using hs)

private theorem flightTwo_hasDerivAt (t : ℝ) : HasDerivAt flightTwo (flightSpeed t) t := by
  have hbound (h : ℝ) : ‖flightTwo (t+h) - flightTwo t - h • flightSpeed t‖ ≤ 3 * |h| ^ 2 := by
    apply op_bound_from_symbol (w := fun k =>
      flightTwoSymbol (t+h) k - flightTwoSymbol t k - (h : ℂ) * flightSpeedSymbol t k) (by positivity)
    · intro k
      have he :
          flightTwoSymbol (t+h) k - flightTwoSymbol t k - (h : ℂ) * flightSpeedSymbol t k =
          flightSymbol t k * (flightSymbol h k - 1 - (h : ℂ) * speedSymbol k) *
            (regularizer k : ℂ) := by
        simp only [flightSpeedSymbol, flightTwoSymbol, flightSymbol_add]
        ring
      rw [he, norm_mul, norm_mul, norm_flightSymbol, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (regularizer_pos k)]
      calc
        _ ≤ (3 * (|h| * ‖k‖) ^ 2) * regularizer k :=
          mul_le_mul_of_nonneg_right (flightSymbol_error h k) (regularizer_pos k).le
        _ = (3 * |h| ^ 2) * (regularizer k * ‖k‖ ^ 2) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) (regularizer_speed_sq_le k)
    · intro p i
      have hr := Lp.coeFn_smul h (flightSpeed t p i)
      filter_upwards [flightTwo_ae (t+h) p i, flightTwo_ae t p i, flightSpeed_ae t p i, hr,
        Lp.coeFn_sub (flightTwo (t+h) p i) (flightTwo t p i),
        Lp.coeFn_sub (flightTwo (t+h) p i - flightTwo t p i) (h • flightSpeed t p i)]
        with k h₁ h₂ h₃ h₄ h₅ h₆
      change (flightTwo (t+h) p i - flightTwo t p i - h • flightSpeed t p i) k = _
      rw [h₆, Pi.sub_apply, h₅, Pi.sub_apply, h₄, Pi.smul_apply, h₁, h₂, h₃,
        Complex.real_smul, sub_mul, sub_mul, mul_assoc]
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun h : ℝ => 3 * |h|) (𝓝[≠] 0) (𝓝 (0 : ℝ)) := by
    simpa only [abs_zero, mul_zero] using
      ((continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.const_mul (3 : ℝ)).mono_left nhdsWithin_le_nhds
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ hlim
  filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ)] with h hh
  have hn : h ≠ 0 := hh
  have he : h⁻¹ • (flightTwo (t+h) - flightTwo t) - flightSpeed t =
      h⁻¹ • (flightTwo (t+h) - flightTwo t - h • flightSpeed t) := by
    simp only [smul_sub, inv_smul_smul₀ hn]
  rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_inv]
  exact (mul_le_mul_of_nonneg_left (hbound h) (by positivity)).trans_eq
    (by field_simp [abs_ne_zero.mpr hn])

private theorem coordinates_ae {m : ℕ} {y : Amp} (hy : X m y) (i : Component) :
    ⇑(coordinates m y i) =ᵐ[volume] fun k => xWeight m y k i := by
  rw [coordinates, dite_eq_left (hy.1 i)]
  exact (hy.1 i).coeFn_toLp

private theorem regularizer_mul_weight (k : Space3) :
    (regularizer k : ℂ) * (bracket k ^ 2 : ℝ) = 1 := by
  exact_mod_cast inv_mul_cancel₀ (by unfold bracket; positivity : bracket k ^ 2 ≠ 0)

@[simp] theorem phaseFreeFlight_zero (p : Phase) : phaseFreeFlight 0 p = p := by
  funext i
  apply Lp.ext
  filter_upwards [phaseFreeFlight_ae 0 p i] with k hk
  simp [hk, flightSymbol]

theorem phaseFreeFlight_coordinates (t : ℝ) {m : ℕ} {y : Amp} (hy : X m y) :
    phaseFreeFlight t (coordinates m y) = coordinates m (freeFlight t y) := by
  funext i
  apply Lp.ext
  filter_upwards [phaseFreeFlight_ae t (coordinates m y) i,
    coordinates_ae (freeFlight_X t hy) i, coordinates_ae hy i] with k h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  simp only [flightSymbol, freeFlight, xWeight, weightedAmp, Pi.smul_apply, Complex.real_smul]
  ring

private theorem flightTwo_coordinates (t : ℝ) {y : Amp} (hy : X 2 y) :
    flightTwo t (coordinates 2 y) = phaseFreeFlight t (coordinates 0 y) := by
  funext i
  apply Lp.ext
  filter_upwards [flightTwo_ae t (coordinates 2 y) i,
    phaseFreeFlight_ae t (coordinates 0 y) i,
    coordinates_ae hy i, coordinates_ae (lower_X (n := 0) (by decide) hy).1 i] with k h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  simp only [flightTwoSymbol, xWeight, weightedAmp, Pi.smul_apply, Complex.real_smul, pow_zero,
    Complex.ofReal_one, one_mul]
  rw [mul_assoc, ← mul_assoc (regularizer k : ℂ), regularizer_mul_weight, one_mul]

private theorem flightTwo_vectorField (t : ℝ) {u : Amp} (hu : X 2 u)
    (hJu : X 2 (vectorField u)) :
    flightTwo t (coordinates 2 (vectorField u)) = flightSpeed t (coordinates 2 u) := by
  funext i
  apply Lp.ext
  filter_upwards [flightTwo_ae t (coordinates 2 (vectorField u)) i,
    flightSpeed_ae t (coordinates 2 u) i, coordinates_ae hu i, coordinates_ae hJu i]
    with k h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  simp only [flightSpeedSymbol, speedSymbol, vectorField, xWeight, weightedAmp, Pi.smul_apply,
    Complex.real_smul]
  ring

/-- The propagated generator agrees with exact free flight of the
Hamiltonian vector field on admissible input amplitudes. -/
theorem flightSpeed_coordinates (t : ℝ) {u : Amp} (hu : X 2 u) :
    flightSpeed t (coordinates 2 u) = coordinates 0 (freeFlight t (vectorField u)) := by
  funext i
  apply Lp.ext
  filter_upwards [flightSpeed_ae t (coordinates 2 u) i, coordinates_ae hu i,
    coordinates_ae (freeFlight_X t (vectorField_X0 hu)) i] with k h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  simp only [flightSpeedSymbol, flightTwoSymbol, speedSymbol, flightSymbol, vectorField,
    freeFlight, xWeight, weightedAmp, Pi.smul_apply, Complex.real_smul, pow_zero,
    Complex.ofReal_one, one_mul]
  calc
    _ = Complex.exp (-Complex.I * (t * ‖k‖ : ℝ)) * ((regularizer k : ℂ) *
        (bracket k ^ 2 : ℝ)) * (-Complex.I * ‖k‖ * u k i) := by ring
    _ = _ := by rw [regularizer_mul_weight, mul_one, mul_assoc]

private theorem continuousOn_flightSpeed_apply {U : Set ℝ} {f : ℝ → Phase}
    (hf : ContinuousOn f U) (t : ℝ) :
    ContinuousOn (fun s => flightSpeed (t-s) (f s)) U :=
  ((flightSpeed_continuous.comp (continuous_const.sub continuous_id)).continuousOn).clm_apply hf

variable {c : Constants} {C : Chart c}

/-- Exact signed Duhamel identity for the actual solved wait. The residual
uses the actual gradient with the linear vacuum part subtracted. -/
theorem solved_wait_duhamel (e : Canonical.Evolution C) {y : Amp} {f : ℝ → Amp} {T t : ℝ}
    (hf : solves e.radius e.grad y f T) (hy : X 2 y)
    (hT : 0 ≤ T) (ht : t ∈ Icc (-T) T) :
    coordinates 0 (f t) = phaseFreeFlight t (coordinates 0 y) +
      ∫ s in 0..t, flightSpeed (t-s) (coordinates 2 (e.grad (f s)) - coordinates 2 (f s)) := by
  let I := uIcc (0 : ℝ) t
  have h₀ : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT⟩
  have hI : I ⊆ Icc (-T) T := uIcc_subset_Icc h₀ ht
  let H (s : ℝ) := flightTwo (t-s) (coordinates 2 (f s))
  let R (s : ℝ) := flightSpeed (t-s) (coordinates 2 (e.grad (f s)) - coordinates 2 (f s))
  have hdert (s : ℝ) (hs : s ∈ I) : HasDerivAt H (R s) s := by
    have htime := solves_coordinates_hasDerivAt hf 2 s (hI hs)
    have hpart : HasDerivAt (fun a => flightTwo (t-a)) (-flightSpeed (t-s)) s := by
      simpa only [Function.comp_def, zero_sub, neg_one_smul] using
        (flightTwo_hasDerivAt (t-s)).scomp s ((hasDerivAt_const s t).sub (hasDerivAt_id' s))
    have hd := hpart.clm_apply htime
    have hgrad := (e.analytic _ (hf.2 s (hI hs)).1).1
    have hvg := ((hf.2 s (hI hs)).2.2 2).1
    change HasDerivAt H ((-flightSpeed (t-s)) (coordinates 2 (f s)) +
      flightTwo (t-s) (coordinates 2 (vectorField (e.grad (f s))))) s at hd
    rw [flightTwo_vectorField (t-s) hgrad hvg] at hd
    simpa [R, map_sub, sub_eq_add_neg, add_comm] using hd
  have hF : ContinuousOn (fun s => coordinates 2 (f s)) I := fun s hs =>
    (solves_coordinates_hasDerivAt hf 2 s (hI hs)).continuousAt.continuousWithinAt
  have hG : ContinuousOn (fun s => coordinates 2 (e.grad (f s))) I := by
    obtain ⟨G, hGc, hGe⟩ := e.strongAnalytic.gradient
    exact (hGc.continuousOn.comp hF (fun s hs => ⟨f s, (hf.2 s (hI hs)).1, rfl⟩)).congr
      (fun s hs => (hGe _ (hf.2 s (hI hs)).1).2.symm)
  have hRc : ContinuousOn R I := continuousOn_flightSpeed_apply (hG.sub hF) t
  have hEq : EqOn (deriv H) R I := fun s hs => (hdert s hs).deriv
  have hint : IntervalIntegrable (deriv H) volume 0 t := (hRc.congr hEq).intervalIntegrable
  have hcalc : ∫ s in 0..t, R s = H t - H 0 := by
    rw [← intervalIntegral.integral_deriv_eq_sub (fun s hs => (hdert s hs).differentiableAt) hint]
    exact intervalIntegral.integral_congr (fun s hs => (hEq hs).symm)
  have ht' : H t = coordinates 0 (f t) := by
    dsimp only [H]
    rw [sub_self, flightTwo_coordinates _ (hf.2 t ht).1.1, phaseFreeFlight_zero]
  have h₀' : H 0 = phaseFreeFlight t (coordinates 0 y) := by
    dsimp only [H]
    rw [sub_zero, flightTwo_coordinates _ (hf.2 0 h₀).1.1,
      Canonical.SmallBranch.coordinates_congr (lower_X (n := 0) (by decide) (hf.2 0 h₀).1.1).1
        (lower_X (n := 0) (by decide) hy).1 hf.1]
  rw [ht', h₀'] at hcalc
  exact (eq_add_of_sub_eq' hcalc.symm)

private theorem wait_integral_linear_hasDerivAt {f : ℝ × ℝ → Phase} {L : ℝ → Phase →L[ℝ] Phase}
    {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V) {a b : ℝ} (hab : a ≤ b) (hI : Icc a b ⊆ V)
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ V)) (hL : Continuous L) {p : ℝ} (hp : p ∈ U) :
    HasDerivAt (fun x => ∫ t in a..b, L t (f (x, t)))
      (∫ t in a..b, L t (fderiv ℝ f (p, t) (1, 0))) p := by
  let D (q : ℝ × ℝ) := fderiv ℝ f q (1, 0)
  let g (q : ℝ × ℝ) := L q.2 (f q)
  let g' (q : ℝ × ℝ) := L q.2 (D q)
  have hUV : IsOpen (U ×ˢ V) := hU.prod hV
  have hD : ContDiffOn ℝ ∞ D (U ×ˢ V) :=
    (hf.fderiv_of_isOpen hUV (by simp)).clm_apply contDiffOn_const
  have hg : ContinuousOn g (U ×ˢ V) := (hL.comp continuous_snd).continuousOn.clm_apply hf.continuousOn
  have hg' : ContinuousOn g' (U ×ˢ V) := (hL.comp continuous_snd).continuousOn.clm_apply hD.continuousOn
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
  let K := closedBall p (r / 2)
  have hKU : K ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hrU
  have hK : K ∈ 𝓝 p := closedBall_mem_nhds p (half_pos hr)
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  have hcompact : IsCompact (K ×ˢ Icc a b) := (isCompact_closedBall _ _).prod isCompact_Icc
  have hDc : ContinuousOn (fun q => ‖g' q‖) (K ×ˢ Icc a b) :=
    hg'.norm.mono (prod_mono hKU hI)
  obtain ⟨B, hB⟩ := (hcompact.image_of_continuousOn hDc).bddAbove
  have hbound (x : ℝ) (hx : x ∈ K) (t : ℝ) (ht : t ∈ Ioc a b) : ‖g' (x, t)‖ ≤ B :=
    hB ⟨(x,t), ⟨hx, Ioc_subset_Icc_self ht⟩, rfl⟩
  have hsection {j : ℝ × ℝ → Phase} (hj : ContinuousOn j (U ×ˢ V)) {x : ℝ} (hx : x ∈ U) :
      ContinuousOn (fun t => j (x, t)) (Ioc a b) :=
    hj.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨hx, hI (Ioc_subset_Icc_self ht)⟩)
  have hint : Integrable (fun t => g (p, t)) μ := by
    have hcont : ContinuousOn (fun t => g (p, t)) (Icc a b) :=
      hg.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hp, hI ht⟩)
    exact (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hdiff (x : ℝ) (hx : x ∈ K) (t : ℝ) (ht : t ∈ Ioc a b) :
      HasDerivAt (fun x => g (x, t)) (g' (x, t)) x := by
    have hpair := (hasDerivAt_id' x).prodMk (hasDerivAt_const x t)
    have hft := (hf (x,t) ⟨hKU hx, hI (Ioc_subset_Icc_self ht)⟩).contDiffAt
      (hUV.mem_nhds ⟨hKU hx, hI (Ioc_subset_Icc_self ht)⟩)
    have hd := (hft.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x hpair
    exact (L t).hasFDerivAt.comp_hasDerivAt x hd
  have hat := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun x t => g (x,t)) (F' := fun x t => g' (x,t)) (bound := fun _ => B)
    hK ((eventually_mem_set.mpr (hU.mem_nhds hp)).mono
      (fun _ hx => (hsection hg hx).aestronglyMeasurable measurableSet_Ioc))
    hint ((hsection hg' hp).aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht x hx => hbound x hx t ht)
    (integrable_const B)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht x hx => hdiff x hx t ht)).2
  simpa only [intervalIntegral.integral_of_le hab, μ, g, g', D] using hat

private theorem wait_integral_linear_derivative {f : ℝ × ℝ → Phase} {L : ℝ → Phase →L[ℝ] Phase}
    {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V) {a b : ℝ} (hI : uIcc a b ⊆ V)
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ V)) (hL : Continuous L) {p : ℝ} (hp : p ∈ U) :
    HasDerivAt (fun x => ∫ t in a..b, L t (f (x, t)))
      (∫ t in a..b, L t (fderiv ℝ f (p, t) (1, 0))) p := by
  rcases le_total a b with h | h
  · exact wait_integral_linear_hasDerivAt hU hV h (by simpa only [uIcc_of_le h] using hI) hf hL hp
  · have hI' : Icc b a ⊆ V := by simpa only [uIcc_comm a b, uIcc_of_le h] using hI
    have hd := wait_integral_linear_hasDerivAt hU hV h hI' hf hL hp
    have he : (fun x => ∫ t in a..b, L t (f (x, t))) =
        fun x => -(∫ t in b..a, L t (f (x, t))) := by
      funext x
      exact intervalIntegral.integral_symm (f := fun t => L t (f (x,t))) b a
    rw [he, intervalIntegral.integral_symm (f := fun t => L t (fderiv ℝ f (p,t) (1,0))) b a]
    exact hd.neg

private theorem iteratedDeriv_two_eq (f : ℝ → Phase) :
    iteratedDeriv 2 f = deriv (deriv f) := by rw [show 2 = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one]

private theorem iteratedDeriv_wait_integral {f : ℝ × ℝ → Phase} {L : ℝ → Phase →L[ℝ] Phase}
    {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V) {a b : ℝ} (hI : uIcc a b ⊆ V)
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ V)) (hL : Continuous L) {p : ℝ} (hp : p ∈ U) :
    iteratedDeriv 2 (fun x => ∫ t in a..b, L t (f (x, t))) p =
      ∫ t in a..b, L t (iteratedDeriv 2 (fun x => f (x,t)) p) := by
  let D (q : ℝ × ℝ) := fderiv ℝ f q (1, 0)
  have hUV := hU.prod hV
  have hD : ContDiffOn ℝ ∞ D (U ×ˢ V) :=
    (hf.fderiv_of_isOpen hUV (by simp)).clm_apply contDiffOn_const
  have h₁ : (deriv fun x => ∫ t in a..b, L t (f (x, t))) =ᶠ[𝓝 p]
      fun x => ∫ t in a..b, L t (D (x, t)) := by
    filter_upwards [hU.mem_nhds hp] with x hx
    exact (wait_integral_linear_derivative hU hV hI hf hL hx).deriv
  rw [iteratedDeriv_two_eq, h₁.deriv_eq, (wait_integral_linear_derivative hU hV hI hD hL hp).deriv]
  apply intervalIntegral.integral_congr
  intro t ht
  change L t (fderiv ℝ D (p,t) (1,0)) = L t (iteratedDeriv 2 (fun x => f (x,t)) p)
  congr 1
  rw [iteratedDeriv_two_eq]
  have hd {x : ℝ} (hx : x ∈ U) {g : ℝ × ℝ → Phase} (hg : ContDiffOn ℝ ∞ g (U ×ˢ V)) :
      HasDerivAt (fun x => g (x,t)) (fderiv ℝ g (x,t) (1,0)) x := by
    have hgt := (hg (x,t) ⟨hx,hI ht⟩).contDiffAt (hUV.mem_nhds ⟨hx,hI ht⟩)
    exact (hgt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x t))
  have he : (deriv fun x => f (x,t)) =ᶠ[𝓝 p] fun x => D (x,t) := by
    filter_upwards [hU.mem_nhds hp] with x hx
    exact (hd hx hf).deriv
  exact (hd hp hD).deriv.symm.trans he.deriv_eq.symm

private theorem deriv_mem_freeSpace {f : ℝ → Phase} {b : ℝ} (hf : DifferentiableAt ℝ f b)
    (hm : ∀ᶠ x in 𝓝 b, f x ∈ freeSpace) : deriv f b ∈ freeSpace := by
  apply freeSpace_closed.mem_of_tendsto hf.hasDerivAt.tendsto_slope_zero
  have ht : Tendsto (fun h : ℝ => b+h) (𝓝[≠] 0) (𝓝 b) := by
    have hc : Continuous (fun h : ℝ => b+h) := continuous_const.add continuous_id
    have hh := hc.continuousAt (x := (0 : ℝ))
    simpa only [add_zero] using hh.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually hm] with h hh
  exact freeSpace.smul_mem h⁻¹ (freeSpace.sub_mem hh hm.self_of_nhds)

private theorem second_mem_freeSpace {f : ℝ → Phase} {U : Set ℝ} {b : ℝ}
    (hb : b ∈ U) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hm : ∀ x ∈ U, f x ∈ freeSpace) :
    iteratedDeriv 2 f b ∈ freeSpace := by
  rw [iteratedDeriv_two_eq]
  have hd : ContDiffOn ℝ ∞ (deriv f) U := hf.deriv_of_isOpen hU (by simp)
  apply deriv_mem_freeSpace (((hd b hb).contDiffAt (hU.mem_nhds hb)).differentiableAt
    (by simp))
  filter_upwards [hU.mem_nhds hb] with x hx
  exact deriv_mem_freeSpace (((hf x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
    ((eventually_mem_set.mpr (hU.mem_nhds hx)).mono (fun x hx => hm x hx))

private theorem iteratedDeriv_two_clm (L : Phase →L[ℝ] Phase) {f : ℝ → Phase} {b : ℝ}
    (hf : ContDiffAt ℝ 2 f b) :
    iteratedDeriv 2 (L ∘ f) b = L (iteratedDeriv 2 f b) := by
  unfold iteratedDeriv
  rw [L.iteratedFDeriv_comp_left hf le_rfl]
  rfl

/-- The second derivative of the actual vacuum gradient, evaluated twice
on the first free variation. Only its restriction to physical directions is used. -/
def vacuumGradientSecond (G : Phase → Phase) (p : Phase) : Phase :=
  iteratedFDeriv ℝ 2 G 0 (fun _ => p)

/-- The quadratic source on a physical ray equals the second derivative
of the actual canonical gradient along that ray. -/
theorem vacuumGradientSecond_eq_ray (e : Canonical.Evolution C) {G : Phase → Phase}
    (hG : AnalyticAt ℝ G 0)
    (hGeq : ∀ p, inBall e.radius p → G (coordinates 2 p) = coordinates 2 (e.grad p))
    {v : Amp} (hv : X 2 v) :
    vacuumGradientSecond G (coordinates 2 v) =
      iteratedDeriv 2 (fun b : ℝ => coordinates 2 (e.grad (b • v))) 0 := by
  let f := fun b : ℝ => b • coordinates 2 v
  have hzero : inBall e.radius (0 : Amp) := ⟨x_zero 2, by simpa using e.positive.1⟩
  have hball : ∀ᶠ b : ℝ in 𝓝 0, inBall e.radius (b • v) := by
    simpa only [zero_add] using energy_ray_ball hzero hv
  have he : (fun b : ℝ => coordinates 2 (e.grad (b • v))) =ᶠ[𝓝 0] G ∘ f := by
    filter_upwards [hball] with b hb
    change _ = G (b • coordinates 2 v)
    rw [← coordinates_smul b hv, hGeq _ hb]
  have hf : ContDiff ℝ 2 f := contDiff_id.smul contDiff_const
  have hGa : ContDiffAt ℝ 2 G (f 0) := by simpa only [f, zero_smul] using hG.contDiffAt
  have hlin (b : ℝ) : HasDerivAt f (coordinates 2 v) b := by
    simpa only [f, one_smul] using (hasDerivAt_id' b).smul_const (coordinates 2 v)
  have hd₂ : iteratedDeriv 2 f 0 = 0 := by
    rw [iteratedDeriv_two_eq, funext fun b => (hlin b).deriv, deriv_const]
  rw [he.iteratedDeriv_eq 2, iteratedDeriv_vcomp_two hGa hf.contDiffAt, (hlin 0).deriv, hd₂,
    map_zero, add_zero]
  simp only [vacuumGradientSecond, f, zero_smul]

/-- Second endpoint variation on a signed buffered wait. The propagated
source is the second derivative of the represented canonical gradient
on the exact free first variation. -/
theorem buffered_wait_second (e : Canonical.Evolution C) {y : ℝ → Amp} {U : Set ℝ} {δ : ℝ}
    (N : Neighbourhood c e.radius e.grad e.lift e.flow y 0 U δ (e.time / δ))
    (hδ : δ ∈ Ioc 0 e.small) (hsize : xNorm 6 (y 0) ≤ δ) (hy₀ : y 0 =ᵐ[volume] 0)
    {v : Amp} (hv : X 2 v) (hfirst : HasDerivAt (coordinates 2 ∘ y) (coordinates 2 v) 0)
    {G : Phase → Phase} (hG : AnalyticAt ℝ G 0)
    (hGeq : ∀ p, inBall e.radius p → G (coordinates 2 p) = coordinates 2 (e.grad p))
    (hGid : ∀ p ∈ freeSpace, fderiv ℝ G 0 p = p)
    {t : ℝ} (ht : |t| ≤ e.time / δ) :
    iteratedDeriv 2 (fun b => coordinates 0 (e.flow (y b) t)) 0 =
      phaseFreeFlight t (iteratedDeriv 2 (coordinates 0 ∘ y) 0) +
      ∫ s in 0..t, flightSpeed (t-s) (vacuumGradientSecond G (coordinates 2 (freeFlight s v))) := by
  let T := e.time / δ
  let V := Ioo (-N.horizon) N.horizon
  let F (q : ℝ × ℝ) := coordinates 2 (e.flow (y q.1) q.2)
  let R (q : ℝ × ℝ) := coordinates 2 (e.grad (e.flow (y q.1) q.2)) - F q
  let S (s : ℝ) := flightSpeed (t-s)
  have hT : 0 < T := div_pos e.positive.2.2.1 hδ.1
  have h₀ : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT.le⟩
  have hTI : Icc (-T) T ⊆ V := fun _ hs => N.publicTime (abs_le.mpr hs)
  have htI : uIcc 0 t ⊆ Icc (-T) T := uIcc_subset_Icc h₀ (abs_le.mp ht)
  have hOpen : IsOpen (N.domain ×ˢ V) := N.openDomain.prod isOpen_Ioo
  have hF : ContDiffOn ℝ ∞ F (N.domain ×ˢ V) := N.planes 2
  have hSol {b s : ℝ} (hb : b ∈ N.domain) (hs : s ∈ V) :=
    (N.equation b hb).2.2.1.2 s (Ioo_subset_Icc_self hs)
  have hFsection {s : ℝ} (hs : s ∈ V) : ContDiffOn ℝ ∞ (fun b => F (b,s)) N.domain :=
    hF.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hb => ⟨hb,hs⟩)
  have hR : ContDiffOn ℝ ∞ R (N.domain ×ˢ V) :=
    (canonical_gradient_contDiffOn e hOpen (fun q hq => (hSol hq.1 hq.2).1) hF).sub hF
  have hS : Continuous S := flightSpeed_continuous.comp (continuous_const.sub continuous_id)
  have hrep (s : ℝ) (hs : s ∈ uIcc 0 t) :
      iteratedDeriv 2 (fun b => R (b,s)) 0 =
        vacuumGradientSecond G (coordinates 2 (freeFlight s v)) := by
    have hsV := hTI (htI hs)
    have hs₀ : F (0,s) = 0 := by
      have hzero := (e.evolution (y 0) δ (N.equation 0 N.centre).1 hsize hδ).2.1 _
        (zero_development e hy₀ T) s (abs_le.mpr (htI hs))
      exact (Canonical.SmallBranch.coordinates_congr (hSol N.centre hsV).1.1 (x_zero 2)
        hzero.symm).trans (coordinates_zero 2)
    have hFc : ContDiffAt ℝ 2 (fun b => F (b,s)) 0 :=
      ((hFsection hsV 0 N.centre).contDiffAt (N.openDomain.mem_nhds N.centre)).of_le (by simp)
    have hGa : ContDiffAt ℝ 2 G (F (0,s)) := hs₀.symm ▸ hG.contDiffAt
    have hFder : deriv (fun b => F (b,s)) 0 = coordinates 2 (freeFlight s v) :=
      (buffered_wait_first e N hδ hsize hy₀ hv hfirst (abs_le.mpr (htI hs))).deriv
    have hFm := second_mem_freeSpace N.centre N.openDomain (hFsection hsV)
      (fun b hb => coordinates_mem_freeSpace (hSol hb hsV).1.1)
    have hfg : (fun b => R (b,s)) =ᶠ[𝓝 0] (G ∘ fun b => F (b,s)) - fun b => F (b,s) := by
      filter_upwards [N.openDomain.mem_nhds N.centre] with b hb
      exact congrArg (· - F (b,s)) (hGeq _ (hSol hb hsV).1).symm
    rw [hfg.iteratedDeriv_eq 2, iteratedDeriv_sub (hGa.comp 0 hFc) hFc,
      iteratedDeriv_vcomp_two hGa hFc, hs₀, hFder, hGid _ hFm, add_sub_cancel_right,
      vacuumGradientSecond]
  let I (b : ℝ) := ∫ s in 0..t, S s (R (b,s))
  have hIeq : (fun b => coordinates 0 (e.flow (y b) t)) =ᶠ[𝓝 0]
      (phaseFreeFlight t ∘ coordinates 0 ∘ y) + I := by
    filter_upwards [N.openDomain.mem_nhds N.centre] with b hb
    have hTb : 0 ≤ N.horizon := hT.le.trans N.timeBuffer.le
    have htb := abs_le.mp (ht.trans N.timeBuffer.le)
    exact solved_wait_duhamel e (N.equation b hb).2.2.1 ((N.equation b hb).1 2) hTb htb
  have hY : ContDiffAt ℝ 2 (coordinates 0 ∘ y) 0 := by
    have h := (smoothFamily_wait (e := e) N (t := 0) (by simpa using hT.le)).2 0
    refine (((h 0 N.centre).contDiffAt (N.openDomain.mem_nhds N.centre)).of_le
      (show (2 : ℕ∞ω) ≤ ∞ by simp)).congr_of_eventuallyEq ?_
    filter_upwards [N.openDomain.mem_nhds N.centre] with b hb
    exact Canonical.SmallBranch.coordinates_congr ((N.equation b hb).1 0)
      ((hSol hb (hTI h₀)).2.1 0) (N.equation b hb).2.2.1.1.symm
  have hIn : ContDiffAt ℝ 2 I 0 := by
    have h := (smoothFamily_wait (e := e) N ht).2 0
    have heq : I =ᶠ[𝓝 0]
        (fun b => coordinates 0 (e.flow (y b) t)) - (phaseFreeFlight t ∘ coordinates 0 ∘ y) :=
      hIeq.mono fun b hb => (sub_eq_of_eq_add' hb).symm
    have hf : ContDiffAt ℝ 2 (fun b => coordinates 0 (e.flow (y b) t)) 0 :=
      ((h 0 N.centre).contDiffAt (N.openDomain.mem_nhds N.centre)).of_le (by simp)
    exact (hf.sub ((phaseFreeFlight t).contDiff.contDiffAt.comp 0 hY)).congr_of_eventuallyEq heq
  rw [hIeq.iteratedDeriv_eq 2,
    iteratedDeriv_add ((phaseFreeFlight t).contDiff.contDiffAt.comp 0 hY) hIn,
    iteratedDeriv_two_clm (phaseFreeFlight t) hY]
  congr 1
  rw [show iteratedDeriv 2 I 0 = ∫ s in 0..t, S s (iteratedDeriv 2 (fun b => R (b,s)) 0)
    from iteratedDeriv_wait_integral N.openDomain isOpen_Ioo (htI.trans hTI) hR hS N.centre]
  apply intervalIntegral.integral_congr
  intro s hs
  exact congrArg (S s) (hrep s hs)

end QG.Scalar.Fields
