import QG.Scalar.BlackHoles.Binding.Pressure.PressureExteriorReference
import QG.Boson.Labels.Fourier
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! The smooth translated profiles and quantitative localization for the finite exterior
quadrature in Volume V. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology
open QG.ScalarModel QG.Scalar.Geometry QG.Boson.Labels
open QG.Scalar.Binding.PressureExteriorReference

namespace QG.Scalar.Binding.PressureExteriorLocalProfiles

private def unitCutoff (y : Space3) : ℝ :=
  Real.smoothTransition ((1 / 4 - ‖y‖ ^ 2) / (3 / 16))

private theorem unitCutoff_smooth : ContDiff ℝ ∞ unitCutoff := by
  have hn : ContDiff ℝ ∞ (fun y : Space3 => ‖y‖ ^ 2) := contDiff_norm_sq ℝ
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hn).div_const _)

private theorem unitCutoff_one {y : Space3} (hy : ‖y‖ ≤ 1 / 4) : unitCutoff y = 1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (by norm_num)).mpr
  nlinarith [norm_nonneg y]

private theorem unitCutoff_zero {y : Space3} (hy : 1 / 2 ≤ ‖y‖) : unitCutoff y = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  nlinarith [norm_nonneg y]

private theorem unitCutoff_support : HasCompactSupport unitCutoff := by
  apply (isCompact_closedBall (0 : Space3) (1 / 2)).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  by_contra h
  have h' : 1 / 2 ≤ ‖y‖ := (lt_of_not_ge (by simpa only [Metric.mem_closedBall, dist_zero_right] using h)).le
  exact hy (unitCutoff_zero h')

private def unitCutoffSchwartz : Test := unitCutoff_support.toSchwartzMap unitCutoff_smooth

private def scaleEquiv (r : ℝ) (hr : r ≠ 0) : Space3 ≃L[ℝ] Space3 :=
  Units.mk0 r hr • ContinuousLinearEquiv.refl ℝ Space3

private theorem scaleEquiv_apply (r : ℝ) (hr : r ≠ 0) (y : Space3) :
    scaleEquiv r hr y = r • y := rfl

private def scaleSchwartz (r : ℝ) (hr : r ≠ 0) (g : Test) : Test :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (scaleEquiv r hr) g

private theorem scaleSchwartz_apply (r : ℝ) (hr : r ≠ 0) (g : Test) (y : Space3) :
    scaleSchwartz r hr g y = g (r • y) := rfl

/-- The cutoff for the row at `x` has inner plateau `‖x‖/4` and outer support
`‖x‖/2`. -/
def localMask (x : Space3) (hx : 0 < ‖x‖) : Test :=
  (scaleSchwartz ‖x‖⁻¹ (inv_ne_zero hx.ne') unitCutoffSchwartz).compSubConstCLM ℝ x

theorem localMask_apply (x : Space3) (hx : 0 < ‖x‖) (y : Space3) :
    localMask x hx y = unitCutoff (‖x‖⁻¹ • (y - x)) := rfl

theorem localMask_one (x : Space3) (hx : 0 < ‖x‖) {y : Space3}
    (hy : ‖y - x‖ ≤ ‖x‖ / 4) : localMask x hx y = 1 := by
  rw [localMask_apply]
  apply unitCutoff_one
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx.le), ← div_eq_inv_mul, div_le_iff₀ hx]
  linarith

theorem localMask_zero (x : Space3) (hx : 0 < ‖x‖) {y : Space3}
    (hy : ‖x‖ / 2 ≤ ‖y - x‖) : localMask x hx y = 0 := by
  rw [localMask_apply]
  apply unitCutoff_zero
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx.le), ← div_eq_inv_mul, le_div_iff₀ hx]
  linarith

theorem localMask_support (x : Space3) (hx : 0 < ‖x‖) :
    tsupport (⇑(localMask x hx)) ⊆ Metric.closedBall x (‖x‖ / 2) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  by_contra h
  have h' : ‖x‖ / 2 ≤ ‖y - x‖ :=
    (lt_of_not_ge (by simpa only [Metric.mem_closedBall, dist_eq_norm] using h)).le
  exact hy (localMask_zero x hx h')

theorem localMask_exterior (x : Space3) (hx : 0 < ‖x‖) {y : Space3}
    (hy : y ∈ tsupport (⇑(localMask x hx))) : ‖x‖ / 2 ≤ ‖y‖ := by
  have hs : ‖y - x‖ ≤ ‖x‖ / 2 := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using localMask_support x hx hy
  have h := norm_add_le (x - y) y
  rw [sub_add_cancel, norm_sub_rev x y] at h
  linarith

private def scaledProfile (R : ℝ) (hR : 0 < R) (d : ℕ) (x : Space3) (g : Test) : Test :=
  R ^ d • (scaleSchwartz (R ^ 2) (pow_ne_zero _ hR.ne') g).compSubConstCLM ℝ x

private theorem scaledProfile_apply (R : ℝ) (hR : 0 < R) (d : ℕ) (x : Space3) (g : Test)
    (y : Space3) : scaledProfile R hR d x g y = R ^ d * g (R ^ 2 • (y - x)) := rfl

def cutProfile (x : Space3) (hx : 0 < ‖x‖) (f : Test) : Test :=
  SchwartzMap.smulLeftCLM ℝ (⇑(localMask x hx)) f

theorem cutProfile_apply (x : Space3) (hx : 0 < ‖x‖) (f : Test) (y : Space3) :
    cutProfile x hx f y = localMask x hx y * f y :=
  SchwartzMap.smulLeftCLM_apply_apply (localMask x hx).hasTemperateGrowth _ _

theorem cutProfile_support (x : Space3) (hx : 0 < ‖x‖) (f : Test) :
    tsupport (⇑(cutProfile x hx f)) ⊆ Metric.closedBall x (‖x‖ / 2) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  by_contra h
  have h' : ‖x‖ / 2 ≤ ‖y - x‖ :=
    (lt_of_not_ge (by simpa only [Metric.mem_closedBall, dist_eq_norm] using h)).le
  exact hy (by rw [cutProfile_apply, localMask_zero x hx h', zero_mul])

private def cutError (R : ℝ) (hR : 0 < R) (d : ℕ) (x : Space3) (hx : 0 < ‖x‖)
    (g : Test) : Test :=
  scaledProfile R hR d x g - cutProfile x hx (scaledProfile R hR d x g)

private theorem cutError_apply (R : ℝ) (hR : 0 < R) (d : ℕ) (x : Space3) (hx : 0 < ‖x‖)
    (g : Test) (y : Space3) :
    cutError R hR d x hx g y = (1 - localMask x hx y) • scaledProfile R hR d x g y := by
  simp only [cutError, sub_apply, cutProfile_apply, smul_eq_mul, sub_mul, one_mul]

private theorem cutError_deriv_zero (R : ℝ) (hR : 0 < R) (d : ℕ) (x : Space3)
    (hx : 0 < ‖x‖) (g : Test) (n : ℕ) {y : Space3} (hy : ‖y - x‖ < ‖x‖ / 4) :
    iteratedFDeriv ℝ n (cutError R hR d x hx g) y = 0 := by
  have hOpen : IsOpen {y : Space3 | ‖y - x‖ < ‖x‖ / 4} :=
    isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
  have hEq : ⇑(cutError R hR d x hx g) =ᶠ[𝓝 y] (fun _ : Space3 => (0 : ℝ)) := by
    filter_upwards [hOpen.mem_nhds hy] with z hz
    change ‖z - x‖ < ‖x‖ / 4 at hz
    rw [cutError_apply, localMask_one x hx hz.le, sub_self, zero_smul]
  simpa using (hEq.iteratedFDeriv ℝ n).eq_of_nhds

private theorem iteratedFDeriv_scale_translate (g : Test) (r : ℝ) (x y : Space3) (n : ℕ) :
    iteratedFDeriv ℝ n (fun z => g (r • (z - x))) y =
      r ^ n • iteratedFDeriv ℝ n g (r • (y - x)) := by
  let f := fun z : Space3 => g (r • z)
  change iteratedFDeriv ℝ n (fun z => f (z - x)) y = _
  rw [iteratedFDeriv_comp_sub]
  exact congrFun (iteratedFDeriv_comp_const_smul r (g.smooth n)) (y - x)

private theorem localMask_deriv_le (x : Space3) (hx : 0 < ‖x‖) (hx' : 1 ≤ ‖x‖)
    (n : ℕ) (y : Space3) :
    ‖iteratedFDeriv ℝ n (localMask x hx) y‖ ≤ SchwartzMap.seminorm ℝ 0 n unitCutoffSchwartz := by
  change ‖iteratedFDeriv ℝ n (fun u => unitCutoffSchwartz (‖x‖⁻¹ • (u - x))) y‖ ≤ _
  rw [iteratedFDeriv_scale_translate, norm_smul, norm_pow, Real.norm_of_nonneg (inv_nonneg.mpr hx.le)]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (inv_nonneg.mpr hx.le) (inv_le_one_of_one_le₀ hx'))).trans
    (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ unitCutoffSchwartz n _)

private theorem complement_deriv_le (x : Space3) (hx : 0 < ‖x‖) (hx' : 1 ≤ ‖x‖)
    (n : ℕ) (y : Space3) :
    ‖iteratedFDeriv ℝ n (fun z => 1 - localMask x hx z) y‖ ≤
      1 + SchwartzMap.seminorm ℝ 0 n unitCutoffSchwartz := by
  change ‖iteratedFDeriv ℝ n ((fun _ : Space3 => (1 : ℝ)) - ⇑(localMask x hx)) y‖ ≤ _
  rw [iteratedFDeriv_sub (contDiff_const : ContDiff ℝ n (fun _ : Space3 => (1 : ℝ)))
    ((localMask x hx).smooth n)]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (localMask_deriv_le x hx hx' n y))
  cases n with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ n => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]

private theorem scaledProfile_deriv_norm (R : ℝ) (hR : 0 < R) (d : ℕ) (x : Space3)
    (g : Test) (n : ℕ) (y : Space3) :
    ‖iteratedFDeriv ℝ n (scaledProfile R hR d x g) y‖ =
      R ^ (d + 2 * n) * ‖iteratedFDeriv ℝ n g (R ^ 2 • (y - x))‖ := by
  let f := fun y : Space3 => g (R ^ 2 • (y - x))
  have hf : ContDiff ℝ n f := (g.smooth n).comp (by fun_prop)
  change ‖iteratedFDeriv ℝ n (fun y => R ^ d • f y) y‖ = _
  rw [iteratedFDeriv_const_smul_apply' hf.contDiffAt]
  change ‖R ^ d • iteratedFDeriv ℝ n (fun z => g (R ^ 2 • (z - x))) y‖ = _
  rw [iteratedFDeriv_scale_translate, smul_smul, norm_smul,
    Real.norm_of_nonneg (by positivity), ← pow_mul, ← pow_add]

/-- Cutting a scaled, translated Schwartz profile gives rapid error in every
spatial Schwartz seminorm, uniformly in `R ≥ 1` and `‖x‖ ≥ 4`. -/
private theorem cutError_rapid (g : Test) (d k n j M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R, 1 ≤ R → ∀ x : Space3, ∀ hx : 0 < ‖x‖,
      4 ≤ ‖x‖ → (SchwartzMap.seminorm ℝ k n) (cutError R hR d x hx g) ≤
        C / (R ^ j * (1 + ‖x‖) ^ M) := by
  let s := j + M + k + d + 2 * n
  let C := ∑ i ∈ Finset.range (n + 1), (5 : ℝ) ^ (M + k) * (n.choose i : ℝ) *
    (1 + (SchwartzMap.seminorm ℝ 0 i) unitCutoffSchwartz) *
    (SchwartzMap.seminorm ℝ s (n - i)) g
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, fun R hR hR' x hx hx' => SchwartzMap.seminorm_le_bound ℝ k n _
    (div_nonneg hC (by positivity)) fun y => ?_⟩
  by_cases hy : ‖y - x‖ < ‖x‖ / 4
  · rw [cutError_deriv_zero R hR d x hx g n hy, norm_zero, mul_zero]
    positivity
  let z : Space3 := R ^ 2 • (y - x)
  let a := ‖z‖
  have hz : a = R ^ 2 * ‖y - x‖ := by
    simp only [a, z, norm_smul, Real.norm_of_nonneg (sq_nonneg R)]
  have hFar : 1 ≤ ‖y - x‖ := by linarith [le_of_not_gt hy]
  have hR₂ : R ≤ R ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hR') hR.le]
  have hRa : R ≤ a := by
    rw [hz]
    exact hR₂.trans (le_mul_of_one_le_right (sq_nonneg R) hFar)
  have ha : 1 ≤ a := hR'.trans hRa
  have ht : ‖y - x‖ ≤ a := by
    rw [hz]
    exact le_mul_of_one_le_left (norm_nonneg _) (hR'.trans hR₂)
  have hX : 1 + ‖x‖ ≤ 5 * a := by linarith [le_of_not_gt hy]
  have hY : ‖y‖ ≤ 5 * a := by
    have h := norm_add_le (y - x) x
    rw [sub_add_cancel] at h
    linarith [le_of_not_gt hy]
  let c := fun u : Space3 => 1 - localMask x hx u
  let f := scaledProfile R hR d x g
  have hc : ContDiff ℝ ∞ c := contDiff_const.sub ((localMask x hx).smooth (⊤ : ℕ∞))
  have hL := norm_iteratedFDeriv_smul_le hc (f.smooth (⊤ : ℕ∞)) y (n := n) (by simp)
  have hForm : ⇑(cutError R hR d x hx g) = fun y => c y • f y :=
    funext (cutError_apply R hR d x hx g)
  rw [hForm, le_div_iff₀ (by positivity)]
  let W := R ^ j * (1 + ‖x‖) ^ M * ‖y‖ ^ k
  have hW : 0 ≤ W := by dsimp [W]; positivity
  calc
    _ = W * ‖iteratedFDeriv ℝ n (fun y => c y • f y) y‖ := by unfold W; ring
    _ ≤ W * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i c y‖ * ‖iteratedFDeriv ℝ (n - i) f y‖ :=
      mul_le_mul_of_nonneg_left hL hW
    _ ≤ C := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hci := complement_deriv_le x hx (by linarith) i y
      have hfi : ‖iteratedFDeriv ℝ (n - i) f y‖ =
          R ^ (d + 2 * (n - i)) * ‖iteratedFDeriv ℝ (n - i) g z‖ :=
        scaledProfile_deriv_norm R hR d x g (n - i) y
      have hScale : W * R ^ (d + 2 * (n - i)) ≤ (5 : ℝ) ^ (M + k) * a ^ s := by
        calc
          _ ≤ a ^ j * (5 * a) ^ M * (5 * a) ^ k * a ^ (d + 2 * n) := by
            unfold W
            gcongr
            exact (pow_le_pow_right₀ hR' (by omega : d + 2 * (n - i) ≤ d + 2 * n)).trans
              (pow_le_pow_left₀ hR.le hRa _)
          _ = _ := by simp only [s, pow_add, mul_pow]; ring
      let G := ‖iteratedFDeriv ℝ (n - i) g z‖
      let b := (n.choose i : ℝ)
      let A := 1 + (SchwartzMap.seminorm ℝ 0 i) unitCutoffSchwartz
      have hG : a ^ s * G ≤ (SchwartzMap.seminorm ℝ s (n - i)) g :=
        SchwartzMap.le_seminorm ℝ s (n - i) g z
      have hA : 0 ≤ A := by dsimp [A]; positivity
      have hb : 0 ≤ b := by dsimp [b]; positivity
      rw [hfi]
      change W * (b * ‖iteratedFDeriv ℝ i c y‖ * (R ^ (d + 2 * (n - i)) * G)) ≤
        (5 : ℝ) ^ (M + k) * b * A * (SchwartzMap.seminorm ℝ s (n - i)) g
      calc
        _ = (W * R ^ (d + 2 * (n - i))) * (b * ‖iteratedFDeriv ℝ i c y‖ * G) := by ring
        _ ≤ ((5 : ℝ) ^ (M + k) * a ^ s) * (b * A * G) :=
          mul_le_mul hScale
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hci hb) (norm_nonneg _))
            (by dsimp [G]; positivity) (by positivity)
        _ = (5 : ℝ) ^ (M + k) * b * A * (a ^ s * G) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hG (by positivity)

private theorem taper_zero_near_origin {k : Space3} (hk : ‖k‖ < 0.06) :
    taper 1 k = 0 := by
  by_contra h
  have hs := taper_support (R := 1) (by norm_num)
    (subset_closure (s := Function.support (taper 1)) h)
  exact hk.not_ge (by simpa only [one_pow, mul_one] using hs.1)

private def baseSymbol (hbar s : ℝ) (k : Space3) : ℝ :=
  Real.sqrt (2 * hbar) * ((2 * Real.pi) ^ (-3 / 2 : ℝ)) * taper 1 k * ‖k‖ ^ s

private theorem baseSymbol_smooth (hbar s : ℝ) : ContDiff ℝ ∞ (baseSymbol hbar s) := by
  rw [contDiff_iff_contDiffAt]
  intro k
  by_cases hk : k = 0
  · subst k
    have hlocal : baseSymbol hbar s =ᶠ[𝓝 (0 : Space3)] (fun _ => 0) := by
      filter_upwards [Metric.ball_mem_nhds (0 : Space3) (by norm_num : (0 : ℝ) < 0.06)] with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      simp [baseSymbol, taper_zero_near_origin hy]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hlocal
  · exact ((contDiffAt_const.mul (taper_smooth 1 (⊤ : ℕ∞)).contDiffAt).mul
      ((contDiffAt_norm ℝ hk).rpow_const_of_ne (norm_ne_zero_iff.mpr hk)))

private theorem baseSymbol_support (hbar s : ℝ) : HasCompactSupport (baseSymbol hbar s) := by
  apply (isCompact_closedBall (0 : Space3) 0.20).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro k hk
  have h : taper 1 k ≠ 0 := by
    intro hz
    exact hk (by simp [baseSymbol, hz])
  have hs := taper_support (R := 1) (by norm_num)
    (subset_closure (s := Function.support (taper 1)) h)
  simpa only [Metric.mem_closedBall, dist_zero_right, one_pow, mul_one] using hs.2

private def baseSymbolSchwartz (hbar s : ℝ) : 𝓢(Space3, ℂ) :=
  SchwartzMap.postcompCLM Complex.ofRealCLM
    ((baseSymbol_support hbar s).toSchwartzMap (baseSymbol_smooth hbar s))

private theorem baseSymbolSchwartz_apply (hbar s : ℝ) (k : Space3) :
    baseSymbolSchwartz hbar s k = (baseSymbol hbar s k : ℂ) := rfl

private theorem baseSymbol_reality (hbar s : ℝ) (k : Space3) :
    conj (baseSymbolSchwartz hbar s (-k)) = baseSymbolSchwartz hbar s k := by
  simp [baseSymbolSchwartz_apply, baseSymbol, taper]

private def baseProfile (hbar s : ℝ) : Test :=
  (transformSchwartz_preimage (baseSymbolSchwartz hbar s) (baseSymbol_reality hbar s)).choose

private theorem baseProfile_transform (hbar s : ℝ) (k : Space3) :
    transform (baseProfile hbar s) k = (baseSymbol hbar s k : ℂ) := by
  rw [← transformSchwartz_apply]
  exact congrFun (congrArg DFunLike.coe
    (transformSchwartz_preimage (baseSymbolSchwartz hbar s) (baseSymbol_reality hbar s)).choose_spec) k

private theorem transform_scaledProfile (R : ℝ) (hR : 0 < R) (d : ℕ)
    (x : Space3) (g : Test) (k : Space3) :
    transform (scaledProfile R hR d x g) k =
      ((R ^ d / R ^ 6 : ℝ) : ℂ) * Complex.exp (-Complex.I * ⟪k, x⟫_ℝ) *
        transform g ((R ^ 2)⁻¹ • k) := by
  let q := fun y : Space3 => Complex.exp (-Complex.I * ⟪(R ^ 2)⁻¹ • k, y⟫_ℝ) * (g y : ℂ)
  have hphase (y : Space3) :
      -Complex.I * (⟪(R ^ 2)⁻¹ • k, R ^ 2 • (y - x)⟫_ℝ : ℂ) +
          -Complex.I * (⟪k, x⟫_ℝ : ℂ) =
        -Complex.I * (⟪k, y⟫_ℝ : ℂ) := by
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hR.ne'), one_mul, inner_sub_right]
    push_cast
    ring
  unfold transform
  simp only [scaledProfile_apply, Complex.ofReal_mul]
  have hIntegrand (y : Space3) :
      Complex.exp (-Complex.I * ↑⟪k, y⟫_ℝ) * (↑(R ^ d) * ↑(g (R ^ 2 • (y - x)))) =
        (↑(R ^ d) * Complex.exp (-Complex.I * ↑⟪k, x⟫_ℝ)) * q (R ^ 2 • (y - x)) := by
    dsimp [q]
    rw [← hphase y, Complex.exp_add]
    ring
  simp_rw [hIntegrand, integral_const_mul]
  rw [integral_sub_right_eq_self (fun y => q (R ^ 2 • y)) x,
    Measure.integral_comp_smul_of_nonneg volume q (R ^ 2) (hR := sq_nonneg R)]
  simp only [finrank_euclideanSpace_fin, ← pow_mul, Nat.reduceMul, Complex.real_smul,
    Complex.ofReal_inv, div_eq_mul_inv, q]
  push_cast [inv_pow]
  ring

private theorem taper_scale (R : ℝ) (hR : 0 < R) (k : Space3) :
    taper 1 ((R ^ 2)⁻¹ • k) = taper R k := by
  unfold taper
  congr 1
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp

/-- The normalized scalar row in the angular, comoving Fourier coordinates. -/
def exteriorRow (R : ℝ) (x k : Space3) : ℂ :=
  (((2 * Real.pi) ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * (taper R k : ℂ) *
    Complex.exp (-Complex.I * ⟪k, x⟫_ℝ)

private theorem transform_base_scaled (hbar s R : ℝ) (hR : 0 < R) (d : ℕ)
    (hd : (d : ℝ) = 6 + 2 * s) (x k : Space3) :
    transform (scaledProfile R hR d x (baseProfile hbar s)) k =
      ((Real.sqrt (2 * hbar) * ‖k‖ ^ s : ℝ) : ℂ) * exteriorRow R x k := by
  rw [transform_scaledProfile, baseProfile_transform, baseSymbol, taper_scale R hR, norm_smul,
    Real.norm_of_nonneg (by positivity), Real.mul_rpow (by positivity) (norm_nonneg _)]
  have hpoly : (R ^ d / R ^ 6 : ℝ) * ((R ^ 2)⁻¹) ^ s = 1 := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast R 2,
      ← Real.rpow_mul hR.le, ← Real.rpow_natCast R d, ← Real.rpow_natCast R 6,
      ← Real.rpow_sub hR, ← div_eq_mul_inv, ← Real.rpow_sub hR, hd]
    rw [show (6 + 2 * s) - (6 : ℕ) - (2 : ℕ) * s = 0 by push_cast; ring, Real.rpow_zero]
  unfold exteriorRow
  push_cast
  have hC := congrArg (fun a : ℝ => (a : ℂ)) hpoly
  push_cast at hC
  linear_combination
    Complex.exp (-Complex.I * ↑⟪k, x⟫_ℝ) * ↑(Real.sqrt (2 * hbar)) *
      ↑((2 * Real.pi) ^ (-3 / 2 : ℝ)) * ↑(taper R k) * ↑(‖k‖ ^ s) * hC

/-- The position entry of the real scalar Cauchy quadrature for the exterior row. -/
def positionProfile (hbar R : ℝ) (hR : 0 < R) (x : Space3) : Test :=
  scaledProfile R hR 5 x (baseProfile hbar (-1 / 2))

/-- The momentum entry of the second real scalar Cauchy quadrature. -/
def momentumProfile (hbar R : ℝ) (hR : 0 < R) (x : Space3) : Test :=
  scaledProfile R hR 7 x (baseProfile hbar (1 / 2))

theorem positionProfile_transform (hbar R : ℝ) (hR : 0 < R) (x k : Space3) :
    transform (positionProfile hbar R hR x) k =
      ((Real.sqrt (2 * hbar) * ‖k‖ ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * exteriorRow R x k :=
  transform_base_scaled hbar _ R hR 5 (by norm_num) x k

theorem momentumProfile_transform (hbar R : ℝ) (hR : 0 < R) (x k : Space3) :
    transform (momentumProfile hbar R hR x) k =
      ((Real.sqrt (2 * hbar) * ‖k‖ ^ (1 / 2 : ℝ) : ℝ) : ℂ) * exteriorRow R x k :=
  transform_base_scaled hbar _ R hR 7 (by norm_num) x k

private theorem cutError_continuousSeminorm_rapid (g : Test) (d j M : ℕ)
    (p : Seminorm ℝ Test) (hp : Continuous p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R, 1 ≤ R → ∀ x : Space3, ∀ hx : 0 < ‖x‖,
      4 ≤ ‖x‖ → p (cutError R hR d x hx g) ≤ C / (R ^ j * (1 + ‖x‖) ^ M) := by
  obtain ⟨t, K, _, hK⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ Space3 ℝ) p hp
  choose C hC hrapid using fun i : ℕ × ℕ => cutError_rapid g d i.1 i.2 j M
  let L := ∑ i ∈ t, C i
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => hC i
  refine ⟨(K : ℝ) * L, by positivity, fun R hR hR' x hx hx' => ?_⟩
  let f := cutError R hR d x hx g
  let v := R ^ j * (1 + ‖x‖) ^ M
  have hv : 0 < v := by dsimp [v]; positivity
  have hFin : (t.sup (schwartzSeminormFamily ℝ Space3 ℝ)) f ≤ L / v := by
    apply Seminorm.finset_sup_apply_le (div_nonneg hL hv.le)
    intro i hi
    exact (hrapid i R hR hR' x hx hx').trans
      (div_le_div_of_nonneg_right (Finset.single_le_sum (fun l _ => hC l) hi) hv.le)
  calc
    p f ≤ (K : ℝ) * (t.sup (schwartzSeminormFamily ℝ Space3 ℝ)) f := hK f
    _ ≤ (K : ℝ) * (L / v) := mul_le_mul_of_nonneg_left hFin K.coe_nonneg
    _ = _ := by rw [mul_div_assoc]

private def decayEnvelope (k : Space3) : ℝ :=
  ((1 + ‖k‖) ^ 2)⁻¹ * (1 + ‖k‖⁻¹)

private theorem decayEnvelope_nonneg (k : Space3) : 0 ≤ decayEnvelope k := by
  unfold decayEnvelope
  positivity

private theorem decayEnvelope_memLp : MemLp decayEnvelope 2 volume := by
  let tail := fun k : Space3 => ((1 + ‖k‖) ^ 2)⁻¹
  let ball := Metric.ball (0 : Space3) 1
  let localInv := ball.indicator fun k : Space3 => ‖k‖⁻¹
  have htail_nonneg (k : Space3) : 0 ≤ tail k := by dsimp [tail]; positivity
  have htail : MemLp tail 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm (by dsimp [tail]; fun_prop)).2
    have h : Integrable (fun k : Space3 => (1 + ‖k‖) ^ (-(4 : ℝ))) volume :=
      integrable_one_add_norm (μ := volume) (by norm_num)
    simpa only [tail, Real.norm_eq_abs, abs_of_nonneg (htail_nonneg _), inv_pow, ← pow_mul,
      Nat.reduceMul, Real.rpow_neg (by positivity : 0 ≤ 1 + ‖(_ : Space3)‖), Real.rpow_ofNat] using h
  have hlocal : MemLp localInv 2 volume := by
    rw [memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet]
    apply (memLp_two_iff_integrable_sq_norm (by fun_prop)).2
    have h : IntegrableOn (fun k : Space3 => ‖k‖ ^ (-(2 : ℝ))) ball volume :=
      integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2) (by simp) (by norm_num)
        (Eventually.of_forall fun k => by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul])
        (by simp_rw [Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat]; fun_prop)
    simpa only [IntegrableOn, ball, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_pow,
      Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat] using h
  apply ((htail.const_mul 2).add hlocal).mono (by unfold decayEnvelope; fun_prop)
  filter_upwards [] with k
  have hv : 0 ≤ localInv k := by
    by_cases hk : k ∈ ball <;> simp [localInv, hk, inv_nonneg.mpr (norm_nonneg _)]
  have ht1 : tail k ≤ 1 := inv_le_one_of_one_le₀
    (one_le_pow₀ (by linarith [norm_nonneg k] : 1 ≤ 1 + ‖k‖))
  simp only [Real.norm_eq_abs, abs_of_nonneg (decayEnvelope_nonneg k), Pi.add_apply,
    abs_of_nonneg (show 0 ≤ 2 * tail k + localInv k by positivity)]
  change tail k * (1 + ‖k‖⁻¹) ≤ 2 * tail k + localInv k
  by_cases hk : k ∈ ball
  · rw [show localInv k = ‖k‖⁻¹ from Set.indicator_of_mem hk _]
    rw [mul_add, mul_one]
    linarith [mul_le_of_le_one_left (inv_nonneg.mpr (norm_nonneg k)) ht1, htail_nonneg k]
  · rw [show localInv k = 0 from Set.indicator_of_notMem hk _, add_zero]
    have hn : 1 ≤ ‖k‖ := le_of_not_gt (fun h => hk (by simpa [ball] using h))
    have hi := inv_le_one_of_one_le₀ hn
    exact (mul_le_mul_of_nonneg_left (show 1 + ‖k‖⁻¹ ≤ 2 by linarith)
      (htail_nonneg k)).trans_eq (mul_comm _ _)

private theorem cutError_weighted (g : Test) (d m n j M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R, 1 ≤ R → ∀ x : Space3, ∀ hx : 0 < ‖x‖,
      4 ≤ ‖x‖ → ∀ w : Space3 → ℝ, Measurable w →
      (∀ k, |w k| ≤ (1 + ‖k‖) ^ m * (1 + ‖k‖⁻¹)) →
      let e := fun k => w k • iteratedFDeriv ℝ n
        (transformSchwartz (cutError R hR d x hx g)) k
      MemLp e 2 volume ∧ eLpNorm e 2 volume ≤ ENNReal.ofReal (C / (R ^ j * (1 + ‖x‖) ^ M)) := by
  let t := Finset.Iic (m + 2, n)
  let q := t.sup (schwartzSeminormFamily ℝ Space3 ℂ)
  have hq : Continuous q := Seminorm.continuous_finsetSup fun i _ =>
    (schwartz_withSeminorms ℝ Space3 ℂ).continuous_seminorm i
  let p := q.comp transformSchwartz.toLinearMap
  have hp : Continuous p := hq.comp transformSchwartz.continuous
  obtain ⟨K, hK, hrapid⟩ := cutError_continuousSeminorm_rapid g d j M p hp
  let L := (eLpNorm decayEnvelope 2 volume).toReal
  have hL : ENNReal.ofReal L = eLpNorm decayEnvelope 2 volume :=
    ENNReal.ofReal_toReal decayEnvelope_memLp.eLpNorm_ne_top
  refine ⟨2 ^ (m + 2) * K * L, by positivity, fun R hR hR' x hx hx' w hw hwBound => ?_⟩
  let f := transformSchwartz (cutError R hR d x hx g)
  let e := fun k => w k • iteratedFDeriv ℝ n f k
  let v := R ^ j * (1 + ‖x‖) ^ M
  let A : ℝ := 2 ^ (m + 2) * K / v
  have hA : 0 ≤ A := by dsimp [A, v]; positivity
  have hf : q f ≤ K / v := hrapid R hR hR' x hx hx'
  have he : AEStronglyMeasurable e (volume : Measure Space3) :=
    hw.aestronglyMeasurable.smul ((f.smooth n).continuous_iteratedFDeriv le_rfl).aestronglyMeasurable
  have heBound : ∀ᵐ k ∂volume, ‖e k‖ ≤ A * ‖decayEnvelope k‖ := by
    filter_upwards [] with k
    have hpoly : (1 + ‖k‖) ^ (m + 2) * ‖iteratedFDeriv ℝ n f k‖ ≤ A := by
      calc
        _ ≤ (2 : ℝ) ^ (m + 2) * q f :=
          SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (m + 2, n))
            le_rfl le_rfl f k
        _ ≤ _ := by dsimp [A]; rw [mul_div_assoc]; gcongr
    have hpos : 0 < 1 + ‖k‖ := by positivity
    simp only [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (decayEnvelope_nonneg k)]
    calc
      _ ≤ ((1 + ‖k‖) ^ m * (1 + ‖k‖⁻¹)) * ‖iteratedFDeriv ℝ n f k‖ :=
        mul_le_mul_of_nonneg_right (hwBound k) (norm_nonneg _)
      _ = ((1 + ‖k‖) ^ (m + 2) * ‖iteratedFDeriv ℝ n f k‖) * decayEnvelope k := by
        unfold decayEnvelope
        rw [pow_add]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hpoly (decayEnvelope_nonneg k)
  refine ⟨MemLp.of_le_mul decayEnvelope_memLp he heBound, ?_⟩
  calc
    eLpNorm e 2 volume ≤ ENNReal.ofReal A * eLpNorm decayEnvelope 2 volume :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul he heBound 2
    _ = _ := by rw [← hL, ← ENNReal.ofReal_mul hA]; congr 1; unfold A; ring

/-- The weighted angular-Fourier derivative of the error from cutting a real profile at `x`. -/
def weightedLocalizationError (x : Space3) (hx : 0 < ‖x‖) (f : Test)
    (w : Space3 → ℝ) (n : ℕ) (k : Space3) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => Space3) ℂ :=
  w k • iteratedFDeriv ℝ n (transformSchwartz (f - cutProfile x hx f)) k

/-- For either literal quadrature, the Lebesgue momentum L² norm of the weighted
Fourier derivative of order `n` decays by arbitrary powers of `R` and `1 + ‖x‖`.
The constant depends only on `hbar, m, n, j, M` and is uniform over the
measurable weights in the displayed pointwise bound. -/
theorem profiles_weighted_rapid (hbar : ℝ) (m n j M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R, 1 ≤ R → ∀ x : Space3, ∀ hx : 0 < ‖x‖,
      4 ≤ ‖x‖ → ∀ w : Space3 → ℝ, Measurable w →
      (∀ k, |w k| ≤ (1 + ‖k‖) ^ m * (1 + ‖k‖⁻¹)) →
      ∀ f : Test, (f = positionProfile hbar R hR x ∨ f = momentumProfile hbar R hR x) →
        MemLp (weightedLocalizationError x hx f w n) 2 volume ∧
        eLpNorm (weightedLocalizationError x hx f w n) 2 volume ≤
          ENNReal.ofReal (C / (R ^ j * (1 + ‖x‖) ^ M)) := by
  obtain ⟨A, hA, hpos⟩ := cutError_weighted (baseProfile hbar (-1 / 2)) 5 m n j M
  obtain ⟨B, hB, hmom⟩ := cutError_weighted (baseProfile hbar (1 / 2)) 7 m n j M
  refine ⟨max A B, hA.trans (le_max_left _ _), fun R hR hR' x hx hx' w hw hwb f hf => ?_⟩
  have hden : 0 ≤ R ^ j * (1 + ‖x‖) ^ M := by positivity
  rcases hf with rfl | rfl
  · obtain ⟨hm, hb⟩ := hpos R hR hR' x hx hx' w hw hwb
    exact ⟨hm, hb.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (le_max_left _ _) hden))⟩
  · obtain ⟨hm, hb⟩ := hmom R hR hR' x hx hx' w hw hwb
    exact ⟨hm, hb.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (le_max_right _ _) hden))⟩

/-- The spatial support of any cut profile lies in the exterior of the unit ball
when the row center has norm at least four. -/
theorem cutProfile_exterior (x : Space3) (hx : 0 < ‖x‖) (hx' : 4 ≤ ‖x‖)
    (f : Test) {y : Space3} (hy : y ∈ tsupport (⇑(cutProfile x hx f))) : 1 < ‖y‖ := by
  have hs : ‖y - x‖ ≤ ‖x‖ / 2 := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using cutProfile_support x hx f hy
  have h := norm_add_le (x - y) y
  rw [sub_add_cancel, norm_sub_rev x y] at h
  linarith

/-- The literal position-only quadrature as a Cauchy label. -/
def positionQuadrature (hbar R : ℝ) (hR : 0 < R) (x : Space3) : Label :=
  ((0, positionProfile hbar R hR x), 0)

/-- The literal momentum-only quadrature as a Cauchy label. -/
def momentumQuadrature (hbar R : ℝ) (hR : 0 < R) (x : Space3) : Label :=
  (0, (0, momentumProfile hbar R hR x))

private theorem transform_zero_test (k : Space3) : transform (⇑(0 : Test)) k = 0 := by
  simp [transform]

private theorem exteriorRow_zero (R : ℝ) (hR : 0 < R) (x : Space3) :
    exteriorRow R x 0 = 0 := by
  have ht : taper R 0 = 0 := by
    by_contra h
    have hl := (taper_support hR (subset_closure (s := Function.support (taper R)) h)).1
    rw [norm_zero] at hl
    exact (not_le_of_gt (mul_pos (by norm_num) (pow_pos hR 2))) hl
  simp [exteriorRow, ht]

private theorem norm_div_root (hbar : ℝ) (hhbar : 0 < hbar) (k : Space3) (hk : k ≠ 0) :
    ((‖k‖ : ℝ) : ℂ) *
        (↑(Real.sqrt (2 * hbar) * ‖k‖ ^ (-1 / 2 : ℝ)) : ℂ) =
      (↑(Real.sqrt (2 * hbar * ‖k‖)) : ℂ) := by
  have h : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hn : ‖k‖ ^ (-1 / 2 : ℝ) = (Real.sqrt ‖k‖)⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg h.le, Real.sqrt_eq_rpow]
  rw [hn, Real.sqrt_mul (by positivity : 0 ≤ 2 * hbar), ← Complex.ofReal_mul]
  apply Complex.ofReal_injective.eq_iff.mpr
  have hs : 0 < Real.sqrt ‖k‖ := Real.sqrt_pos.2 h
  have hcancel : ‖k‖ * (Real.sqrt ‖k‖)⁻¹ = Real.sqrt ‖k‖ := by
    rw [← div_eq_mul_inv, div_eq_iff hs.ne', ← pow_two, Real.sq_sqrt h.le]
  rw [← mul_left_comm, hcancel]

theorem positionQuadrature_amplitude (hbar R : ℝ) (hhbar : 0 < hbar) (hR : 0 < R)
    (x k : Space3) : amplitude hbar (positionQuadrature hbar R hR x) k sc = exteriorRow R x k := by
  by_cases hk : k = 0
  · subst k
    simp [amplitude, exteriorRow_zero R hR x]
  have hden : (↑(Real.sqrt (2 * hbar * ‖k‖)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.2 (mul_pos (by positivity) (norm_pos_iff.mpr hk))).ne'
  change (↑‖k‖ * transform (positionProfile hbar R hR x) k +
    Complex.I * transform (⇑(0 : Test)) k) / _ = _
  rw [transform_zero_test, mul_zero, add_zero, positionProfile_transform, ← mul_assoc,
    norm_div_root hbar hhbar k hk]
  exact mul_div_cancel_left₀ _ hden

theorem momentumQuadrature_amplitude (hbar R : ℝ) (hhbar : 0 < hbar) (hR : 0 < R)
    (x k : Space3) : amplitude hbar (momentumQuadrature hbar R hR x) k sc =
      Complex.I * exteriorRow R x k := by
  by_cases hk : k = 0
  · subst k
    simp [amplitude, exteriorRow_zero R hR x]
  have hden : (↑(Real.sqrt (2 * hbar * ‖k‖)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.2 (mul_pos (by positivity) (norm_pos_iff.mpr hk))).ne'
  change (↑‖k‖ * transform (⇑(0 : Test)) k +
    Complex.I * transform (momentumProfile hbar R hR x) k) / _ = _
  rw [transform_zero_test, mul_zero, zero_add, momentumProfile_transform, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul (by positivity : 0 ≤ 2 * hbar), mul_left_comm, mul_div_cancel_left₀ _ hden]

/-- Exact Cauchy conversion on the scalar component for real position and momentum tests,
including at zero under the totalized division convention. -/
theorem scalarCauchyAmplitude (hbar : ℝ) (hhbar : 0 < hbar) (q p : Test) (k : Space3) :
    amplitude hbar ((0, q), (0, p)) k sc =
      (↑(Real.sqrt (2 * hbar)) : ℂ)⁻¹ *
        ((↑(Real.sqrt ‖k‖) : ℂ) * transform q k +
          Complex.I * (↑(Real.sqrt ‖k‖) : ℂ)⁻¹ * transform p k) := by
  change (↑‖k‖ * transform q k + Complex.I * transform p k) /
    (↑(Real.sqrt (2 * hbar * ‖k‖)) : ℂ) = _
  by_cases hk : k = 0
  · simp [hk]
  have hB : (↑(Real.sqrt (2 * hbar)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne'
  have hS : (↑(Real.sqrt ‖k‖) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (norm_pos_iff.mpr hk)).ne'
  have hSq : (↑(Real.sqrt ‖k‖) : ℂ) ^ 2 = ↑‖k‖ := by
    exact_mod_cast Real.sq_sqrt (norm_nonneg k)
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * hbar), Complex.ofReal_mul, ← hSq]
  field_simp

/-- The Cauchy conversion weights and both weights with an extra inverse
half energy fit the polynomial times inverse-norm majorant in
`profiles_weighted_rapid`. Here `‖k‖` is the comoving scalar energy. -/
theorem cauchyWeights_control (k : Space3) :
    let s := Real.sqrt ‖k‖
    let b := (1 + ‖k‖) * (1 + ‖k‖⁻¹)
    |s| ≤ b ∧ |s⁻¹| ≤ b ∧ |s⁻¹ * s| ≤ b ∧ |s⁻¹ * s⁻¹| ≤ b := by
  dsimp
  let s := Real.sqrt ‖k‖
  let b := (1 + ‖k‖) * (1 + ‖k‖⁻¹)
  change |s| ≤ b ∧ |s⁻¹| ≤ b ∧ |s⁻¹ * s| ≤ b ∧ |s⁻¹ * s⁻¹| ≤ b
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hi : 0 ≤ s⁻¹ := inv_nonneg.mpr hs
  have hn : 0 ≤ ‖k‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  have hsq : s ^ 2 = ‖k‖ := Real.sq_sqrt (norm_nonneg _)
  have hisq : s⁻¹ ^ 2 = ‖k‖⁻¹ := by rw [inv_pow, hsq]
  have hb₁ : 1 + ‖k‖ ≤ b :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  have hb₂ : 1 + ‖k‖⁻¹ ≤ b :=
    le_mul_of_one_le_left (by positivity) (by linarith [norm_nonneg k])
  have hc : s⁻¹ * s ≤ 1 := by
    by_cases h : s = 0
    · simp [h]
    · rw [inv_mul_cancel₀ h]
  simp only [abs_of_nonneg hs, abs_of_nonneg hi,
    abs_of_nonneg (mul_nonneg hi hs), abs_of_nonneg (mul_nonneg hi hi)]
  refine ⟨?_, ?_, hc.trans (by linarith), ?_⟩
  · exact (show s ≤ 1 + ‖k‖ by nlinarith [sq_nonneg (s - 1 / 2)]).trans hb₁
  · exact (show s⁻¹ ≤ 1 + ‖k‖⁻¹ by nlinarith [sq_nonneg (s⁻¹ - 1 / 2)]).trans hb₂
  · rw [← pow_two, hisq]
    linarith

theorem cutProfile_one (x : Space3) (hx : 0 < ‖x‖) (f : Test) {y : Space3}
    (hy : ‖y - x‖ ≤ ‖x‖ / 4) : cutProfile x hx f y = f y := by
  rw [cutProfile_apply, localMask_one x hx hy, one_mul]

end QG.Scalar.Binding.PressureExteriorLocalProfiles
