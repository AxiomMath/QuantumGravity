import QG.Scalar.Geometry.Dirichlet.PhaseRiesz
import QG.Scalar.Geometry.Dirichlet.Plancherel

/-! The angular elliptic multiplier and the physical gradient of a bounded phase load. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate ENNReal
namespace QG.Scalar.Geometry.Dirichlet
open ScalarModel Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

/-- The angular-frequency symbol of `1 − Δ + Δ²`. -/
def smoothingSymbol (k : Space3) : ℝ := 1 + ‖k‖ ^ 2 + ‖k‖ ^ 4

private theorem one_le_smoothingSymbol (k : Space3) : 1 ≤ smoothingSymbol k := by
  unfold smoothingSymbol
  exact (le_add_of_nonneg_right (sq_nonneg ‖k‖)).trans (le_add_of_nonneg_right (by positivity))

private theorem smoothingSymbol_pos (k : Space3) : 0 < smoothingSymbol k :=
  zero_lt_one.trans_le (one_le_smoothingSymbol k)

/-- Apply the inverse elliptic multiplier to a physical amplitude. -/
def smoothAmp (v : Amp) : Amp := weightedAmp v (fun k => (smoothingSymbol k)⁻¹)

private theorem coordinates_ae_of_X {v : Amp} (hv : X 2 v) (i : Component) :
    ⇑(coordinates 2 v i) =ᵐ[volume] fun k => xWeight 2 v k i := by
  simp only [coordinates, dite_eq_left (hv.1 i)]
  exact (hv.1 i).coeFn_toLp

private theorem weightedAmp_X {m : ℕ} {v : Amp} (hv : X m v) {w : Space3 → ℝ}
    (hw : Measurable w) {B : ℝ} (hb : ∀ k, |w k| ≤ B) : X m (weightedAmp v w) := by
  have he : xWeight m (weightedAmp v w) = weightedAmp v (fun k => w k * bracket k ^ m) := by
    funext k
    simp only [xWeight, weightedAmp, smul_smul, mul_comm]
  rw [X, he]
  refine (weighted_amplitude_of_X hv (hw.mul (by unfold bracket; fun_prop)) (B := B) ?_).1
  intro k
  change |w k * bracket k ^ m| ≤ B * bracket k ^ m
  have hn : 0 ≤ bracket k ^ m := by unfold bracket; positivity
  rw [abs_mul, abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_right (hb k) hn

private theorem invSymbol_measurable : Measurable (fun k : Space3 => (smoothingSymbol k)⁻¹) := by
  unfold smoothingSymbol
  fun_prop

private theorem abs_invSymbol_le (k : Space3) : |(smoothingSymbol k)⁻¹| ≤ 1 := by
  rw [abs_of_nonneg (inv_nonneg.mpr (smoothingSymbol_pos k).le)]
  exact inv_le_one_of_one_le₀ (one_le_smoothingSymbol k)

theorem smoothAmp_X {v : Amp} (hv : X 2 v) : X 2 (smoothAmp v) :=
  weightedAmp_X hv invSymbol_measurable abs_invSymbol_le

theorem smoothAmp_smooth {v : Amp} (hv : SmoothEnergy v) : SmoothEnergy (smoothAmp v) :=
  fun m => weightedAmp_X (hv m) invSymbol_measurable abs_invSymbol_le

private def weightedCoordinates {w : Space3 → ℝ} (hw : Measurable w)
    {B : ℝ} (hb : ∀ k, |w k| ≤ B) : Phase →L[ℝ] Phase :=
  let h : MemLp w ∞ volume := memLp_top_of_bound hw.aestronglyMeasurable B (Eventually.of_forall hb)
  let M := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).holderL volume ∞ 2 2 (h.toLp w)
  ContinuousLinearMap.pi (fun i : Component => M ∘L ContinuousLinearMap.proj i)

private theorem weightedCoordinates_ae {w : Space3 → ℝ} (hw : Measurable w)
    {B : ℝ} (hb : ∀ k, |w k| ≤ B) (p : Phase) (i : Component) :
    ⇑(weightedCoordinates hw hb p i) =ᵐ[volume] fun k => w k • p i k := by
  let h : MemLp w ∞ volume := memLp_top_of_bound hw.aestronglyMeasurable B (Eventually.of_forall hb)
  exact ((ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).coeFn_holder (h.toLp w) (p i)).trans
    (h.coeFn_toLp.mono fun k hk => by simp only [ContinuousLinearMap.lsmul_apply, hk])

private theorem weightedCoordinates_apply {w : Space3 → ℝ} (hw : Measurable w)
    {B : ℝ} (hb : ∀ k, |w k| ≤ B) {v : Amp} (hv : X 2 v) :
    weightedCoordinates hw hb (coordinates 2 v) = coordinates 2 (weightedAmp v w) := by
  funext i
  apply Lp.ext
  filter_upwards [weightedCoordinates_ae hw hb (coordinates 2 v) i, coordinates_ae_of_X hv i,
    coordinates_ae_of_X (weightedAmp_X hv hw hb) i] with k hm hvk hwk
  rw [hm, hvk, hwk]
  simp only [xWeight, weightedAmp, Pi.smul_apply, smul_smul, mul_comm]

/-- The bounded inverse elliptic multiplier on the weighted phase coordinates. -/
def smoothAmpCoordinates : Phase →L[ℝ] Phase :=
  weightedCoordinates invSymbol_measurable abs_invSymbol_le

theorem smoothAmpCoordinates_apply {v : Amp} (hv : X 2 v) :
    smoothAmpCoordinates (coordinates 2 v) = coordinates 2 (smoothAmp v) :=
  weightedCoordinates_apply invSymbol_measurable abs_invSymbol_le hv

private def gradientWeight (k : Space3) : ℝ := bracket k ^ 4 / smoothingSymbol k

private theorem gradientWeight_measurable : Measurable gradientWeight := by
  unfold gradientWeight bracket smoothingSymbol
  fun_prop

private theorem abs_gradientWeight_le (k : Space3) : |gradientWeight k| ≤ 2 := by
  rw [gradientWeight, abs_of_nonneg (div_nonneg (by positivity) (smoothingSymbol_pos k).le),
    div_le_iff₀ (smoothingSymbol_pos k), show (4 : ℕ) = 2 * 2 by decide, pow_mul,
    bracket, Real.sq_sqrt (by positivity), smoothingSymbol]
  nlinarith [norm_nonneg k]

/-- The physical gradient from the projected weighted Riesz representative. -/
def physicalRiesz : (Phase →L[ℝ] ℝ) →L[ℝ] Phase :=
  weightedCoordinates gradientWeight_measurable abs_gradientWeight_le ∘L phaseRiesz

theorem physicalRiesz_spec (l : Phase →L[ℝ] ℝ) :
    ∃ y : Amp, X 2 y ∧ coordinates 2 y = physicalRiesz l ∧
      ∀ v, X 2 v → l (coordinates 2 (smoothAmp v)) = 2 * (pairAmp y v).re := by
  obtain ⟨z, hz, hc, hl⟩ := phaseRiesz_spec l
  let y := weightedAmp z gradientWeight
  refine ⟨y, weightedAmp_X hz gradientWeight_measurable abs_gradientWeight_le, ?_, ?_⟩
  · change coordinates 2 y = weightedCoordinates gradientWeight_measurable abs_gradientWeight_le (phaseRiesz l)
    rw [← hc, weightedCoordinates_apply _ _ hz]
  · intro v hv
    rw [hl _ (smoothAmp_X hv)]
    congr 2
    apply integral_congr_ae
    filter_upwards with k
    apply Finset.sum_congr rfl
    intro i _
    simp only [y, smoothAmp, xWeight, weightedAmp, Pi.smul_apply, Complex.real_smul,
      map_mul, map_pow, map_inv₀, Complex.conj_ofReal, gradientWeight, div_eq_mul_inv, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_inv]
    ring

end QG.Scalar.Geometry.Dirichlet
