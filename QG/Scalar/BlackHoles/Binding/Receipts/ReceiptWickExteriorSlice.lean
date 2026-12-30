import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickProjectedCosts
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteBandCuts
import QG.Scalar.BlackHoles.Binding.Receipts.AxialWickParity
import QG.Geometry.Constraints.Sphere
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The two scalar exterior tails of the mixed receipt shear. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Classical ENNReal

namespace QG.Scalar.Binding.ReceiptWickExteriorSlice

open ScalarModel Boson Boson.Removal QG.Scalar.Fields
open private firstLeg_mem_bound spinTriple_reparam tensor_mem from QG.Boson.PlaneSquare
open private firstLeg_dilatedShell_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickPairDilation
open private integral_firstLeg from QG.Boson.Removal.Spin
open private cutoff_weight_permute from QG.Scalar.Fields.Returns.Closing.RareReturnSupportedShear
open AxialWickParity (scalarMixedDensity scalar_mixed_coefficient)
open private whiteCutCLM whiteCut_real from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteBandCuts
open private frame_normAmp from QG.Boson.SpinForm
open private signFrame_of_tensor signFrame_of_scalar sign_cubic from QG.Scalar.BlackHoles.Binding.Receipts.AxialWickParity

set_option maxHeartbeats 700000

/-- On the momentum plane, TT transversality removes the unmarked scalar
momentum in the mixed numerator. Here `t` is the tensor momentum and
`k` is the marked scalar momentum. -/
theorem mixed_screened_numerator (t k : Space3) (v : Fibre) (hv : Screen t v) :
    (∑ i, ∑ j, v (tt i j) * (k i * (-t-k) j : ℝ)) =
      -(∑ i, ∑ j, v (tt i j) * (k i * k j : ℝ)) := by
  have hz (i : Axis) : (∑ j, v (tt i j) * (k i * t j : ℝ)) = 0 := by
    have h : (∑ j, v (tt i j) * (t j : ℂ)) = 0 := by
      calc
        _ = ∑ j, (t j : ℂ) * v (tt j i) := by
          exact Finset.sum_congr rfl fun j _ => by rw [hv.1 i j, mul_comm]
        _ = 0 := hv.2.2 i
    calc
      _ = (k i : ℂ) * ∑ j, v (tt i j) * (t j : ℂ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by push_cast; ring
      _ = 0 := by rw [h, mul_zero]
  have hterm (i j : Axis) :
      v (tt i j) * (k i * (-t-k) j : ℝ) =
        -(v (tt i j) * (k i * t j : ℝ)) - v (tt i j) * (k i * k j : ℝ) := by
    simp only [PiLp.sub_apply, PiLp.neg_apply, Complex.ofReal_sub, Complex.ofReal_neg,
      Complex.ofReal_mul]
    ring
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib, hz, neg_zero, zero_sub]

/-- The whitened mixed coefficient without its fixed physical normalization
or cut. Its numerator is the marked momentum in both slots. -/
def screenedRatio (k l : Space3) (i j : Axis) : ℝ :=
  -(k i * k j) /
    (Real.sqrt (‖k‖ * ‖l‖ * ‖-k-l‖) * (‖k‖ + ‖l‖ + ‖-k-l‖))

private theorem third_norm_lower (k l : Space3) : ‖l‖ - ‖k‖ ≤ ‖-k-l‖ := by
  have h := norm_add_le (-k-l) k
  rw [show -k-l+k = -l by abel, norm_neg] at h
  linarith

private theorem third_norm_lower' (k l : Space3) : ‖k‖ - ‖l‖ ≤ ‖-k-l‖ := by
  rw [show -k-l = -l-k by abel]
  exact third_norm_lower l k

private theorem screenedRatio_sq (k l : Space3) (i j : Axis) :
    screenedRatio k l i j ^ 2 =
      (k i * k j)^2 / (‖k‖ * ‖l‖ * ‖-k-l‖ * (‖k‖ + ‖l‖ + ‖-k-l‖)^2) := by
  unfold screenedRatio
  simp only [div_pow, neg_sq, mul_pow, Real.sq_sqrt (show 0 ≤ ‖k‖ * ‖l‖ * ‖-k-l‖ by positivity)]

private theorem numerator_sq_le {M : ℝ} {k : Space3} (hk : ‖k‖ ≤ M) (i j : Axis) :
    (k i * k j)^2 ≤ M^4 := by
  have h (a : Axis) : |k a| ≤ M := (PiLp.norm_apply_le k a).trans hk
  calc
    _ = (|k i| * |k j|)^2 := by rw [← abs_mul, sq_abs]
    _ ≤ (M * M)^2 := pow_le_pow_left₀ (by positivity)
      (mul_le_mul (h i) (h j) (abs_nonneg _) ((abs_nonneg _).trans (h i))) _
    _ = _ := by ring

/-- For a fixed marked band, both unmarked legs are comparable on the high
tail. The squared mixed density is bounded by a constant times `|l|⁻⁴`. -/
theorem screenedRatio_high {δ M q : ℝ} {k l : Space3} (hδ : 0 < δ)
    (hk₀ : δ ≤ ‖k‖) (hk₁ : ‖k‖ ≤ M) (hq : 2 * M ≤ q) (hl : q < ‖l‖)
    (i j : Axis) :
    screenedRatio k l i j ^ 2 ≤ (2 * M^4 / δ) * (‖l‖^4)⁻¹ := by
  have hl₀ : 0 < ‖l‖ := by linarith
  have ht : ‖l‖ / 2 ≤ ‖-k-l‖ := by linarith [third_norm_lower k l]
  have hS : ‖l‖ ≤ ‖k‖ + ‖l‖ + ‖-k-l‖ := by linarith [norm_nonneg k, norm_nonneg (-k-l)]
  have hd : δ * ‖l‖^4 / 2 ≤ ‖k‖ * ‖l‖ * ‖-k-l‖ * (‖k‖ + ‖l‖ + ‖-k-l‖)^2 := by
    calc
      _ = δ * ‖l‖ * (‖l‖ / 2) * ‖l‖^2 := by ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_right hk₀ hl₀.le) ht (by positivity) (by positivity))
        (pow_le_pow_left₀ hl₀.le hS 2) (by positivity) (by positivity)
  rw [screenedRatio_sq]
  refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hd).trans ?_
  refine (div_le_div_of_nonneg_right (numerator_sq_le hk₁ i j) (by positivity)).trans_eq ?_
  field_simp [hδ.ne', hl₀.ne']

/-- The other unmarked momentum stays separated from zero on the low tail.
The squared mixed density is bounded by a constant times `|l|⁻¹`. -/
theorem screenedRatio_low {δ M q : ℝ} {k l : Space3} (hδ : 0 < δ)
    (hk₀ : δ ≤ ‖k‖) (hk₁ : ‖k‖ ≤ M) (hq : 2 / q ≤ δ)
    (hl : ‖l‖ < q⁻¹) (i j : Axis) :
    screenedRatio k l i j ^ 2 ≤ (2 * M^4 / δ^4) * ‖l‖⁻¹ := by
  by_cases hzero : l = 0
  · simp [hzero, screenedRatio]
  have hl₀ : 0 < ‖l‖ := norm_pos_iff.mpr hzero
  have ht : δ / 2 ≤ ‖-k-l‖ := by
    rw [div_eq_mul_inv] at hq
    linarith [third_norm_lower' k l]
  have hS : δ ≤ ‖k‖ + ‖l‖ + ‖-k-l‖ := by linarith [norm_nonneg l, norm_nonneg (-k-l)]
  have hd : δ^4 * ‖l‖ / 2 ≤ ‖k‖ * ‖l‖ * ‖-k-l‖ * (‖k‖ + ‖l‖ + ‖-k-l‖)^2 := by
    calc
      _ = δ * ‖l‖ * (δ / 2) * δ^2 := by ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_right hk₀ hl₀.le) ht (by positivity) (by positivity))
        (pow_le_pow_left₀ hδ.le hS 2) (by positivity) (by positivity)
  rw [screenedRatio_sq]
  refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hd).trans ?_
  refine (div_le_div_of_nonneg_right (numerator_sq_le hk₁ i j) (by positivity)).trans_eq ?_
  field_simp [hδ.ne', hl₀.ne']

private theorem radial_mass (s : Set ℝ) (hs : MeasurableSet s) (hs₀ : s ⊆ Ioi (0 : ℝ))
    (g : ℝ → ℝ) (hg : IntegrableOn (fun r => r^2 * g r) s) :
    Integrable (fun l : Space3 => s.indicator g ‖l‖) ∧
      (∫ l : Space3, s.indicator g ‖l‖) = (4 * Real.pi) * ∫ r in s, r^2 * g r := by
  have hDim : Module.finrank ℝ Space3 = 3 := by simp [Space3]
  have hDensity : (fun r : ℝ => r^2 * s.indicator g r) = s.indicator (fun r => r^2 * g r) := by
    funext r
    by_cases hr : r ∈ s <;> simp [hr]
  have hRestrict : ((volume : Measure ℝ).restrict (Ioi 0)).restrict s = volume.restrict s :=
    Measure.restrict_restrict_of_subset hs₀
  have hI : IntegrableOn (fun r : ℝ => r^2 * s.indicator g r) (Ioi 0) := by
    rw [hDensity, IntegrableOn, integrable_indicator_iff hs, IntegrableOn, hRestrict]
    exact hg
  have hUnit : (volume : Measure Space3).real (Metric.ball 0 1) = 4 * Real.pi / 3 := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three]
    norm_num [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring
  refine ⟨(integrable_fun_norm_addHaar (volume : Measure Space3)).mpr (by
    simpa only [hDim, Nat.reduceSub, smul_eq_mul] using hI), ?_⟩
  rw [integral_fun_norm_addHaar (volume : Measure Space3) (s.indicator g), hDim]
  simp only [Nat.reduceSub, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, hDensity,
    integral_indicator hs, hRestrict, hUnit]
  ring

/-- Exact squared high-tail mass with the three-dimensional Lebesgue
Jacobian. -/
theorem high_tail_mass {q : ℝ} (hq : 0 < q) :
    Integrable (fun l : Space3 => (Ioi q).indicator (fun r : ℝ => (r^4)⁻¹) ‖l‖) ∧
      (∫ l : Space3, (Ioi q).indicator (fun r : ℝ => (r^4)⁻¹) ‖l‖) = (4 * Real.pi) / q := by
  have h (r : ℝ) (hr : r ∈ Ioi q) : r^2 * (r^4)⁻¹ = r ^ (-2 : ℝ) := by
    have hp := hq.trans hr
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]
    field_simp [hp.ne']
  have hi : IntegrableOn (fun r : ℝ => r^2 * (r^4)⁻¹) (Ioi q) :=
    (integrableOn_congr_fun h measurableSet_Ioi).mpr (integrableOn_Ioi_rpow_of_lt (by norm_num) hq)
  obtain ⟨hI, he⟩ := radial_mass (Ioi q) measurableSet_Ioi (Ioi_subset_Ioi hq.le) _ hi
  refine ⟨hI, ?_⟩
  rw [he, setIntegral_congr_fun measurableSet_Ioi h, integral_Ioi_rpow_of_lt (by norm_num) hq]
  norm_num [Real.rpow_neg_one, div_eq_mul_inv]

/-- Exact squared low-tail mass, including the radial Jacobian at the
integrable singularity. -/
theorem low_tail_mass {q : ℝ} (hq : 0 < q) :
    Integrable (fun l : Space3 => (Ioo 0 q⁻¹).indicator (fun r : ℝ => r⁻¹) ‖l‖) ∧
      (∫ l : Space3, (Ioo 0 q⁻¹).indicator (fun r : ℝ => r⁻¹) ‖l‖) =
        (4 * Real.pi) * (q⁻¹)^2 / 2 := by
  have h (r : ℝ) (hr : r ∈ Ioo 0 q⁻¹) : r^2 * r⁻¹ = r := by field_simp [hr.1.ne']
  have hi : IntegrableOn (fun r : ℝ => r^2 * r⁻¹) (Ioo 0 q⁻¹) := by
    rw [integrableOn_congr_fun h measurableSet_Ioo]
    exact (continuous_id.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  obtain ⟨hI, he⟩ := radial_mass (Ioo 0 q⁻¹) measurableSet_Ioo (fun _ h => h.1) _ hi
  refine ⟨hI, ?_⟩
  rw [he, setIntegral_congr_fun measurableSet_Ioo h, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (inv_nonneg.mpr hq.le), integral_id]
  ring

/-- The high and low parts of the outgoing mask, restricted to the selected
enlarged annulus. -/
def outsideBand (O : Set Space3) (q : ℝ) : Set Space3 :=
  {l ∈ O | ‖l‖ < q⁻¹ ∨ q < ‖l‖}

private theorem outsideBand_measurable {O : Set Space3} (hO : MeasurableSet O) (q : ℝ) :
    MeasurableSet (outsideBand O q) :=
  hO.inter ((measurableSet_lt measurable_norm measurable_const).union
    (measurableSet_lt measurable_const measurable_norm))

private def highSq (q : ℝ) (l : Space3) : ℝ :=
  (Ioi q).indicator (fun r : ℝ => (r^4)⁻¹) ‖l‖

private def lowSq (q : ℝ) (l : Space3) : ℝ :=
  (Ioo 0 q⁻¹).indicator (fun r : ℝ => r⁻¹) ‖l‖

private def envelopeSq (δ M q : ℝ) (l : Space3) : ℝ :=
  (2 * M^4 / δ) * highSq q l + (2 * M^4 / δ^4) * lowSq q l

private theorem envelopeSq_nonneg {δ : ℝ} (hδ : 0 < δ) (M q : ℝ) (l : Space3) :
    0 ≤ envelopeSq δ M q l := by
  unfold envelopeSq
  exact add_nonneg
    (mul_nonneg (by positivity) (indicator_nonneg (fun r _ => inv_nonneg.mpr (by positivity)) _))
    (mul_nonneg (by positivity) (indicator_nonneg (fun _ hr => inv_nonneg.mpr hr.1.le) _))

private theorem envelopeSq_integral {δ M q : ℝ} (hδ : 0 < δ) (hq : 1 ≤ q) :
    Integrable (envelopeSq δ M q) ∧
      (∫ l, envelopeSq δ M q l) ≤
        ((2 * M^4 / δ) * (4 * Real.pi) + (2 * M^4 / δ^4) * (4 * Real.pi) / 2) / q := by
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  obtain ⟨hH, hHe⟩ := high_tail_mass hq₀
  obtain ⟨hL, hLe⟩ := low_tail_mass hq₀
  change Integrable (highSq q) at hH
  change Integrable (lowSq q) at hL
  have hH' := hH.const_mul (2 * M^4 / δ)
  have hL' := hL.const_mul (2 * M^4 / δ^4)
  refine ⟨hH'.add hL', ?_⟩
  change (∫ l, (2 * M^4 / δ) * highSq q l + (2 * M^4 / δ^4) * lowSq q l) ≤ _
  rw [integral_add hH' hL']
  simp only [integral_const_mul]
  change (2 * M^4 / δ) * (∫ l, highSq q l) + (2 * M^4 / δ^4) * (∫ l, lowSq q l) ≤ _
  rw [show (∫ l, highSq q l) = _ from hHe, show (∫ l, lowSq q l) = _ from hLe]
  have hqinv₀ : 0 ≤ q⁻¹ := inv_nonneg.mpr hq₀.le
  have hqinv₁ : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq
  have hqinv₂ : (q⁻¹)^2 ≤ q⁻¹ := by
    rw [pow_two]
    exact mul_le_of_le_one_right hqinv₀ hqinv₁
  refine (add_le_add_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hqinv₂ (by positivity : 0 ≤ 4 * Real.pi))
      (by norm_num : 0 ≤ (2 : ℝ))) (by positivity : 0 ≤ 2 * M^4 / δ^4)) _).trans_eq ?_
  ring

private def mixedNormalization (c : Constants) : ℝ :=
  c.kappa * (2 * Real.pi) ^ (-3/2 : ℝ) * Real.sqrt (c.hbar / 2)^3 / 2

/-- The screened ordered mixed coefficient with the original dyadic cutoff
evaluated at the lab momenta. Slot 0 is the marked scalar, slot 1 is
the exterior momentum, and the third momentum on the plane is their
negative sum. The unmarked scalar and TT labels may occupy either order. -/
def orderedMixedExterior (c : Constants) (cut : ShearCut) (L δ M q : ℝ) (O : Set Space3)
    (i j : Axis) (k : Shell 3) : ℂ :=
  if (δ ≤ ‖k 0‖ ∧ ‖k 0‖ ≤ M) ∧ k 1 ∈ outsideBand O q then
    (mixedNormalization c / L * cut.weight (fun a => L⁻¹ • k a) *
      screenedRatio (k 0) (k 1) i j : ℝ)
  else 0

private theorem screenedRatio_measurable (i j : Axis) :
    Measurable (fun p : Space3 × Space3 => screenedRatio p.1 p.2 i j) := by
  unfold screenedRatio
  fun_prop

private theorem orderedMixedExterior_measurable (c : Constants) (cut : ShearCut)
    (L δ M q : ℝ) {O : Set Space3} (hO : MeasurableSet O) (i j : Axis) :
    Measurable (orderedMixedExterior c cut L δ M q O i j) := by
  unfold orderedMixedExterior
  apply Measurable.ite
  · exact ((measurableSet_le measurable_const (measurable_pi_apply 0).norm).inter
      (measurableSet_le (measurable_pi_apply 0).norm measurable_const)).inter
      ((outsideBand_measurable hO q).preimage (measurable_pi_apply 1))
  · have hCut : Measurable (fun k : Shell 3 => cut.weight (fun a => L⁻¹ • k a)) :=
      (measurable_weight cut).comp (measurable_pi_iff.mpr fun a => by fun_prop)
    exact ((measurable_const.mul hCut).mul
      ((screenedRatio_measurable i j).comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)))).complex_ofReal
  · exact measurable_const

private theorem orderedMixedExterior_le (c : Constants) (cut : ShearCut) {L δ M q : ℝ}
    (hδ : 0 < δ) (hH : 2 * M ≤ q) (hL : 2 / q ≤ δ) (O : Set Space3) (i j : Axis)
    (k : Shell 3) :
    ‖orderedMixedExterior c cut L δ M q O i j k‖ ≤
      |mixedNormalization c / L| * Real.sqrt (envelopeSq δ M q (k 1)) := by
  by_cases hk : (δ ≤ ‖k 0‖ ∧ ‖k 0‖ ≤ M) ∧ k 1 ∈ outsideBand O q
  · rw [orderedMixedExterior, ite_eq_left hk, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (weight_bounds cut _).1]
    have h : screenedRatio (k 0) (k 1) i j ^ 2 ≤ envelopeSq δ M q (k 1) := by
      obtain hlo | hhi := hk.2.2
      · by_cases hz : k 1 = 0
        · simpa [hz, screenedRatio] using envelopeSq_nonneg hδ M q (0 : Space3)
        have hl : ‖k 1‖ ∈ Ioo 0 q⁻¹ := ⟨norm_pos_iff.mpr hz, hlo⟩
        refine (screenedRatio_low hδ hk.1.1 hk.1.2 hL hlo i j).trans ?_
        simp only [envelopeSq, lowSq, indicator_of_mem hl]
        exact le_add_of_nonneg_left (mul_nonneg (by positivity)
          (indicator_nonneg (fun r _ => inv_nonneg.mpr (by positivity)) _))
      · have hh : ‖k 1‖ ∈ Ioi q := hhi
        refine (screenedRatio_high hδ hk.1.1 hk.1.2 hH hhi i j).trans ?_
        simp only [envelopeSq, highSq, indicator_of_mem hh]
        exact le_add_of_nonneg_right (mul_nonneg (by positivity)
          (indicator_nonneg (fun _ hr => inv_nonneg.mpr hr.1.le) _))
    have ha := Real.sqrt_le_sqrt h
    rw [Real.sqrt_sq_eq_abs] at ha
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (weight_bounds cut _).2)
      (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
  · rw [orderedMixedExterior, ite_eq_right hk, norm_zero]
    positivity

/-- The actual ordered screened mixed coefficient, contracted against a
scalar amplitude, has the squared Lebesgue slice cost `C / (q * L²)`.
The fixed band has endpoints `δ, M`. The collar requires
`q ≥ 2M` and `2/q ≤ δ`. -/
theorem orderedMixedExterior_firstLeg {δ M : ℝ} (hδ : 0 < δ) (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (cut : ShearCut) {L q : ℝ}, 0 < L → 1 ≤ q → 2 * M ≤ q → 2 / q ≤ δ →
      ∀ (O : Set Space3), MeasurableSet O → ∀ (i j : Axis) (f : Amp), Amplitude f →
      let K := firstLeg sc (orderedMixedExterior c cut L δ M q O i j) f
      MemLp K 2 volume ∧ (∫ p, ‖K p‖^2) ≤ C / (q * L^2) * normAmp f^2 := by
  let B := (2 * M^4 / δ) * (4 * Real.pi) + (2 * M^4 / δ^4) * (4 * Real.pi) / 2
  refine ⟨(mixedNormalization c)^2 * B, by dsimp [B]; positivity, ?_⟩
  intro cut L q hL hq hHi hLo O hO i j f hf
  let E (l : Space3) := |mixedNormalization c / L| * Real.sqrt (envelopeSq δ M q l)
  obtain ⟨hI, hMass⟩ := envelopeSq_integral (M := M) hδ hq
  have hsq (l : Space3) : E l ^ 2 = (mixedNormalization c / L)^2 * envelopeSq δ M q l := by
    rw [show E l = _ from rfl, mul_pow, sq_abs, Real.sq_sqrt (envelopeSq_nonneg hδ M q l)]
  have hMem : MemLp E 2 volume := by
    have hm : AEStronglyMeasurable E volume := (Real.continuous_sqrt.comp_aestronglyMeasurable hI.aestronglyMeasurable).const_mul _
    rw [memLp_two_iff_integrable_sq_norm hm]
    have hEn (l : Space3) : 0 ≤ E l := by dsimp [E]; positivity
    simpa only [Real.norm_of_nonneg (hEn _), hsq] using hI.const_mul ((mixedNormalization c / L)^2)
  have hEb : (∫ l, E l^2) ≤ (mixedNormalization c)^2 * B / (q * L^2) := by
    simp_rw [hsq, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hMass (sq_nonneg _)).trans_eq (by dsimp [B]; ring)
  have h := firstLeg_mem_bound sc (orderedMixedExterior_measurable c cut L δ M q hO i j)
    hMem (orderedMixedExterior_le c cut hδ hHi hLo O i j) hf
  refine ⟨h.1, h.2.trans ?_⟩
  exact mul_le_mul hEb (component_sq_le sc hf) (integral_nonneg fun _ => sq_nonneg _)
    (by dsimp [B]; positivity)

private theorem screenedRatio_smul {r : ℝ} (hr : 0 < r) (k l : Space3) (i j : Axis) :
    screenedRatio (r • k) (r • l) i j = (Real.sqrt r)⁻¹ * screenedRatio k l i j := by
  have hm : -(r • k) - r • l = r • (-k-l) := by rw [smul_sub, smul_neg]
  have hn (v : Space3) : ‖r • v‖ = r * ‖v‖ := norm_smul_of_nonneg hr.le _
  have hroot : Real.sqrt (r^3 * (‖k‖ * ‖l‖ * ‖-k-l‖)) =
      r * Real.sqrt r * Real.sqrt (‖k‖ * ‖l‖ * ‖-k-l‖) := by
    rw [show r^3 = r^2 * r by ring, Real.sqrt_mul (by positivity : 0 ≤ r^2 * r),
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  unfold screenedRatio
  rw [hm, hn, hn, hn, PiLp.smul_apply, PiLp.smul_apply]
  rw [show r * ‖k‖ * (r * ‖l‖) * (r * ‖-k-l‖) =
    r^3 * (‖k‖ * ‖l‖ * ‖-k-l‖) by ring, hroot]
  change -(r * k i * (r * k j)) /
      (r * Real.sqrt r * Real.sqrt (‖k‖ * ‖l‖ * ‖-k-l‖) *
        (r * ‖k‖ + r * ‖l‖ + r * ‖-k-l‖)) = _
  rw [show -(r * k i * (r * k j)) = r^2 * (-(k i * k j)) by ring,
    show r * Real.sqrt r * Real.sqrt (‖k‖ * ‖l‖ * ‖-k-l‖) *
      (r * ‖k‖ + r * ‖l‖ + r * ‖-k-l‖) =
      r^2 * (Real.sqrt r * (Real.sqrt (‖k‖ * ‖l‖ * ‖-k-l‖) * (‖k‖ + ‖l‖ + ‖-k-l‖))) by ring,
    mul_div_mul_left _ _ (pow_ne_zero _ hr.ne'), div_eq_mul_inv, mul_inv, div_eq_mul_inv]
  ring

private theorem mixed_whitening_factor (c : Constants) {x y z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) :
    c.kappa * (2 * Real.pi)^(-3/2 : ℝ) *
      (Real.sqrt (c.hbar * x / 2) * Real.sqrt (c.hbar * y / 2) * Real.sqrt (c.hbar * z / 2)) /
      (2 * (x*y*z)) = mixedNormalization c / Real.sqrt (x*y*z) := by
  have hprod : 0 < x*y*z := by positivity
  have hbar : 0 < c.hbar / 2 := half_pos c.quantum
  have h (a : ℝ) : Real.sqrt (c.hbar*a/2) = Real.sqrt (c.hbar/2) * Real.sqrt a := by
    rw [show c.hbar*a/2 = (c.hbar/2)*a by ring, Real.sqrt_mul hbar.le]
  simp_rw [h]
  rw [Real.sqrt_mul (show 0 ≤ x*y by positivity), Real.sqrt_mul hx.le]
  unfold mixedNormalization
  have hs : Real.sqrt x * Real.sqrt y * Real.sqrt z ≠ 0 := by positivity
  field_simp [hprod.ne', hx.ne', hy.ne', hz.ne', hs]
  rw [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le, Real.sq_sqrt hz.le]

/-- Exact homogeneity of the screened scalar mixed coefficient under the
same white dilation as the receipt tensor. -/
theorem orderedMixed_dilation (c : Constants) {L : ℝ} (hL : 0 < L) (k l : Space3) (i j : Axis) :
    L^(-3/2 : ℝ) * (mixedNormalization c * screenedRatio (L⁻¹ • k) (L⁻¹ • l) i j) =
      mixedNormalization c / L * screenedRatio k l i j := by
  rw [screenedRatio_smul (inv_pos.mpr hL), Real.sqrt_eq_rpow, Real.inv_rpow hL.le, inv_inv]
  calc
    _ = mixedNormalization c * (L^(-3/2 : ℝ) * L^(1/2 : ℝ)) * screenedRatio k l i j := by ring
    _ = _ := by
      rw [← Real.rpow_add hL, show -3/2 + 1/2 = (-1 : ℝ) by norm_num,
        Real.rpow_neg_one, div_eq_mul_inv]

/-- One of the two scalar placements in the literal mixed density. The
placement order on the plane is tensor, marked scalar, other scalar. -/
def rawMixedPlacement (c : Constants) (cut : ShearCut) (e d s : Amp) (p : MomentumPair) : ℂ :=
  let k := planeTriple p
  (cut.weight k : ℂ) * ((c.kappa : ℂ) * ((2 * Real.pi) ^ (-3/2 : ℝ) : ℝ) *
    (((∑ i, ∑ j, e (k 0) (tt i j) * (k 1 i * k 2 j : ℝ)) *
      (d (k 1) sc * s (k 2) sc)) / (2 * (∏ j, ‖k j‖ : ℝ))) / (∑ j, ‖k j‖ : ℝ))

/-- The existing formula for the installed scalar-mixed shear is the sum
of the two ordered placements used for the exterior estimate. -/
theorem scalarMixedDensity_eq_two_placements (c : Constants) (cut : ShearCut) (e d s : Amp)
    (p : MomentumPair) :
    scalarMixedDensity c cut e d s p =
      rawMixedPlacement c cut e d s p + rawMixedPlacement c cut e s d p := by
  unfold scalarMixedDensity rawMixedPlacement
  ring

/-- Exact screened form of one ordered placement in the actual cut density,
before the comoving dilation and the exterior indicator are inserted. -/
theorem white_mixedPlacement_screened (c : Constants) (cut : ShearCut) (e d s : Amp)
    (t k : Space3) (he : Screen t (e t)) :
    let l := -t-k
    rawMixedPlacement c cut (white c.hbar e) (white c.hbar d) (white c.hbar s) (t,k) =
      ∑ i, ∑ j, ((mixedNormalization c * cut.weight (planeTriple (t,k)) *
        screenedRatio k l i j : ℝ) : ℂ) * e t (tt i j) * d k sc * s l sc := by
  let l := -t-k
  let w := cut.weight (planeTriple (t,k))
  let N := ∑ i, ∑ j, e t (tt i j) * (k i * k j : ℝ)
  let a (r : Space3) := Real.sqrt (c.hbar * ‖r‖ / 2)
  let p := c.kappa * (2 * Real.pi)^(-3/2 : ℝ)
  let S := ‖t‖ + ‖k‖ + ‖l‖
  let P := ‖t‖ * ‖k‖ * ‖l‖
  have ht : -k-l = t := by dsimp [l]; abel
  have hN : (∑ i, ∑ j, white c.hbar e t (tt i j) * (k i * l j : ℝ)) = -((a t : ℂ) * N) := by
    calc
      _ = (a t : ℂ) * ∑ i, ∑ j, e t (tt i j) * (k i * l j : ℝ) := by
        simp only [white, a, Finset.mul_sum, mul_assoc]
      _ = _ := by rw [show (∑ i, ∑ j, e t (tt i j) * (k i * l j : ℝ)) = -N from
        mixed_screened_numerator t k (e t) he, mul_neg]
  have hP : Real.sqrt (‖k‖ * ‖l‖ * ‖-k-l‖) = Real.sqrt P := by rw [ht]; congr 1; dsimp [P]; ring
  have hS : ‖k‖ + ‖l‖ + ‖-k-l‖ = S := by rw [ht]; dsimp [S]; ring
  unfold rawMixedPlacement
  dsimp only
  rw [show (∏ j, ‖planeTriple (t,k) j‖) = P by rw [Fin.prod_univ_three]; rfl,
    show (∑ j, ‖planeTriple (t,k) j‖) = S by rw [Fin.sum_univ_three]; rfl]
  change (w : ℂ) * ((c.kappa : ℂ) * ((2 * Real.pi)^(-3/2 : ℝ) : ℝ) *
    ((∑ i, ∑ j, white c.hbar e t (tt i j) * (k i * l j : ℝ)) *
      (white c.hbar d k sc * white c.hbar s l sc) / (2 * (P : ℂ))) / S) =
    ∑ i, ∑ j, (↑(mixedNormalization c * w * screenedRatio k l i j) : ℂ) *
      e t (tt i j) * d k sc * s l sc
  by_cases hw : w = 0
  · simp [hw]
  have hall := (weight_small cut (planeTriple (t,k)) hw).2
  have ht₀ : 0 < ‖t‖ := norm_pos_iff.mpr (hall 0)
  have hk₀ : 0 < ‖k‖ := norm_pos_iff.mpr (hall 1)
  have hl₀ : 0 < ‖l‖ := norm_pos_iff.mpr (hall 2)
  have hCoeff : p * (a t * a k * a l) / (2 * P) = mixedNormalization c / Real.sqrt P :=
    mixed_whitening_factor c ht₀ hk₀ hl₀
  rw [hN]
  change (w : ℂ) * ((c.kappa : ℂ) * ((2 * Real.pi)^(-3/2 : ℝ) : ℝ) *
    (-((a t : ℂ) * N) * (((a k : ℂ) * d k sc) * ((a l : ℂ) * s l sc)) /
      (2 * (P : ℂ))) / S) = _
  calc
    _ = (w : ℂ) * (↑(p * (a t * a k * a l) / (2 * P)) : ℂ) / S * (-N) * d k sc * s l sc := by
      simp only [p, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
    _ = _ := by
      rw [hCoeff]
      simp only [N, screenedRatio, hP, hS, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg]
      simp only [mul_neg, neg_mul, ← Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The fixed-band collar is eventually automatic whenever the exterior threshold diverges.
Volume V chooses `q = w(R)^12` after fixing the list. -/
theorem exterior_collar_eventually {q : ℝ → ℝ} (hq : Tendsto q atTop atTop) {δ M : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ R in atTop, 1 ≤ q R ∧ 2 * M ≤ q R ∧ 2 / q R ≤ δ := by
  filter_upwards [(tendsto_atTop.1 hq) (max 1 (max (2 * M) (2 / δ)))] with R hR
  have hq₁ : 1 ≤ q R := (le_max_left _ _).trans hR
  have hq₀ : 0 < q R := zero_lt_one.trans_le hq₁
  have hLo := (le_max_right (2*M) (2/δ)).trans ((le_max_right 1 _).trans hR)
  exact ⟨hq₁, (le_max_left (2*M) (2/δ)).trans ((le_max_right 1 _).trans hR),
    (div_le_iff₀ hq₀).mpr (by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hLo)⟩

/-- The two placements of the unmarked spin labels in the exterior slice.
The first unmarked slot is always the masked one. -/
def exteriorSpin (a : Bool × Axis × Axis) : Component × Component :=
  if a.1 then (tt a.2.1 a.2.2, sc) else (sc, tt a.2.1 a.2.2)

/-- Oscillator coefficient of the screened exterior slice on two retained
white inputs. The physical mixed cubic uses the fixed polarization factor
handled in its mixed-density identity. -/
def exteriorSlice (c : Constants) (cut : ShearCut) (L δ M q : ℝ) (O : Set Space3)
    (f u v : Amp) : ℝ :=
  (∑ a : Bool × Axis × Axis, ∫ p,
    spinTriple sc (exteriorSpin a).1 (exteriorSpin a).2
      (orderedMixedExterior c cut L δ M q O a.2.1 a.2.2) f u v p).re

/-- Summing both spin placements gives the square-summable exterior
coefficient array, directly in any given white basis. -/
theorem exteriorSlice_square {δ M : ℝ} (hδ : 0 < δ) (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (cut : ShearCut) {L q : ℝ}, 0 < L → 1 ≤ q → 2 * M ≤ q → 2 / q ≤ δ →
      ∀ (O : Set Space3), MeasurableSet O → ∀ (f : Amp), Amplitude f → ∀ (b : WhiteBasis),
      let F (ij : ℕ × ℕ) := exteriorSlice c cut L δ M q O f (Boson.frame b ij.1) (Boson.frame b ij.2) ^ 2
      Summable F ∧ (∑' ij, F ij) ≤ C / (q * L^2) * normAmp f^2 := by
  obtain ⟨C, hC, hBound⟩ := orderedMixedExterior_firstLeg (M := M) hδ c
  let N : ℝ := Fintype.card (Bool × Axis × Axis)
  refine ⟨N^2 * C, by positivity, ?_⟩
  intro cut L q hL hq hHi hLo O hO f hf b
  let F (ij : ℕ × ℕ) := exteriorSlice c cut L δ M q O f (Boson.frame b ij.1) (Boson.frame b ij.2) ^ 2
  let T (a : Bool × Axis × Axis) (ij : ℕ × ℕ) := ∫ p,
    spinTriple sc (exteriorSpin a).1 (exteriorSpin a).2
      (orderedMixedExterior c cut L δ M q O a.2.1 a.2.2) f (Boson.frame b ij.1) (Boson.frame b ij.2) p
  let B := C / (q * L^2) * normAmp f^2
  have hT (a : Bool × Axis × Axis) :
      Summable (fun ij => ‖T a ij‖^2) ∧ (∑' ij, ‖T a ij‖^2) ≤ B := by
    obtain ⟨hm, hM⟩ := hBound cut hL hq hHi hLo O hO a.2.1 a.2.2 f hf
    obtain ⟨hs, hS⟩ := spinTriple_hs_of_firstLeg sc (exteriorSpin a).1 (exteriorSpin a).2
      (frame_real b) hm
    exact ⟨hs, hS.trans hM⟩
  have hLe (ij : ℕ × ℕ) : F ij ≤ N * ∑ a, ‖T a ij‖^2 := by
    have hn : |(∑ a, T a ij).re| ≤ ∑ a, ‖T a ij‖ :=
      (Complex.abs_re_le_norm _).trans (norm_sum_le _ _)
    calc
      _ ≤ (∑ a, ‖T a ij‖)^2 := by
        simpa only [F, exteriorSlice, T, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hn 2
      _ ≤ _ := by
        simpa [N] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun _ : Bool × Axis × Axis => (1 : ℝ)) (fun a => ‖T a ij‖)
  have hs : Summable (fun ij => N * ∑ a, ‖T a ij‖^2) :=
    (summable_sum fun a _ => (hT a).1).mul_left N
  have hF : Summable F := hs.of_nonneg_of_le (fun ij => sq_nonneg _) hLe
  refine ⟨hF, (hF.tsum_le_tsum hLe hs).trans ?_⟩
  rw [tsum_mul_left, Summable.tsum_finsetSum]
  · have hsum : (∑ a, ∑' ij, ‖T a ij‖^2) ≤ ∑ _ : Bool × Axis × Axis, B :=
      Finset.sum_le_sum fun a _ => (hT a).2
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by simp [N, B]; ring)
  · exact fun a _ => (hT a).1

/-- The same ordered coefficient in lab coordinates, with both support
tests made at their comoving momenta. -/
def labMixedExterior (c : Constants) (cut : ShearCut) (L δ M q : ℝ) (O : Set Space3)
    (i j : Axis) (k : Shell 3) : ℂ :=
  if (δ ≤ ‖L • k 0‖ ∧ ‖L • k 0‖ ≤ M) ∧ L • k 1 ∈ outsideBand O q then
    (mixedNormalization c * cut.weight k * screenedRatio (k 0) (k 1) i j : ℝ)
  else 0

/-- The exterior kernel is exactly the dilation of the ordered lab kernel. -/
theorem labMixedExterior_dilation (c : Constants) (cut : ShearCut) {L : ℝ} (hL : 0 < L)
    (δ M q : ℝ) (O : Set Space3) (i j : Axis) :
    rareReturn_dilatedShell L (labMixedExterior c cut L δ M q O i j) =
      orderedMixedExterior c cut L δ M q O i j := by
  funext k
  have hs (v : Space3) : L • (L⁻¹ • v) = v := by
    rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  unfold rareReturn_dilatedShell labMixedExterior orderedMixedExterior
  dsimp only
  simp only [hs]
  split
  · push_cast
    calc
      _ = ↑(L^(-3/2 : ℝ) * (mixedNormalization c * screenedRatio (L⁻¹ • k 0) (L⁻¹ • k 1) i j) *
        cut.weight (fun a => L⁻¹ • k a)) := by push_cast; ring
      _ = _ := by rw [orderedMixed_dilation c hL]; push_cast; ring
  · simp

private theorem screenedRatio_other (k l : Space3) (i j : Axis) :
    screenedRatio k (-k-l) i j = screenedRatio k l i j := by
  unfold screenedRatio
  rw [show -k - (-k-l) = l by abel]
  congr 1
  rw [show ‖k‖ * ‖-k-l‖ * ‖l‖ = ‖k‖ * ‖l‖ * ‖-k-l‖ by ring]
  ring_nf

/-- Read the momentum plane in tensor-first order from coordinates whose
first slot is marked and second slot is exterior. -/
def exteriorChart (tensorExterior : Bool) (p : MomentumPair) : MomentumPair :=
  if tensorExterior then (p.2, p.1) else (-p.1-p.2, p.1)

theorem exteriorChart_preserving (tensorExterior : Bool) :
    MeasurePreserving (exteriorChart tensorExterior) volume volume := by
  cases tensorExterior
  · exact plane_pair 2 0 (by decide)
  · exact plane_pair 1 0 (by decide)

private theorem exteriorChart_weight (cut : ShearCut) (tensorExterior : Bool) (p : MomentumPair) :
    cut.weight (planeTriple (exteriorChart tensorExterior p)) = cut.weight (planeTriple p) := by
  let σ : Equiv.Perm (Fin 3) := if tensorExterior then Equiv.swap 0 1
    else (Equiv.swap 0 2).trans (Equiv.swap 0 1)
  have h : planeTriple (exteriorChart tensorExterior p) = planeTriple p ∘ σ := by
    funext i
    cases tensorExterior <;> fin_cases i <;>
      simp [exteriorChart, planeTriple, σ, Equiv.swap_apply_def]
    all_goals abel
  rw [h, cutoff_weight_permute]

/-- Exact pointwise identification of the ordered, masked coefficient in
the chart in which the first momentum is marked and the second exterior.
The support hypotheses just record the amplitudes cut by those masks. -/
theorem rawMixedPlacement_exteriorChart (c : Constants) (cut : ShearCut) (L δ M q : ℝ)
    (O : Set Space3) (tag : Bool) (e d s : Amp) (p : MomentumPair)
    (he : Screen (exteriorChart tag p).1 (e (exteriorChart tag p).1))
    (hd : ¬(δ ≤ ‖L • p.1‖ ∧ ‖L • p.1‖ ≤ M) → d p.1 = 0)
    (hOut : L • p.2 ∉ outsideBand O q → (if tag then e else s) p.2 = 0) :
    rawMixedPlacement c cut (white c.hbar e) (white c.hbar d) (white c.hbar s) (exteriorChart tag p) =
      ∑ i, ∑ j, spinTriple sc (exteriorSpin (tag,i,j)).1 (exteriorSpin (tag,i,j)).2
        (labMixedExterior c cut L δ M q O i j) d (if tag then e else s)
        (if tag then s else e) p := by
  let t := (exteriorChart tag p).1
  have hChart : exteriorChart tag p = (t,p.1) := by cases tag <;> rfl
  have hRepr := white_mixedPlacement_screened c cut e d s t p.1 he
  rw [hChart, hRepr]
  rw [← hChart, exteriorChart_weight]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hLine (k : Shell 3) :
      labMixedExterior c cut L δ M q O i j k =
        if (δ ≤ ‖L • k 0‖ ∧ ‖L • k 0‖ ≤ M) ∧ L • k 1 ∈ outsideBand O q then
          ((mixedNormalization c * cut.weight k * screenedRatio (k 0) (k 1) i j : ℝ) : ℂ)
        else 0 := rfl
  have h0 : planeTriple p 0 = p.1 := rfl
  have h1 : planeTriple p 1 = p.2 := rfl
  rw [spinTriple, hLine, h0, h1]
  have hbnd : ¬(δ ≤ ‖L • p.1‖ ∧ ‖L • p.1‖ ≤ M) → (d p.1 sc : ℂ) = 0 :=
    fun h => congrFun (hd h) sc
  by_cases hb : δ ≤ ‖L • p.1‖ ∧ ‖L • p.1‖ ≤ M
  · by_cases ho : L • p.2 ∈ outsideBand O q
    · rw [ite_eq_left ⟨hb, ho⟩]
      cases tag
      · have ht : t = -p.1-p.2 := rfl
        rw [ht, show -(-p.1-p.2)-p.1 = p.2 by abel]
        simp only [exteriorSpin, Bool.false_eq_true, ite_false]
        ring
      · have ht : t = p.2 := rfl
        rw [ht, show -p.2-p.1 = -p.1-p.2 by abel, screenedRatio_other]
        simp only [exteriorSpin, ite_true]
        ring
    · rw [ite_eq_right (fun h => ho h.2), zero_mul, zero_mul, zero_mul]
      cases tag
      · have ht : t = -p.1-p.2 := rfl
        have hs : s p.2 sc = 0 := congrFun (hOut ho) sc
        rw [ht, show -(-p.1-p.2)-p.1 = p.2 by abel, hs, mul_zero]
      · have ht : t = p.2 := rfl
        have hz : e p.2 (tt i j) = 0 := congrFun (hOut ho) (tt i j)
        rw [ht, hz, mul_zero, zero_mul, zero_mul]
  · rw [ite_eq_right (fun h => hb h.1), hbnd hb]
    simp

private theorem rawMixedPlacement_flip (c : Constants) (cut : ShearCut) (e d s : Amp) (p : MomentumPair)
    (he : ∀ i j, e p.1 (tt i j) = e p.1 (tt j i)) :
    rawMixedPlacement c cut e d s (p.1, -p.1-p.2) = rawMixedPlacement c cut e s d p := by
  let k := planeTriple p
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hσ : planeTriple (p.1,-p.1-p.2) = k ∘ σ := by
    funext j
    fin_cases j
    · rfl
    · rfl
    · change -p.1 - (-p.1-p.2) = p.2
      abel
  have hsum :
      (∑ i, ∑ j, e p.1 (tt i j) * (k 2 i * k 1 j : ℝ)) =
        ∑ i, ∑ j, e p.1 (tt i j) * (k 1 i * k 2 j : ℝ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [he j i, mul_comm (k 2 j)]
  unfold rawMixedPlacement
  dsimp only
  rw [hσ, cutoff_weight_permute,
    show (∏ j, ‖(k ∘ σ) j‖) = ∏ j, ‖k j‖ from Equiv.prod_comp σ (fun j => ‖k j‖),
    show (∑ j, ‖(k ∘ σ) j‖) = ∑ j, ‖k j‖ from Equiv.sum_comp σ (fun j => ‖k j‖)]
  change (cut.weight k : ℂ) * ((c.kappa : ℂ) * ((2 * Real.pi)^(-3/2 : ℝ) : ℝ) *
    ((∑ i, ∑ j, e p.1 (tt i j) * (k 2 i * k 1 j : ℝ)) *
      (d (k 2) sc * s (k 1) sc) / (2 * (∏ j, ‖k j‖ : ℝ))) / (∑ j, ‖k j‖ : ℝ)) = _
  rw [hsum]
  simp only [mul_comm (d (k 2) sc)]
  rfl

/-- On a pair of scalar inputs the actual shear is one third of the
ordered mixed-density integral. The second scalar placement has the same
integral by a measure-preserving flip. -/
theorem installed_shear_ordered {c : Constants} (A : Shear c) (d e s : realFrameSpace)
    (hd : ScalarOnly (frameRep d)) (hs : ScalarOnly (frameRep s))
    (hi : Integrable (rawMixedPlacement c A.cut (white c.hbar (frameRep e))
      (white c.hbar (frameRep d)) (white c.hbar (frameRep s)))) :
    3 * A.A d e s = (∫ p, rawMixedPlacement c A.cut (white c.hbar (frameRep e))
      (white c.hbar (frameRep d)) (white c.hbar (frameRep s)) p).re := by
  let F := rawMixedPlacement c A.cut (white c.hbar (frameRep e)) (white c.hbar (frameRep d))
    (white c.hbar (frameRep s))
  let G := rawMixedPlacement c A.cut (white c.hbar (frameRep e)) (white c.hbar (frameRep s))
    (white c.hbar (frameRep d))
  let flip (p : MomentumPair) := (p.1,-p.1-p.2)
  have hflip : MeasurePreserving flip volume volume := plane_pair 0 2 (by decide)
  have hFG : F ∘ flip =ᵐ[volume] G := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (frameRep_real e).1.2]
      with p hp
    apply rawMixedPlacement_flip
    intro i j
    simp only [white, hp.1 i j]
  have hiG : Integrable G := (hflip.integrable_comp_of_integrable hi).congr hFG
  have heq : (∫ p, G p) = ∫ p, F p := (integral_congr_ae hFG).symm.trans
    (plane_integral_comp hflip hi.aestronglyMeasurable)
  have hA := scalar_mixed_coefficient A d e s hd hs
  simp_rw [scalarMixedDensity_eq_two_placements] at hA
  change 6 * A.A d e s = (∫ p, F p + G p).re at hA
  rw [integral_add hi hiG, heq, Complex.add_re] at hA
  linarith

private theorem spinTriple_integrable_of_dilatedFirstLeg {L : ℝ} (hL : 0 < L)
    (a b d : Component) (K : Shell 3 → ℂ) (f : Amp) (u v : realFrameSpace)
    (hK : MemLp (firstLeg a (rareReturn_dilatedShell L K) (dilate L⁻¹ f)) 2 volume) :
    Integrable (spinTriple a b d K f (frameRep (dilationFrame hL u)) (frameRep (dilationFrame hL v))) := by
  let F := firstLeg a (rareReturn_dilatedShell L K) (dilate L⁻¹ f)
  let h (p : MomentumPair) := L • p
  let _ : (volume : Measure MomentumPair).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  have hh : Measure.QuasiMeasurePreserving h volume volume :=
    Measure.quasiMeasurePreserving_smul (volume : Measure MomentumPair) hL.ne'
  have hEq (p : MomentumPair) : firstLeg a K f p = (L^3 : ℝ) * F (h p) := by
    rw [show F (h p) = _ from firstLeg_dilatedShell_apply hL K a f p]
    push_cast
    field_simp [hL.ne']
  have hMeas : AEStronglyMeasurable (firstLeg a K f) volume :=
    ((hK.aestronglyMeasurable.comp_quasiMeasurePreserving hh).const_mul _).congr
      (ae_of_all _ fun p => (hEq p).symm)
  have hInt : Integrable (fun p : MomentumPair => ‖F (h p)‖^2) :=
    (integrable_comp_smul_iff volume (fun p : MomentumPair => ‖F p‖^2) hL.ne').mpr
      (hK.integrable_norm_pow (by decide))
  have hm : MemLp (firstLeg a K f) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hMeas]
    simp_rw [hEq, norm_mul, mul_pow]
    exact hInt.const_mul _
  rw [spinTriple_reparam]
  exact (plane_pair 1 2 (by decide)).integrable_comp_of_integrable
    (hm.integrable_mul (tensor_mem ((frameRep_real (dilationFrame hL u)).1.1 b)
      ((frameRep_real (dilationFrame hL v)).1.1 d)))

/-- Evaluation of the installed shear when the marked input and one
retained input are scalar. Both choices of which retained slot is exterior
use the same comoving pair kernel. -/
theorem installed_shear_exterior_placement {c : Constants} (A : Shear c) {L δ M q : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (hq : 1 ≤ q) (hHi : 2 * M ≤ q) (hLo : 2 / q ≤ δ)
    {O : Set Space3} (hO : MeasurableSet O) (tag : Bool) (d u v : realFrameSpace)
    (hd : ScalarOnly (frameRep d))
    (hs : ScalarOnly (frameRep (dilationFrame hL (if tag then v else u))))
    (hBand : ∀ᵐ k ∂volume, ¬(δ ≤ ‖L • k‖ ∧ ‖L • k‖ ≤ M) → frameRep d k = 0)
    (hOutside : ∀ᵐ k ∂volume, L • k ∉ outsideBand O q →
      frameRep (dilationFrame hL u) k = 0) :
    3 * A.A d (dilationFrame hL (if tag then u else v)) (dilationFrame hL (if tag then v else u)) =
      (∑ i, ∑ j, ∫ p, spinTriple sc (exteriorSpin (tag,i,j)).1 (exteriorSpin (tag,i,j)).2
        (orderedMixedExterior c A.cut L δ M q O i j) (dilate L⁻¹ (frameRep d))
        (frameRep u) (frameRep v) p).re := by
  let E := dilationFrame hL (if tag then u else v)
  let S := dilationFrame hL (if tag then v else u)
  let lab (i j : Axis) (p : MomentumPair) :=
    spinTriple sc (exteriorSpin (tag,i,j)).1 (exteriorSpin (tag,i,j)).2
      (labMixedExterior c A.cut L δ M q O i j) (frameRep d)
      (frameRep (dilationFrame hL u)) (frameRep (dilationFrame hL v)) p
  let G (p : MomentumPair) := ∑ i, ∑ j, lab i j p
  let F := rawMixedPlacement c A.cut (white c.hbar (frameRep E)) (white c.hbar (frameRep d))
    (white c.hbar (frameRep S))
  let back (p : MomentumPair) := if tag then (p.2,p.1) else (p.2,-p.1-p.2)
  have hBack : MeasurePreserving back volume volume := by
    cases tag
    · exact plane_pair 1 2 (by decide)
    · exact plane_pair 1 0 (by decide)
  have hInv (p : MomentumPair) : exteriorChart tag (back p) = p := by
    cases tag
    · change (-p.2-(-p.1-p.2),p.2) = p
      exact Prod.ext (by abel) rfl
    · rfl
  have hv₁ : (if tag then frameRep E else frameRep S) =
      frameRep (dilationFrame hL u) := by cases tag <;> rfl
  have hv₂ : (if tag then frameRep S else frameRep E) =
      frameRep (dilationFrame hL v) := by cases tag <;> rfl
  have hChart := exteriorChart_preserving tag
  have hEq : F ∘ exteriorChart tag =ᵐ[volume] G := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hBand,
      Measure.quasiMeasurePreserving_snd.ae hOutside,
      hChart.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae
        (frameRep_real E).1.2)] with p hp hO' he
    have h := rawMixedPlacement_exteriorChart c A.cut L δ M q O tag (frameRep E)
      (frameRep d) (frameRep S) p he hp (by rw [hv₁]; exact hO')
    simpa only [F, Function.comp_apply, G, lab, hv₁, hv₂] using h
  obtain ⟨C, _, hBound⟩ := orderedMixedExterior_firstLeg (M := M) hδ c
  have hAmp := dilate_valid (inv_pos.mpr hL) (frameRep_real d).1
  have hInt (i j : Axis) : Integrable (lab i j) := by
    apply spinTriple_integrable_of_dilatedFirstLeg hL
    rw [labMixedExterior_dilation c A.cut hL]
    exact (hBound A.cut hL hq hHi hLo O hO i j _ hAmp).1
  have hG : Integrable G :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hInt i j
  have hF : Integrable F := by
    apply (hBack.integrable_comp_of_integrable (hG.congr hEq.symm)).congr
    exact ae_of_all _ fun p => by simp only [Function.comp_apply, hInv]
  calc
    _ = (∫ p, F p).re := installed_shear_ordered A d E S hd hs hF
    _ = (∫ p, F (exteriorChart tag p)).re :=
      congrArg Complex.re (plane_integral_comp hChart hF.aestronglyMeasurable).symm
    _ = (∫ p, G p).re := congrArg Complex.re (integral_congr_ae hEq)
    _ = _ := by
      unfold G
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hInt i j)]
      simp_rw [integral_finsetSum _ (fun j _ => hInt _ j)]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [lab]
      rw [rareReturn_dilated_pair_symbol hL, labMixedExterior_dilation c A.cut hL,
        integral_firstLeg]

private def scalarPart (u : realFrameSpace) : realFrameSpace :=
  (1/2 : ℝ) • (u - signFrame u)

private def tensorPart (u : realFrameSpace) : realFrameSpace :=
  (1/2 : ℝ) • (u + signFrame u)

private theorem part_sum (u : realFrameSpace) : scalarPart u + tensorPart u = u := by
  unfold scalarPart tensorPart
  module

private theorem scalarPart_rep (u : realFrameSpace) :
    frameRep (scalarPart u) =ᵐ[volume] fun k a => if a = sc then frameRep u k a else 0 := by
  filter_upwards [frameRep_real_smul (1/2) (u - signFrame u), frameRep_sub u (signFrame u),
    signFrame_rep u] with k h₁ h₂ h₃
  funext a
  simp only [scalarPart, h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃]
  by_cases ha : a = sc
  · simp [signAmp, ha, Complex.real_smul]
    ring
  · simp [signAmp, ha]

private theorem tensorPart_rep (u : realFrameSpace) :
    frameRep (tensorPart u) =ᵐ[volume] fun k a => if a = sc then 0 else frameRep u k a := by
  filter_upwards [frameRep_real_smul (1/2) (u + signFrame u), frameRep_add u (signFrame u),
    signFrame_rep u] with k h₁ h₂ h₃
  funext a
  change frameRep (u + signFrame u : realFrameSpace) k = _ at h₂
  simp only [tensorPart, h₁, Pi.smul_apply, h₂, Pi.add_apply, h₃]
  by_cases ha : a = sc
  · simp [signAmp, ha]
  · simp [signAmp, ha, Complex.real_smul]
    ring

private theorem dilation_congr_components {L : ℝ} (hL : 0 < L) (v : realFrameSpace)
    {F : Space3 → Fibre} (h : frameRep v =ᵐ[volume] F) :
    frameRep (dilationFrame hL v) =ᵐ[volume] fun k a =>
      ((L ^ (3/2 : ℝ) : ℝ) : ℂ) * F (L • k) a := by
  filter_upwards [dilationFrame_rep hL v,
    (Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae h]
    with k hk hF
  funext a
  simp only [hk, dilate, hF]

set_option maxHeartbeats 2500000 in
/-- The actual installed shear on a marked scalar band and one retained
exterior input equals the two screened spin placements. -/
theorem installed_shear_exterior {c : Constants} (A : Shear c) {L δ M q : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (hq : 1 ≤ q) (hHi : 2 * M ≤ q) (hLo : 2 / q ≤ δ)
    {O : Set Space3} (hO : MeasurableSet O) (d u v : realFrameSpace)
    (hd : ScalarOnly (frameRep d))
    (hBand : ∀ᵐ k ∂volume, ¬(δ ≤ ‖L • k‖ ∧ ‖L • k‖ ≤ M) → frameRep d k = 0)
    (hOutside : ∀ᵐ k ∂volume, L • k ∉ outsideBand O q →
      frameRep (dilationFrame hL u) k = 0) :
    3 * A.A d (dilationFrame hL u) (dilationFrame hL v) =
      exteriorSlice c A.cut L δ M q O (dilate L⁻¹ (frameRep d)) (frameRep u) (frameRep v) := by
  let D := dilationFrame hL
  let f := dilate L⁻¹ (frameRep d)
  have hS (z : realFrameSpace) : ScalarOnly (frameRep (D (scalarPart z))) := by
    filter_upwards [dilation_congr_components hL _ (scalarPart_rep z)] with k hk
    intro i j
    rw [hk]
    simp [tt, sc]
  have hT (z : realFrameSpace) : TensorOnly (frameRep (D (tensorPart z))) := by
    filter_upwards [dilation_congr_components hL _ (tensorPart_rep z)] with k hk
    rw [hk]
    simp
  have hOutS : ∀ᵐ k ∂volume, L • k ∉ outsideBand O q → frameRep (D (scalarPart u)) k = 0 := by
    filter_upwards [dilation_congr_components hL _ (scalarPart_rep u), dilationFrame_rep hL u,
      hOutside] with k hk hu ho h
    have hz := congrFun ((hu.symm.trans (ho h))) sc
    funext a
    rw [hk]
    by_cases ha : a = sc
    · simpa only [ha, ite_true, dilate, Pi.zero_apply] using hz
    · simp [ha]
  have hOutT : ∀ᵐ k ∂volume, L • k ∉ outsideBand O q → frameRep (D (tensorPart u)) k = 0 := by
    filter_upwards [dilation_congr_components hL _ (tensorPart_rep u), dilationFrame_rep hL u,
      hOutside] with k hk hu ho h
    funext a
    rw [hk]
    by_cases ha : a = sc
    · simp [ha]
    · simpa only [ha, ite_false, dilate] using congrFun (hu.symm.trans (ho h)) a
  have hSS := sign_cubic A d (D (scalarPart u)) (D (scalarPart v))
  have hTT := sign_cubic A d (D (tensorPart u)) (D (tensorPart v))
  rw [signFrame_of_scalar hd, signFrame_of_scalar (hS u), signFrame_of_scalar (hS v)] at hSS
  rw [signFrame_of_scalar hd, signFrame_of_tensor (hT u), signFrame_of_tensor (hT v)] at hTT
  simp only [map_neg, _root_.neg_apply] at hSS hTT
  have hSS₀ : A.A d (D (scalarPart u)) (D (scalarPart v)) = 0 := by linarith only [hSS]
  have hTT₀ : A.A d (D (tensorPart u)) (D (tensorPart v)) = 0 := by linarith only [hTT]
  let P (tag : Bool) (g h : Amp) := ∑ i, ∑ j, ∫ p,
    spinTriple sc (exteriorSpin (tag,i,j)).1 (exteriorSpin (tag,i,j)).2
      (orderedMixedExterior c A.cut L δ M q O i j) f g h p
  have hTrue := installed_shear_exterior_placement A hL hδ hq hHi hLo hO true d
    (tensorPart u) (scalarPart v) hd (hS v) hBand hOutT
  have hFalse := installed_shear_exterior_placement A hL hδ hq hHi hLo hO false d
    (scalarPart u) (tensorPart v) hd (hS u) hBand hOutS
  change 3 * A.A d (D (tensorPart u)) (D (scalarPart v)) =
    (P true (frameRep (tensorPart u)) (frameRep (scalarPart v))).re at hTrue
  change 3 * A.A d (D (tensorPart v)) (D (scalarPart u)) =
    (P false (frameRep (scalarPart u)) (frameRep (tensorPart v))).re at hFalse
  rw [A.swap₂ d (D (tensorPart v)) (D (scalarPart u))] at hFalse
  have hPTrue : P true (frameRep (tensorPart u)) (frameRep (scalarPart v)) =
      P true (frameRep u) (frameRep v) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply integral_congr_ae
    apply spinTriple_congr _ _ _ _ EventuallyEq.rfl
    · filter_upwards [tensorPart_rep u] with k hk
      rw [hk]
      simp [exteriorSpin, tt, sc]
    · filter_upwards [scalarPart_rep v] with k hk
      rw [hk]
      simp [exteriorSpin]
  have hPFalse : P false (frameRep (scalarPart u)) (frameRep (tensorPart v)) =
      P false (frameRep u) (frameRep v) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply integral_congr_ae
    apply spinTriple_congr _ _ _ _ EventuallyEq.rfl
    · filter_upwards [scalarPart_rep u] with k hk
      rw [hk]
      simp [exteriorSpin]
    · filter_upwards [tensorPart_rep v] with k hk
      rw [hk]
      simp [exteriorSpin, tt, sc]
  rw [hPTrue] at hTrue
  rw [hPFalse] at hFalse
  have hSlice : exteriorSlice c A.cut L δ M q O f (frameRep u) (frameRep v) =
      (P false (frameRep u) (frameRep v)).re + (P true (frameRep u) (frameRep v)).re := by
    simp only [exteriorSlice, Fintype.sum_prod_type, Fintype.sum_bool, Complex.add_re, P]
    exact add_comm _ _
  change 3 * A.A d (D u) (D v) = _
  conv_lhs => rw [← part_sum u, ← part_sum v]
  simp only [map_add, _root_.add_apply, hSS₀, hTT₀, zero_add, add_zero]
  change _ = exteriorSlice c A.cut L δ M q O f _ _
  rw [hSlice]
  linarith only [hTrue, hFalse]

private theorem outsideBand_even {O : Set Space3} (hEven : ∀ k : Space3, -k ∈ O ↔ k ∈ O)
    (q : ℝ) (k : Space3) : -k ∈ outsideBand O q ↔ k ∈ outsideBand O q := by
  simp only [outsideBand, mem_ofPred_eq, hEven, norm_neg]

private theorem whiteCut_rep (S : Set Space3) (hS : MeasurableSet S)
    (he : ∀ k : Space3, -k ∈ S ↔ k ∈ S) (u : realFrameSpace) :
    frameRep (whiteCutCLM S hS he u) =ᵐ[volume] S.indicator (frameRep u) :=
  realFrameOfAmp_rep _ (whiteCut_real S hS he u)

/-- The actual white multiplier for the enlarged annulus intersected with
both exterior tails, expressed on the lab frame. -/
def exteriorMask {O : Set Space3} (hO : MeasurableSet O)
    (hEven : ∀ k : Space3, -k ∈ O ↔ k ∈ O) (L q : ℝ) : realFrameSpace →L[ℝ] realFrameSpace :=
  whiteCutCLM ((fun k : Space3 => L • k) ⁻¹' outsideBand O q)
    ((outsideBand_measurable hO q).preimage (measurable_const_smul L))
    (fun k => by simpa only [mem_preimage, smul_neg] using outsideBand_even hEven q (L • k))

theorem exteriorMask_rep {O : Set Space3} (hO : MeasurableSet O)
    (hEven : ∀ k : Space3, -k ∈ O ↔ k ∈ O) (L q : ℝ) (u : realFrameSpace) :
    frameRep (exteriorMask hO hEven L q u) =ᵐ[volume]
      (((fun k : Space3 => L • k) ⁻¹' outsideBand O q).indicator (frameRep u)) :=
  whiteCut_rep _ _ _ _

/-- The installed trilinear form with the exterior multiplier in the first
retained slot. -/
def maskedShear {c : Constants} (A : Shear c) {O : Set Space3} (hO : MeasurableSet O)
    (hEven : ∀ k : Space3, -k ∈ O ↔ k ∈ O) (L q : ℝ) : RealTrilinear realFrameSpace :=
  (ContinuousLinearMap.precompR realFrameSpace A.A).flip (exteriorMask hO hEven L q)

@[simp] theorem maskedShear_apply {c : Constants} (A : Shear c) {O : Set Space3}
    (hO : MeasurableSet O) (hEven : ∀ k : Space3, -k ∈ O ↔ k ∈ O) (L q : ℝ)
    (d u v : realFrameSpace) : maskedShear A hO hEven L q d u v =
      A.A d (exteriorMask hO hEven L q u) v := rfl

/-- The literal masked lab shear equals the screened coefficient on an
arbitrary comoving real basis, with the exact polarization factor. -/
theorem maskedShear_exteriorSlice {c : Constants} (A : Shear c) {L δ M q : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (hq : 1 ≤ q) (hHi : 2 * M ≤ q) (hLo : 2 / q ≤ δ)
    {O : Set Space3} (hO : MeasurableSet O) (hEven : ∀ k : Space3, -k ∈ O ↔ k ∈ O)
    (d u v : realFrameSpace) (hd : ScalarOnly (frameRep d))
    (hBand : ∀ᵐ k ∂volume, ¬(δ ≤ ‖L • k‖ ∧ ‖L • k‖ ≤ M) → frameRep d k = 0) :
    3 * maskedShear A hO hEven L q d (dilationFrame hL u) (dilationFrame hL v) =
      exteriorSlice c A.cut L δ M q O (dilate L⁻¹ (frameRep d)) (frameRep u) (frameRep v) := by
  let S := outsideBand O q
  let w := whiteCutCLM S (outsideBand_measurable hO q) (outsideBand_even hEven q) u
  let D := dilationFrame hL
  have hw : frameRep w =ᵐ[volume] S.indicator (frameRep u) := whiteCut_rep _ _ _ _
  have hwD : frameRep (D w) =ᵐ[volume]
      fun k => if L • k ∈ S then frameRep (D u) k else 0 := by
    filter_upwards [dilationFrame_rep hL w, dilationFrame_rep hL u,
      (Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae hw]
      with k hk hu hs
    change frameRep (dilationFrame hL w) k =
      if L • k ∈ S then frameRep (dilationFrame hL u) k else 0
    rw [hk, hu]
    funext a
    by_cases h : L • k ∈ S <;> simp [dilate, hs, Set.indicator, h]
  have hD : D w = exteriorMask hO hEven L q (D u) := by
    apply Subtype.ext
    apply frameRep_ext
    refine hwD.trans (EventuallyEq.trans ?_ (exteriorMask_rep hO hEven L q (D u)).symm)
    exact ae_of_all _ fun k => rfl
  have hOut : ∀ᵐ k ∂volume, L • k ∉ outsideBand O q → frameRep (D w) k = 0 := by
    filter_upwards [hwD] with k hk h
    exact hk.trans (ite_eq_right h)
  rw [maskedShear_apply, ← hD, installed_shear_exterior A hL hδ hq hHi hLo hO d w v hd hBand hOut]
  unfold exteriorSlice
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hw] with p hp
  by_cases hs : p.2 ∈ S
  · simp only [spinTriple, hp, Set.indicator_of_mem hs]
  · change p.2 ∉ outsideBand O q at hs
    simp [spinTriple, hp, orderedMixedExterior, planeTriple, hs]

set_option maxHeartbeats 2500000 in
/-- The squared Hilbert–Schmidt coefficients of the masked installed shear
on any lab white basis, uniformly over the cut and enlarged annulus. -/
theorem maskedShear_square {δ M : ℝ} (hδ : 0 < δ) (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Shear c) {L q : ℝ}, 0 < L → 1 ≤ q → 2 * M ≤ q → 2 / q ≤ δ →
      ∀ {O : Set Space3} (hO : MeasurableSet O) (hEven : ∀ k : Space3, -k ∈ O ↔ k ∈ O)
        (d : realFrameSpace) (b : WhiteBasis), ScalarOnly (frameRep d) →
      (∀ᵐ k ∂volume, ¬(δ ≤ ‖L • k‖ ∧ ‖L • k‖ ≤ M) → frameRep d k = 0) →
      let F (ij : ℕ × ℕ) := maskedShear A hO hEven L q d (b ij.1) (b ij.2) ^ 2
      Summable F ∧ (∑' ij, F ij) ≤ C / (q * L^2) * ‖d‖^2 := by
  obtain ⟨C, hC, hBound⟩ := exteriorSlice_square (M := M) hδ c
  refine ⟨C, hC, ?_⟩
  intro A L q hL hq hHi hLo O hO hEven d b hd hBand
  let D := dilationFrame hL
  let b₀ : WhiteBasis := ⟨D.trans b.repr⟩
  let f := dilate L⁻¹ (frameRep d)
  have hb (n : ℕ) : D (b₀ n) = b n := D.apply_symm_apply _
  have hf : Amplitude f := dilate_valid (inv_pos.mpr hL) (frameRep_real d).1
  obtain ⟨hs, ht⟩ := hBound A.cut hL hq hHi hLo O hO f hf b₀
  have hn : normAmp f = ‖d‖ := by
    change Real.sqrt (pairAmp (dilate L⁻¹ (frameRep d)) (dilate L⁻¹ (frameRep d))).re = _
    rw [dilate_pair (inv_pos.mpr hL)]
    exact frame_normAmp d
  let F (ij : ℕ × ℕ) := maskedShear A hO hEven L q d (b ij.1) (b ij.2) ^ 2
  let G (ij : ℕ × ℕ) := exteriorSlice c A.cut L δ M q O f (Boson.frame b₀ ij.1) (Boson.frame b₀ ij.2) ^ 2
  have hFG (ij : ℕ × ℕ) : F ij ≤ G ij := by
    have h := maskedShear_exteriorSlice A hL hδ hq hHi hLo hO hEven d (b₀ ij.1) (b₀ ij.2) hd hBand
    change 3 * maskedShear A hO hEven L q d (D (b₀ ij.1)) (D (b₀ ij.2)) =
      exteriorSlice c A.cut L δ M q O f (frameRep (b₀ ij.1)) (frameRep (b₀ ij.2)) at h
    simp only [hb] at h
    dsimp only [F, G, Boson.frame]
    rw [← h, mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (by norm_num)
  have hF : Summable F := hs.of_nonneg_of_le (fun ij => sq_nonneg _) hFG
  exact ⟨hF, (hF.tsum_le_tsum hFG hs).trans (by simpa only [hn] using ht)⟩

/-- With the installed physical length, the squared cost has the
`C/(q*R²)` normalization of the covariance contraction. -/
theorem maskedShear_physical_square {δ M : ℝ} (hδ : 0 < δ) (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Shear c) {R q : ℝ}, 0 < R → 1 ≤ q → 2 * M ≤ q → 2 / q ≤ δ →
      ∀ {O : Set Space3} (hO : MeasurableSet O) (hEven : ∀ k : Space3, -k ∈ O ↔ k ∈ O)
        (d : realFrameSpace) (b : WhiteBasis), ScalarOnly (frameRep d) →
      (∀ᵐ k ∂volume, ¬(δ ≤ ‖BH.length c R • k‖ ∧ ‖BH.length c R • k‖ ≤ M) → frameRep d k = 0) →
      let F (ij : ℕ × ℕ) := maskedShear A hO hEven (BH.length c R) q d (b ij.1) (b ij.2) ^ 2
      Summable F ∧ (∑' ij, F ij) ≤ C / (q * R^2) * ‖d‖^2 := by
  obtain ⟨C, hC, hBound⟩ := maskedShear_square (M := M) hδ c
  have hP : 0 < c.G * c.hbar := mul_pos c.gravity c.quantum
  refine ⟨C / (c.G * c.hbar), div_nonneg hC hP.le, ?_⟩
  intro A R q hR hq hHi hLo O hO hEven d b hd hBand
  have hL : 0 < BH.length c R := mul_pos hR (Real.sqrt_pos.2 hP)
  obtain ⟨hs, ht⟩ := hBound A hL hq hHi hLo hO hEven d b hd hBand
  refine ⟨hs, ht.trans_eq ?_⟩
  rw [BH.length, Constants.length, mul_pow, Real.sq_sqrt hP.le, div_div, mul_comm (c.G * c.hbar), mul_assoc]


open ScalarModel.BH ScalarModel.BH.Body ScalarModel.Null
open ReceiptMemoryRead (unitPrice)

/-- The screened scalar slice supplies the finite masked covariance cost of
any fixed-band scalar subspace. The trace comparison is an input for the
finite covariance columns of the chosen caught list. -/
theorem maskedShear_covariance_of_occupation {δ M : ℝ} (hδ : 0 < δ) (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Shear c) {R q : ℝ}, 0 < R → 1 ≤ q → 2 * M ≤ q → 2 / q ≤ δ →
      ∀ {O : Set Space3} (hO : MeasurableSet O) (hEven : ∀ k : Space3, -k ∈ O ↔ k ∈ O)
        (b : WhiteBasis) (E : Submodule ℝ realFrameSpace),
      (∀ x : E, ScalarOnly (frameRep (x : realFrameSpace))) →
      (∀ x : E, ∀ᵐ k ∂volume, ¬(δ ≤ ‖BH.length c R • k‖ ∧ ‖BH.length c R • k‖ ≤ M) →
        frameRep (x : realFrameSpace) k = 0) →
      ∀ {F : Barrier} {s : Body.Span F} {T a₀ a₁ : ℝ} (L : Catch s R T a₀ a₁)
        {ι : Type*} [Fintype ι] (d : ι → E)
        (V U : realFrameSpace →L[ℝ] realFrameSpace), ‖V‖ ≤ 1 → ‖U‖ ≤ 1 →
      ∀ {δocc Cvac Cocc B : ℝ}, 0 < δocc → 0 ≤ Cocc →
      (∀ i : Fin L.count, δocc ≤ (s.edges (L.address i).1).A) →
      ∀ (m : Fin L.count → ℝ), (∀ i, 0 ≤ m i) →
      (∑ a, ‖d a‖^2) ≤ Cvac * (L.count : ℝ) + Cocc * ∑ i, m i →
      (∑ i, unitPrice L c i * m i) ≤ B →
      ∀ n : ℕ,
      let Aout := maskedShear A hO hEven (BH.length c R) q
      (∑ a, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, Aout (d a) (V (b j)) (U (b k)) ^ 2) ≤
        C / (q * R^2) * (Cvac * (L.count : ℝ) + Cocc * (R * B / (c.mass * δocc))) := by
  obtain ⟨C, hC, hBound⟩ := maskedShear_physical_square (M := M) hδ c
  refine ⟨C, hC, ?_⟩
  intro A R q hR hq hHi hLo O hO hEven b E hScalar hBand F s T a₀ a₁ L ι _ d V U hV hU
    δocc Cvac Cocc B hδocc hCocc hEdge m hm hTrace hBill n
  let Aout := maskedShear A hO hEven (BH.length c R) q
  have hSlice (x : E) := hBound A hR hq hHi hLo hO hEven x b (hScalar x) (hBand x)
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  exact (ReceiptWickProjectedCosts.finite_covariance_contraction Aout b d V U hV hU
      (fun x => (hSlice x).1) (C := C / (q * R^2)) (fun x => (hSlice x).2) n).trans
    (mul_le_mul_of_nonneg_left
      (ReceiptWickProjectedCosts.covarianceTrace_of_occupation L c hR hδocc hCocc hEdge m hm hTrace hBill)
      (div_nonneg hC (mul_nonneg hq₀.le (sq_nonneg R))))

end QG.Scalar.Binding.ReceiptWickExteriorSlice
