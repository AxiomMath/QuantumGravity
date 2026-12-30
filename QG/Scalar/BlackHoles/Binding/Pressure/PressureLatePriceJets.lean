import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellGeometry
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The canonical late filling price on its scaled body-energy collar. -/

noncomputable section

open Filter Function Set QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct
open scoped BigOperators ContDiff Topology

namespace QG.Scalar.Binding.PressureLatePriceJets

open private kappa_pos from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowSeeds
open private midpoint_ratio mid_pos scale_pos from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling
open private scale_le_dyad from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellGeometry
open private lower_le_edge radius_pos from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMesh

variable {b : Radius}

/-- Half-width of the true filling-energy window about the retuned canonical target. -/
def fillingWidth (a : Cell) (τ : ℝ) : ℝ := a.scale ^ (-1 + 2 * τ : ℝ)

/-- Ratio of the physical filling half-width to its retuned target. -/
def relativeWidth (p : Body.Calibration b) (a : Cell) (τ : ℝ) : ℝ :=
  fillingWidth a τ / MovingFilling.target p a

/-- The canonical `f_h(a D_c)` at `D_c = target + fillingWidth * u`. -/
def scaledPrice (p : Body.Calibration b) (a : Cell) (τ : ℝ) (u : ℝ) : ℝ :=
  Body.charge p true (a.scale * (MovingFilling.target p a + fillingWidth a τ * u))

/-- The actual normalized multiplier in the bare pulse at fixed cell. -/
def scaledMultiplier (p : Body.Calibration b) (a : Cell) (τ R : ℝ) (j : ℕ) (v u : ℝ) : ℂ :=
  ((scaledPrice p a τ u / R : ℝ) : ℂ) ^ j *
    Complex.exp (((-v * scaledPrice p a τ u : ℝ) : ℂ) * Complex.I)

theorem scaledMultiplier_eq (p : Body.Calibration b) (a : Cell) (τ R : ℝ) (j : ℕ) (v u : ℝ) :
    scaledMultiplier p a τ R j v u =
      ((R : ℂ)⁻¹ ^ j) * (scaledPrice p a τ u : ℂ) ^ j *
        Complex.exp (-(v : ℂ) * Complex.I * (scaledPrice p a τ u : ℂ)) := by
  unfold scaledMultiplier
  push_cast
  rw [div_eq_mul_inv, mul_pow]
  ring_nf

private theorem scale_one_le (a : Cell) (ha : 0 < a.scaleIndex) : 1 ≤ a.scale := by
  change (1 : ℝ) ≤ (a.scaleIndex : ℝ) ^ 4
  exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ a.scaleIndex from ha))

private theorem scale_index_le (a : Cell) (ha : 0 < a.scaleIndex) : (a.scaleIndex : ℝ) ≤ a.scale := by
  have h : (1 : ℝ) ≤ a.scaleIndex := by exact_mod_cast (show 1 ≤ a.scaleIndex from ha)
  change (a.scaleIndex : ℝ) ≤ (a.scaleIndex : ℝ) ^ 4
  simpa only [pow_one] using pow_le_pow_right₀ h (show (1 : ℕ) ≤ 4 by decide)

private theorem midpoint_le_scale (a : Cell) (ha : 0 < a.scaleIndex) : a.mid ≤ 6 * a.scale := by
  have hA := scale_pos a ha
  have h := (div_le_iff₀ hA).mp (midpoint_ratio a ha).2
  linarith only [h, hA]

private def targetFloor (p : Body.Calibration b) : ℝ :=
  (((1 / 2 : ℝ) ^ 4) / Body.kappa p true) ^ (8 / 3 : ℝ)

private theorem targetFloor_pos (p : Body.Calibration b) : 0 < targetFloor p :=
  Real.rpow_pos_of_pos (div_pos (by norm_num) (kappa_pos p true)) _

private theorem target_lower (p : Body.Calibration b) (a : Cell) (ha : 0 < a.scaleIndex) :
    targetFloor p * a.scale ^ (5 / 3 : ℝ) ≤ MovingFilling.target p a := by
  have hA := scale_pos a ha
  have hκ := kappa_pos p true
  have hmid := mid_pos a
  have hratio := div_le_div_of_nonneg_right (midpoint_ratio a ha).1 hκ.le
  have hpow := Real.rpow_le_rpow (show 0 ≤ (1 / 2 : ℝ) ^ 4 / Body.kappa p true by positivity) hratio
    (show (0 : ℝ) ≤ 8 / 3 by norm_num)
  have hFactor : a.mid / Body.kappa p true = (a.mid / a.scale / Body.kappa p true) * a.scale := by
    field_simp
  have hPower : a.scale ^ (8 / 3 : ℝ) / a.scale = a.scale ^ (5 / 3 : ℝ) := by
    rw [← Real.rpow_sub_one hA.ne']
    congr 1
    ring
  rw [MovingFilling.target, hFactor, Real.mul_rpow (by positivity) hA.le, mul_div_assoc, hPower]
  exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hA.le _)

private theorem target_pos (p : Body.Calibration b) (a : Cell) (ha : 0 < a.scaleIndex) :
    0 < MovingFilling.target p a :=
  (mul_pos (targetFloor_pos p) (Real.rpow_pos_of_pos (scale_pos a ha) _)).trans_le (target_lower p a ha)

private theorem relativeWidth_pos (p : Body.Calibration b) (a : Cell) (ha : 0 < a.scaleIndex) (τ : ℝ) :
    0 < relativeWidth p a τ := div_pos (Real.rpow_pos_of_pos (scale_pos a ha) _) (target_pos p a ha)

theorem relativeWidth_le (p : Body.Calibration b) (a : Cell) (ha : 0 < a.scaleIndex) (τ : ℝ) :
    relativeWidth p a τ ≤ (targetFloor p)⁻¹ * a.scale ^ (-8 / 3 + 2 * τ : ℝ) := by
  have hA := scale_pos a ha
  have hT := targetFloor_pos p
  calc
    relativeWidth p a τ ≤ fillingWidth a τ / (targetFloor p * a.scale ^ (5 / 3 : ℝ)) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hA.le _) (mul_pos hT (Real.rpow_pos_of_pos hA _))
        (target_lower p a ha)
    _ = (targetFloor p)⁻¹ * (a.scale ^ (-1 + 2 * τ : ℝ) / a.scale ^ (5 / 3 : ℝ)) := by
      simp only [fillingWidth, div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by
      rw [← Real.rpow_sub hA]
      congr 2
      ring

/-- One floor gives the normalized body window fixed positive room away
from the singular energy `D_c = 0`, including the doubled smooth collar. -/
theorem relativeWidth_eventually_small (p : Body.Calibration b) :
    ∃ first : ℕ, 10 ≤ first ∧ ∀ (a : Cell), first ≤ a.scaleIndex → ∀ τ ≤ 1 / 2048,
      relativeWidth p a τ ≤ 1 / 8 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (8 * (targetFloor p)⁻¹)
  refine ⟨max 10 N, le_max_left _ _, fun a ha τ hτ => ?_⟩
  have ha₀ : 0 < a.scaleIndex := by omega
  have hA := scale_pos a ha₀
  have hN' : (N : ℝ) ≤ a.scaleIndex := by exact_mod_cast (le_max_right 10 N).trans ha
  have hlarge := hN.trans (hN'.trans (scale_index_le a ha₀))
  have hP := Real.rpow_le_rpow_of_exponent_le (scale_one_le a ha₀)
    (show (-8 / 3 + 2 * τ : ℝ) ≤ (-1 : ℝ) by linarith only [hτ])
  rw [Real.rpow_neg hA.le, Real.rpow_one] at hP
  calc
    _ ≤ (targetFloor p)⁻¹ * a.scale ^ (-8 / 3 + 2 * τ : ℝ) := relativeWidth_le p a ha₀ τ
    _ ≤ (targetFloor p)⁻¹ * a.scale⁻¹ := mul_le_mul_of_nonneg_left hP (inv_nonneg.mpr (targetFloor_pos p).le)
    _ ≤ _ := by rw [← div_eq_mul_inv, div_le_iff₀ hA]; linarith only [hlarge]

theorem scaledPrice_formula (p : Body.Calibration b) (a : Cell) (ha : 0 < a.scaleIndex) (τ u : ℝ)
    (hu : 0 ≤ 1 + relativeWidth p a τ * u) :
    scaledPrice p a τ u = a.mid * (1 + relativeWidth p a τ * u) ^ (3 / 8 : ℝ) := by
  have hA := scale_pos a ha
  have hT := target_pos p a ha
  have hFactor : a.scale * (MovingFilling.target p a + fillingWidth a τ * u) =
      (a.scale * MovingFilling.target p a) * (1 + relativeWidth p a τ * u) := by
    rw [relativeWidth]
    field_simp [hT.ne']
  rw [scaledPrice, hFactor, Body.charge, Real.mul_rpow (mul_nonneg hA.le hT.le) hu, ← mul_assoc]
  rw [← Body.charge, MovingFilling.target_charge p hA]

private def referenceBump : ContDiffBump (1 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

private def referencePower (t : ℝ) : ℝ := referenceBump t * t ^ (3 / 8 : ℝ)

private theorem referencePower_smooth : ContDiff ℝ ∞ referencePower := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : 0 < t
  · exact referenceBump.contDiff.contDiffAt.mul (contDiffAt_id.rpow_const_of_ne ht.ne')
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds (show t < (1 / 4 : ℝ) by linarith only [le_of_not_gt ht])] with y hy
    change y < (1 / 4 : ℝ) at hy
    have hb : referenceBump y = 0 := referenceBump.zero_of_le_dist (by
      change 3 / 4 ≤ dist y 1
      rw [Real.dist_eq, abs_of_neg (by linarith only [hy])]
      linarith only [hy])
    simp [referencePower, hb]

private theorem referencePower_compact : HasCompactSupport referencePower := referenceBump.hasCompactSupport.mul_right

private theorem referencePower_eq {t : ℝ} (ht : |t - 1| ≤ 1 / 2) : referencePower t = t ^ (3 / 8 : ℝ) := by
  have hb : referenceBump t = 1 := referenceBump.one_of_mem_closedBall (by simpa only [Metric.mem_closedBall, Real.dist_eq])
  rw [referencePower, hb, one_mul]

private def extendedPrice (p : Body.Calibration b) (a : Cell) (τ u : ℝ) : ℝ :=
  a.mid * referencePower (relativeWidth p a τ * u + 1)

private theorem extendedPrice_smooth (p : Body.Calibration b) (a : Cell) (τ : ℝ) :
    ContDiff ℝ ∞ (extendedPrice p a τ) := by
  have hIn : ContDiff ℝ ∞ (fun u : ℝ => relativeWidth p a τ * u + 1) :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  exact contDiff_const.mul (referencePower_smooth.comp hIn)

private theorem extendedPrice_eq (p : Body.Calibration b) (a : Cell) (ha : 0 < a.scaleIndex) (τ : ℝ)
    (hw : relativeWidth p a τ ≤ 1 / 8) {u : ℝ} (hu : |u| ≤ 3) : extendedPrice p a τ u = scaledPrice p a τ u := by
  have hε := relativeWidth_pos p a ha τ
  have hSmall : |relativeWidth p a τ * u| ≤ 3 / 8 := by
    rw [abs_mul, abs_of_pos hε]
    have h := mul_le_mul hw hu (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 8)
    linarith only [h]
  rw [extendedPrice, referencePower_eq (by rw [add_sub_cancel_right]; linarith only [hSmall]),
    scaledPrice_formula p a ha τ u (by linarith only [(abs_le.mp hSmall).1]), add_comm 1]

private theorem extendedPrice_derivative (p : Body.Calibration b) (a : Cell) (τ : ℝ) (l : ℕ) (u : ℝ) :
    iteratedDeriv l (extendedPrice p a τ) u = a.mid *
      (relativeWidth p a τ ^ l * iteratedDeriv l referencePower (relativeWidth p a τ * u + 1)) := by
  let g (x : ℝ) := referencePower (x + 1)
  have hg : ContDiff ℝ l g := (referencePower_smooth.of_le (by exact_mod_cast le_top)).comp (contDiff_id.add contDiff_const)
  change iteratedDeriv l (fun x => a.mid * g (relativeWidth p a τ * x)) u = _
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul hg]
  have hShift := congrFun (iteratedDeriv_comp_add_const (n := l) (f := referencePower) (1 : ℝ))
    (relativeWidth p a τ * u)
  simpa only [g] using congrArg (fun z => a.mid * (relativeWidth p a τ ^ l * z)) hShift

private theorem extendedPrice_positive_jet (p : Body.Calibration b) (l : ℕ) (hl : 1 ≤ l) :
    ∃ C ≥ 0, ∀ (a : Cell), 0 < a.scaleIndex → ∀ τ : ℝ, relativeWidth p a τ ≤ 1 / 8 →
      ∀ u : ℝ, ‖iteratedDeriv l (extendedPrice p a τ) u‖ ≤ C * a.scale ^ (-5 / 3 + 2 * τ : ℝ) := by
  obtain ⟨K, hK, hD⟩ := referencePower_compact.exists_bound_iteratedFDeriv referencePower_smooth l
  have hT := targetFloor_pos p
  refine ⟨6 * K * (targetFloor p)⁻¹, by positivity, fun a ha τ hw u => ?_⟩
  rw [extendedPrice_derivative, norm_mul, norm_mul,
    Real.norm_of_nonneg (mid_pos a).le, Real.norm_of_nonneg (pow_nonneg (relativeWidth_pos p a ha τ).le _)]
  have hε := relativeWidth_pos p a ha τ
  have hε' : relativeWidth p a τ ^ l ≤ relativeWidth p a τ := by
    simpa only [pow_one] using pow_le_pow_of_le_one hε.le (hw.trans (by norm_num)) hl
  have hA := scale_pos a ha
  have hR : ‖iteratedDeriv l referencePower (relativeWidth p a τ * u + 1)‖ ≤ K := by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hD l le_rfl _
  calc
    _ ≤ (6 * a.scale) * (((targetFloor p)⁻¹ * a.scale ^ (-8 / 3 + 2 * τ : ℝ)) * K) := by
      exact mul_le_mul (midpoint_le_scale a ha)
        (mul_le_mul (hε'.trans (relativeWidth_le p a ha τ)) hR (norm_nonneg _)
          (mul_nonneg (inv_nonneg.mpr (targetFloor_pos p).le) (Real.rpow_nonneg hA.le _)))
        (mul_nonneg (pow_nonneg hε.le _) (norm_nonneg _)) (by positivity)
    _ = 6 * K * (targetFloor p)⁻¹ * (a.scale * a.scale ^ (-8 / 3 + 2 * τ : ℝ)) := by ring
    _ = _ := by
      have hScale : a.scale * a.scale ^ (-8 / 3 + 2 * τ : ℝ) = a.scale ^ (-5 / 3 + 2 * τ : ℝ) := by
        nth_rw 1 [← Real.rpow_one a.scale]
        rw [← Real.rpow_add hA]
        congr 1
        ring
      rw [hScale]

private theorem extendedPrice_eventuallyEq (p : Body.Calibration b) (a : Cell) (ha : 0 < a.scaleIndex)
    (τ : ℝ) (hw : relativeWidth p a τ ≤ 1 / 8) {u : ℝ} (hu : |u| ≤ 2) :
    extendedPrice p a τ =ᶠ[𝓝 u] scaledPrice p a τ := by
  filter_upwards [isOpen_lt continuous_abs continuous_const |>.mem_nhds (show |u| < (3 : ℝ) by linarith only [hu])] with x hx
  exact extendedPrice_eq p a ha τ hw hx.le

/-- The literal price has the small positive-order jets in the scaled filling-energy
coordinate. The same exponent works for every positive order. -/
theorem scaledPrice_positive_jet (p : Body.Calibration b) (l : ℕ) (hl : 1 ≤ l) :
    ∃ C ≥ 0, ∀ (a : Cell), 0 < a.scaleIndex → ∀ τ : ℝ, relativeWidth p a τ ≤ 1 / 8 →
      ∀ u : ℝ, |u| ≤ 2 → ‖iteratedDeriv l (scaledPrice p a τ) u‖ ≤ C * a.scale ^ (-5 / 3 + 2 * τ : ℝ) := by
  obtain ⟨C, hC, h⟩ := extendedPrice_positive_jet p l hl
  refine ⟨C, hC, fun a ha τ hw u hu => ?_⟩
  rw [← (extendedPrice_eventuallyEq p a ha τ hw hu).iteratedDeriv_eq l]
  exact h a ha τ hw u

private def pricePhase (v t : ℝ) : ℂ := Complex.exp (((-v * t : ℝ) : ℂ) * Complex.I)

private theorem pricePhase_smooth (v : ℝ) : ContDiff ℝ ∞ (pricePhase v) := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => -v * t) := contDiff_const.mul contDiff_id
  exact ((Complex.ofRealCLM.contDiff.comp h).mul contDiff_const).cexp

private theorem pricePhase_hasDerivAt (v t : ℝ) :
    HasDerivAt (pricePhase v) (((-v : ℝ) : ℂ) * Complex.I * pricePhase v t) t := by
  have h := (((hasDerivAt_id t).const_mul (-v)).ofReal_comp.mul_const Complex.I).cexp
  convert h using 1
  · funext x
    simp [pricePhase, id]
  · simp [pricePhase, id]
    ring

private theorem pricePhase_iteratedDeriv (v : ℝ) (l : ℕ) (t : ℝ) :
    iteratedDeriv l (pricePhase v) t = (((-v : ℝ) : ℂ) * Complex.I) ^ l * pricePhase v t := by
  induction l generalizing t with
  | zero => simp
  | succ l ih =>
    rw [iteratedDeriv_succ, funext ih]
    rw [((pricePhase_hasDerivAt v t).const_mul _).deriv, pow_succ]
    ring

private theorem pricePhase_jet_le_one (v : ℝ) (hv : v ∈ Icc 0 1) (l : ℕ) (t : ℝ) :
    ‖iteratedDeriv l (pricePhase v) t‖ ≤ 1 := by
  rw [pricePhase_iteratedDeriv, norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_neg, abs_of_nonneg hv.1, Complex.norm_I, mul_one, pricePhase, Complex.norm_exp_ofReal_mul_I, mul_one]
  simpa only [one_pow] using pow_le_pow_left₀ hv.1 hv.2 l

private theorem phase_composition_uniform (p : Body.Calibration b) :
    ∃ K : ℕ → ℝ, (∀ l, 0 ≤ K l) ∧ ∀ (a : Cell), 0 < a.scaleIndex → ∀ τ ≤ 1 / 2048,
      relativeWidth p a τ ≤ 1 / 8 → ∀ v ∈ Icc (0 : ℝ) 1, ∀ l u,
      ‖iteratedDeriv l (pricePhase v ∘ extendedPrice p a τ) u‖ ≤ K l := by
  choose C hC hJet using fun n : ℕ => extendedPrice_positive_jet p (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  let D (l : ℕ) := 1 + ∑ i ∈ Finset.range (l + 1), C i
  have hD₀ (l : ℕ) : 1 ≤ D l := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hC i)
  let K (l : ℕ) := (l.factorial : ℝ) * D l ^ l
  refine ⟨K, fun l => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans (hD₀ l)) _), ?_⟩
  intro a ha τ hτ hε v hv l u
  have hPow : a.scale ^ (-5 / 3 + 2 * τ : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (scale_one_le a ha) (by linarith only [hτ])
  have hInner (i : ℕ) (hi₀ : 1 ≤ i) (hi₁ : i ≤ l) :
      ‖iteratedFDeriv ℝ i (extendedPrice p a τ) u‖ ≤ D l ^ i := by
    cases i with
    | zero => omega
    | succ i =>
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      calc
        _ ≤ C i * a.scale ^ (-5 / 3 + 2 * τ : ℝ) := hJet i a ha τ hε u
        _ ≤ C i := mul_le_of_le_one_right (hC i) hPow
        _ ≤ ∑ j ∈ Finset.range (l + 1), C j :=
          Finset.single_le_sum (fun j _ => hC j) (Finset.mem_range.2 (by omega))
        _ ≤ D l := le_add_of_nonneg_left zero_le_one
        _ ≤ D l ^ (i + 1) := by simpa only [pow_one] using pow_le_pow_right₀ (hD₀ l) hi₀
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have H := norm_iteratedFDeriv_comp_le (pricePhase_smooth v) (extendedPrice_smooth p a τ)
    (by exact_mod_cast le_top : (l : ℕ∞ω) ≤ ∞) u (C := (1 : ℝ)) (D := D l)
    (fun i _ => by rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact pricePhase_jet_le_one v hv i _) hInner
  rw [mul_one] at H
  exact H

private def normalizedExtendedPrice (p : Body.Calibration b) (a : Cell) (τ R : ℝ) (u : ℝ) : ℂ :=
  ((extendedPrice p a τ u / R : ℝ) : ℂ)

private theorem normalizedExtendedPrice_smooth (p : Body.Calibration b) (a : Cell) (τ R : ℝ) :
    ContDiff ℝ ∞ (normalizedExtendedPrice p a τ R) :=
  Complex.ofRealCLM.contDiff.comp ((extendedPrice_smooth p a τ).div_const R)

private theorem normalizedExtendedPrice_uniform (p : Body.Calibration b) {A : ℝ} (hA : 0 ≤ A) :
    ∃ K : ℕ → ℝ, (∀ l, 0 ≤ K l) ∧ ∀ (a : Cell), 0 < a.scaleIndex → ∀ τ R : ℝ,
      0 < R → a.scale ≤ A * R → relativeWidth p a τ ≤ 1 / 8 → ∀ l u,
      ‖iteratedDeriv l (normalizedExtendedPrice p a τ R) u‖ ≤ K l := by
  choose C hC hD using referencePower_compact.exists_bound_iteratedFDeriv referencePower_smooth
  let K (l : ℕ) := (6 * A) * C l
  refine ⟨K, fun l => mul_nonneg (mul_nonneg (by norm_num) hA) (hC l), ?_⟩
  intro a ha τ R hR hScale hε l u
  have hEq : normalizedExtendedPrice p a τ R = Complex.ofRealLI ∘ (fun z => extendedPrice p a τ z / R) := rfl
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, hEq, LinearIsometry.norm_iteratedFDeriv_comp_left _ (n := ∞)
      ((extendedPrice_smooth p a τ).div_const R).contDiffAt (by exact_mod_cast le_top),
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_div_const,
    extendedPrice_derivative, norm_div, norm_mul, norm_mul, Real.norm_of_nonneg hR.le,
    Real.norm_of_nonneg (mid_pos a).le, Real.norm_of_nonneg (pow_nonneg (relativeWidth_pos p a ha τ).le _)]
  have hε₀ := (relativeWidth_pos p a ha τ).le
  have hε₁ : relativeWidth p a τ ^ l ≤ 1 := pow_le_one₀ hε₀ (hε.trans (by norm_num))
  have hPow : ‖iteratedDeriv l referencePower (relativeWidth p a τ * u + 1)‖ ≤ C l := by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hD l l le_rfl _
  have hMid : a.mid / R ≤ 6 * A := by
    apply (div_le_iff₀ hR).2
    calc
      _ ≤ 6 * a.scale := midpoint_le_scale a ha
      _ ≤ 6 * (A * R) := mul_le_mul_of_nonneg_left hScale (by norm_num)
      _ = _ := by ring
  calc
    _ = a.mid / R * (relativeWidth p a τ ^ l * ‖iteratedDeriv l referencePower (relativeWidth p a τ * u + 1)‖) := by ring
    _ ≤ (6 * A) * (1 * C l) := mul_le_mul hMid (mul_le_mul hε₁ hPow (norm_nonneg _) zero_le_one)
      (mul_nonneg (pow_nonneg hε₀ _) (norm_nonneg _)) (mul_nonneg (by norm_num) hA)
    _ = K l := by rw [one_mul]

private def jetProduct (A B : ℕ → ℝ) (l : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * A i * B (l - i)

private theorem jetProduct_nonneg {A B : ℕ → ℝ} (hA : ∀ l, 0 ≤ A l) (hB : ∀ l, 0 ≤ B l) (l : ℕ) :
    0 ≤ jetProduct A B l := Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA i)) (hB _)

private theorem mul_jet_le (f g : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (A B : ℕ → ℝ) (u : ℝ) (l : ℕ) (hA : ∀ j, ‖iteratedDeriv j f u‖ ≤ A j)
    (hB : ∀ j, ‖iteratedDeriv j g u‖ ≤ B j) :
    ‖iteratedDeriv l (fun x => f x * g x) u‖ ≤ jetProduct A B l := by
  rw [iteratedDeriv_fun_mul ((hf.of_le (by exact_mod_cast le_top)).contDiffAt)
    ((hg.of_le (by exact_mod_cast le_top)).contDiffAt)]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [norm_mul, Complex.norm_natCast]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hA i) (Nat.cast_nonneg _)) (hB _)
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hA i)))

private def extendedMultiplier (p : Body.Calibration b) (a : Cell) (τ R : ℝ) (j : ℕ) (v u : ℝ) : ℂ :=
  normalizedExtendedPrice p a τ R u ^ j * pricePhase v (extendedPrice p a τ u)

private theorem extendedMultiplier_smooth (p : Body.Calibration b) (a : Cell) (τ R : ℝ) (j : ℕ) (v : ℝ) :
    ContDiff ℝ ∞ (extendedMultiplier p a τ R j v) :=
  ((normalizedExtendedPrice_smooth p a τ R).pow j).mul ((pricePhase_smooth v).comp (extendedPrice_smooth p a τ))

private theorem extendedMultiplier_uniform (p : Body.Calibration b) {A : ℝ} (hA : 0 ≤ A) :
    ∃ K : ℕ → ℝ, (∀ l, 0 ≤ K l) ∧ ∀ (a : Cell), 0 < a.scaleIndex → ∀ τ ≤ 1 / 2048,
      ∀ R > 0, a.scale ≤ A * R → relativeWidth p a τ ≤ 1 / 8 → ∀ j ≤ 2, ∀ v ∈ Icc (0 : ℝ) 1,
      ∀ l u, ‖iteratedDeriv l (extendedMultiplier p a τ R j v) u‖ ≤ K l := by
  obtain ⟨P, hP, hPrice⟩ := normalizedExtendedPrice_uniform p hA
  obtain ⟨Q, hQ, hPhase⟩ := phase_composition_uniform p
  let B (l : ℕ) := 1 + P l + jetProduct P P l
  have hB (l : ℕ) : 0 ≤ B l := add_nonneg (add_nonneg zero_le_one (hP l)) (jetProduct_nonneg hP hP l)
  refine ⟨jetProduct B Q, jetProduct_nonneg hB hQ, ?_⟩
  intro a ha τ hτ R hR hScale hε j hj v hv l u
  let f := normalizedExtendedPrice p a τ R
  have hf := normalizedExtendedPrice_smooth p a τ R
  have hF (i : ℕ) : ‖iteratedDeriv i f u‖ ≤ P i := hPrice a ha τ R hR hScale hε i u
  have hPower (i : ℕ) : ‖iteratedDeriv i (fun x => f x ^ j) u‖ ≤ B i := by
    interval_cases j
    · simp only [pow_zero]
      have hOne : ‖iteratedDeriv i (fun _ : ℝ => (1 : ℂ)) u‖ ≤ 1 := by
        cases i <;> simp [iteratedDeriv_const]
      exact hOne.trans (by dsimp [B]; linarith only [hP i, jetProduct_nonneg hP hP i])
    · simp only [pow_one]
      exact (hF i).trans (by dsimp [B]; linarith only [jetProduct_nonneg hP hP i])
    · simp only [pow_two]
      exact (mul_jet_le f f hf hf P P u i hF hF).trans (by dsimp [B]; linarith only [hP i])
  exact mul_jet_le (fun x => f x ^ j) (pricePhase v ∘ extendedPrice p a τ) (hf.pow j)
    ((pricePhase_smooth v).comp (extendedPrice_smooth p a τ)) B Q u l hPower
    (fun i => hPhase a ha τ hτ hε v hv i u)

private theorem extendedMultiplier_eq (p : Body.Calibration b) (a : Cell) (ha : 0 < a.scaleIndex)
    (τ R : ℝ) (hε : relativeWidth p a τ ≤ 1 / 8) (j : ℕ) (v : ℝ) {u : ℝ} (hu : |u| ≤ 3) :
    extendedMultiplier p a τ R j v u = scaledMultiplier p a τ R j v u := by
  rw [extendedMultiplier, normalizedExtendedPrice, pricePhase, extendedPrice_eq p a ha τ hε hu]
  rfl

/-- Every fixed scaled-energy derivative of the actual normalized late
multiplier is bounded uniformly on the doubled collar and for all pulse
parameters. The parameter `A` bounds the ratio of cell scale to `R`. -/
theorem scaledMultiplier_uniform (p : Body.Calibration b) {A : ℝ} (hA : 0 ≤ A) :
    ∃ K : ℕ → ℝ, (∀ l, 0 ≤ K l) ∧ ∀ (a : Cell), 0 < a.scaleIndex → ∀ τ ≤ 1 / 2048,
      ∀ R > 0, a.scale ≤ A * R → relativeWidth p a τ ≤ 1 / 8 → ∀ j ≤ 2, ∀ v ∈ Icc (0 : ℝ) 1,
      ∀ l u, |u| ≤ 2 → ‖iteratedDeriv l (scaledMultiplier p a τ R j v) u‖ ≤ K l := by
  obtain ⟨K, hK, h⟩ := extendedMultiplier_uniform p hA
  refine ⟨K, hK, fun a ha τ hτ R hR hScale hε j hj v hv l u hu => ?_⟩
  have he : extendedMultiplier p a τ R j v =ᶠ[𝓝 u] scaledMultiplier p a τ R j v := by
    filter_upwards [isOpen_lt continuous_abs continuous_const |>.mem_nhds (show |u| < (3 : ℝ) by linarith only [hu])] with x hx
    exact extendedMultiplier_eq p a ha τ R hε j v hx.le
  rw [← he.iteratedDeriv_eq l]
  exact h a ha τ hτ R hR hScale hε j hj v hv l u

end QG.Scalar.Binding.PressureLatePriceJets
