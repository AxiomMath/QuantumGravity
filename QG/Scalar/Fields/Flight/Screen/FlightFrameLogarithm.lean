import QG.Scalar.Fields.Flight.Columns.FlightFrameOrbit
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

open Filter
open scoped Topology BoundedContinuousFunction

set_option maxHeartbeats 1100000 in
theorem flight_frame_logarithm {I : Set ℝ} (hI : IsOpen I)
    {f : ℝ → Space3 →ᵇ ℝ} (hf : ∀ t ∈ I, DifferentiableAt ℝ f t)
    {δ : ℝ} (hδ : 0 < δ) (hMin : ∀ t ∈ I, ∀ x, δ ≤ 1+f t x) :
    ∃ g : ℝ → Space3 →ᵇ ℝ, ∀ t ∈ I, DifferentiableAt ℝ g t ∧
      (∀ x, g t x = Real.log (1+f t x)) ∧ ‖deriv g t‖ ≤ δ⁻¹ * ‖deriv f t‖ := by
  let p (t : ℝ) (x : Space3) := max δ (1 + f t x)
  have hp (t : ℝ) : Continuous (p t) :=
    continuous_const.max (continuous_const.add (f t).continuous)
  have hpLower (t : ℝ) (x : Space3) : δ ≤ p t x := le_max_left _ _
  have hpPos (t : ℝ) (x : Space3) : 0 < p t x := hδ.trans_le (hpLower t x)
  have hpUpper (t : ℝ) (x : Space3) : p t x ≤ δ + (1 + ‖f t‖) := by
    have hx := (f t).norm_coe_le_norm x
    rw [Real.norm_eq_abs] at hx
    exact max_le (le_add_of_nonneg_right (by positivity))
      ((add_le_add le_rfl ((le_abs_self _).trans hx)).trans (le_add_of_nonneg_left hδ.le))
  have hLogNorm (t : ℝ) (x : Space3) : ‖Real.log (p t x)‖ ≤ δ + (1 + ‖f t‖) + δ⁻¹ := by
    rw [Real.norm_eq_abs, abs_le]
    have hInv := inv_anti₀ hδ (hpLower t x)
    constructor
    · linarith only [Real.neg_inv_le_log (hpPos t x).le, hInv, hδ, norm_nonneg (f t)]
    · linarith only [Real.log_le_self (hpPos t x).le, hpUpper t x, inv_nonneg.mpr hδ.le]
  let g (t : ℝ) : Space3 →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => Real.log (p t x)) ((hp t).log fun x => (hpPos t x).ne')
      (δ + (1 + ‖f t‖) + δ⁻¹) (hLogNorm t)
  have hg (t : ℝ) (ht : t ∈ I) (x : Space3) : g t x = Real.log (1 + f t x) := by
    change Real.log (max δ (1 + f t x)) = _
    rw [max_eq_right (hMin t ht x)]

  let K := (δ⁻¹)^2
  have hK : 0 ≤ K := sq_nonneg _
  have hTaylor {a b : ℝ} (ha : δ ≤ a) (hb : δ ≤ b) :
      |Real.log b - Real.log a - a⁻¹ * (b-a)| ≤ K * (b-a)^2 := by
    have ha₀ := hδ.trans_le ha
    have hb₀ := hδ.trans_le hb
    have hUp : Real.log b - Real.log a ≤ a⁻¹ * (b-a) := by
      calc
        _ = Real.log (b/a) := (Real.log_div hb₀.ne' ha₀.ne').symm
        _ ≤ b/a - 1 := Real.log_le_sub_one_of_pos (div_pos hb₀ ha₀)
        _ = _ := by field_simp [ha₀.ne']
    have hLo : (b-a)/b ≤ Real.log b - Real.log a := by
      have h := Real.log_le_sub_one_of_pos (div_pos ha₀ hb₀)
      rw [Real.log_div ha₀.ne' hb₀.ne'] at h
      calc
        _ = -(a/b - 1) := by field_simp [hb₀.ne']; ring
        _ ≤ _ := by linarith only [h]
    rw [abs_of_nonpos (sub_nonpos.mpr hUp), neg_sub]
    calc
      _ ≤ a⁻¹ * (b-a) - (b-a)/b := sub_le_sub_left hLo _
      _ = (a⁻¹ * b⁻¹) * (b-a)^2 := by field_simp [ha₀.ne', hb₀.ne']
      _ ≤ _ := by
        rw [show K = δ⁻¹ * δ⁻¹ from pow_two _]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (inv_anti₀ hδ ha) (inv_anti₀ hδ hb)
            (inv_nonneg.mpr hb₀.le) (inv_nonneg.mpr hδ.le)) (sq_nonneg _)

  refine ⟨g, ?_⟩
  intro t ht
  let r : Space3 →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => (p t x)⁻¹) ((hp t).inv₀ fun x => (hpPos t x).ne') δ⁻¹ (fun x => by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (hpPos t x).le)]
        exact inv_anti₀ hδ (hpLower t x))
  have hr (x : Space3) : r x = (1+f t x)⁻¹ := by
    change (max δ (1+f t x))⁻¹ = _
    rw [max_eq_right (hMin t ht x)]
  have hRemainder (s : ℝ) (hs : s ∈ I) :
      ‖g s - g t - r * (f s - f t)‖ ≤ K * ‖f s - f t‖^2 := by
    apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    intro x
    have hx := (f s - f t).norm_coe_le_norm x
    rw [BoundedContinuousFunction.sub_apply, Real.norm_eq_abs] at hx
    have he : (1 + f s x) - (1 + f t x) = f s x - f t x := by ring
    have hPoint := hTaylor (hMin t ht x) (hMin s hs x)
    rw [he] at hPoint
    simp only [BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.mul_apply,
      Real.norm_eq_abs, hg s hs x, hg t ht x, hr x]
    refine hPoint.trans (mul_le_mul_of_nonneg_left ?_ hK)
    rw [← sq_abs (f s x - f t x)]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2

  have hF := (hf t ht).hasDerivAt
  let Q (s : ℝ) := g s - r * f s
  have hQ : HasDerivAt Q 0 t := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨A, _, hRate⟩ := hF.isBigO_sub.exists_pos
    have hDiff : ContinuousAt (fun s => f s - f t) t :=
      (hf t ht).continuousAt.sub continuousAt_const
    have hLim : Tendsto (fun s => K * A * ‖f s-f t‖) (𝓝 t) (𝓝 0) := by
      simpa only [sub_self, norm_zero, mul_zero] using (hDiff.norm.const_mul (K * A)).tendsto
    filter_upwards [hI.mem_nhds ht, hRate.bound, hLim.eventually_lt_const hε] with s hs hSize hSmall
    calc
      _ = ‖g s - g t - r * (f s-f t)‖ := by
        simp only [Q, smul_zero, sub_zero, mul_sub]
        congr 1
        abel
      _ ≤ K * ‖f s-f t‖^2 := hRemainder s hs
      _ = (K * ‖f s-f t‖) * ‖f s-f t‖ := by ring
      _ ≤ (K * ‖f s-f t‖) * (A * ‖s-t‖) :=
        mul_le_mul_of_nonneg_left hSize (mul_nonneg hK (norm_nonneg _))
      _ = (K * A * ‖f s-f t‖) * ‖s-t‖ := by ring
      _ ≤ ε * ‖s-t‖ := mul_le_mul_of_nonneg_right hSmall.le (norm_nonneg _)
  have hAdd := hQ.add (hF.const_mul r)
  change HasDerivAt (fun s => (g s - r * f s) + r * f s) (0 + r * deriv f t) t at hAdd
  have hDer : HasDerivAt g (r * deriv f t) t := by
    simpa only [sub_add_cancel, zero_add] using hAdd
  refine ⟨hDer.differentiableAt,hg t ht,?_⟩
  rw [hDer.deriv]
  have hNorm : ‖r‖ ≤ δ⁻¹ := by
    apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    intro x
    rw [hr,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hδ.trans_le (hMin t ht x)))]
    exact inv_anti₀ hδ (hMin t ht x)
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _))

end QG.Scalar.Fields
