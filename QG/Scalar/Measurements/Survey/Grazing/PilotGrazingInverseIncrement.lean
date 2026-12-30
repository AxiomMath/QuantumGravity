import QG.Scalar.Geometry.Flow.AmplitudeCurve
import QG.Scalar.Geometry.Flow.WordNorm

/-! The full inverse-momentum norm of a Hamiltonian increment. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter MeasureTheory
open QG.ScalarModel QG.Boson QG.Canonical.BH.RegularFlow QG.Scalar.Geometry Set
open Geometry.Dirichlet
open scoped ENNReal Topology
open private xWeight_zero_eq packed_weighted from QG.Scalar.Geometry.Flow.AmplitudeCurve
open private mulAmp mulPhase_apply from QG.Scalar.Geometry.Flow.CutFlowMultiplier

set_option autoImplicit false
set_option maxHeartbeats 1500000

private def truncatedInverse (N : ℕ) (k : Space3) : ℝ := min (N : ℝ) ‖k‖⁻¹

private theorem truncatedInverse_measurable (N : ℕ) : Measurable (truncatedInverse N) :=
  measurable_const.min measurable_norm.inv

private theorem truncatedInverse_nonneg (N : ℕ) (k : Space3) : 0 ≤ truncatedInverse N k :=
  le_min (Nat.cast_nonneg _) (inv_nonneg.mpr (norm_nonneg _))

private theorem truncatedInverse_bound (N : ℕ) (k : Space3) : |truncatedInverse N k| ≤ N := by
  rw [abs_of_nonneg (truncatedInverse_nonneg N k)]
  exact min_le_left _ _

private def inversePhase (N : ℕ) : Phase →L[ℝ] Phase :=
  mulPhase (Complex.continuous_ofReal.measurable.comp (truncatedInverse_measurable N))
    (fun k => by
      simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using truncatedInverse_bound N k)

private theorem inversePhase_apply (N : ℕ) {v : Amp} (hv : X 0 v) :
    inversePhase N (coordinates 0 v) = coordinates 0 (weightedAmp v (truncatedInverse N)) := by
  rw [inversePhase, mulPhase_apply _ _ hv]
  have h : mulAmp (Complex.ofReal ∘ truncatedInverse N) v = weightedAmp v (truncatedInverse N) := by
    funext k i
    simp only [mulAmp, weightedAmp, Function.comp_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [h]

private theorem truncatedInverse_X (N : ℕ) {v : Amp} (hv : X 0 v) :
    X 0 (weightedAmp v (truncatedInverse N)) := by
  simpa only [X, xWeight_zero_eq] using (weighted_amplitude_of_X hv (truncatedInverse_measurable N)
    (fun k => by simpa only [pow_zero, mul_one] using truncatedInverse_bound N k)).1

private theorem truncatedInverse_velocity (N : ℕ) {v : Amp} (hv : X 0 v) :
    normAmp (weightedAmp (vectorField v) (truncatedInverse N)) ≤ normAmp v := by
  let w (k : Space3) := truncatedInverse N k * ‖k‖
  have hw : Measurable w := (truncatedInverse_measurable N).mul measurable_norm
  have hBound (k : Space3) : |w k| ≤ 1 * bracket k ^ 0 := by
    rw [show w k = truncatedInverse N k * ‖k‖ from rfl,
      abs_of_nonneg (mul_nonneg (truncatedInverse_nonneg N k) (norm_nonneg k)), pow_zero, mul_one]
    calc
      _ ≤ ‖k‖⁻¹ * ‖k‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      _ ≤ 1 := by by_cases h : ‖k‖ = 0 <;> simp [h]
  obtain ⟨hwv, hNorm⟩ := weighted_amplitude_of_X hv hw hBound
  have he : weightedAmp (vectorField v) (truncatedInverse N) = (-Complex.I) • weightedAmp v w := by
    funext k i
    simp only [vectorField, weightedAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul, w, Complex.ofReal_mul]
    ring
  rw [he, ← ampLp_norm (amplitude_smul _ hwv), ampLp_smul _ hwv, norm_smul,
    norm_neg, Complex.norm_I, one_mul, ampLp_norm hwv]
  simpa only [xNorm_zero_eq_normAmp, one_mul] using hNorm

private theorem amplitude_of_inverse_truncations {v : Amp} (hv : X 0 v) {B : ℝ}
    (hB : ∀ N : ℕ, normAmp (weightedAmp v (truncatedInverse N)) ≤ B) :
    Amplitude (weightedAmp v (fun k => ‖k‖⁻¹)) ∧
      normAmp (weightedAmp v (fun k => ‖k‖⁻¹)) ≤ B := by
  let J := weightedAmp v (fun k => ‖k‖⁻¹)
  let JN (N : ℕ) := weightedAmp v (truncatedInverse N)
  have hvA : Amplitude v := by simpa only [X, xWeight_zero_eq] using hv
  have hJN (N : ℕ) : Amplitude (JN N) := by
    simpa only [JN, X, xWeight_zero_eq] using truncatedInverse_X N hv
  have hMeas : AEStronglyMeasurable (packFrame J) volume := by
    rw [show J = weightedAmp v (fun k => ‖k‖⁻¹) from rfl, packed_weighted]
    exact measurable_norm.inv.aestronglyMeasurable.smul (packFrame_memLp _ hvA).aestronglyMeasurable
  have hCut (N : ℕ) : eLpNorm (packFrame (JN N)) 2 volume ≤ ENNReal.ofReal B := by
    rw [← eLpNorm_congr_ae (packFrame_memLp _ (hJN N)).coeFn_toLp, ← Lp.enorm_def, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    have hn := hB N
    rw [← ampLp_norm (hJN N)] at hn
    simpa only [ampLp, dite_eq_left (hJN N)] using hn
  have hLim : ∀ᵐ k ∂volume, Tendsto (fun N => packFrame (JN N) k) atTop (𝓝 (packFrame J k)) := by
    refine Eventually.of_forall fun k => tendsto_const_nhds.congr' ?_
    refine (eventually_ge_atTop ⌈‖k‖⁻¹⌉₊).mono fun N hN => ?_
    have h := (Nat.le_ceil (‖k‖⁻¹)).trans (Nat.cast_le.mpr hN)
    simp only [JN, J, packed_weighted, truncatedInverse, min_eq_right h]
  have hNorm := Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hCut)
    (fun N => (packFrame_memLp _ (hJN N)).aestronglyMeasurable) hMeas hLim
  have hMem : MemLp (packFrame J) 2 volume := hNorm.trans_lt ENNReal.ofReal_lt_top
  have hJ : Amplitude J :=
    ⟨fun i => (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) i).comp_memLp' hMem,
      hvA.2.mono fun k hk => by
        simpa only [J, weightedAmp, Complex.coe_smul] using screen_smul ((‖k‖⁻¹ : ℝ) : ℂ) hk⟩
  refine ⟨hJ, ?_⟩
  change normAmp J ≤ B
  rw [← ampLp_norm hJ]
  simp only [ampLp, dite_eq_left hJ, Lp.norm_def]
  rw [eLpNorm_congr_ae (packFrame_memLp _ hJ).coeFn_toLp]
  have hB₀ := (Real.sqrt_nonneg _).trans (hB 0)
  simpa only [ENNReal.toReal_ofReal hB₀] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm

/-- The Hamiltonian symbol absorbs the inverse momentum in the time increment.
The bound is uniform down to zero momentum and uses the order-zero norm of the velocity input. -/
theorem pilotGrazingInverse_increment {a b : ℝ} {f g : ℝ → Amp} {M : ℝ}
    (hs : ∀ t ∈ Icc a b, X 0 (f t))
    (hg : ∀ t ∈ Icc a b, X 2 (g t) ∧ normAmp (g t) ≤ M)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt (coordinates 0 ∘ f)
      (coordinates 0 (vectorField (g t))) (Icc a b) t)
    (t s : ℝ) (ht : t ∈ Icc a b) (hu : s ∈ Icc a b) :
    let J := weightedAmp (f t - f s) (fun k => ‖k‖⁻¹)
    Amplitude J ∧ normAmp J ≤ Real.sqrt (Fintype.card Component) * M * |t-s| := by
  have hDiff := x_sub (hs t ht) (hs s hu)
  apply amplitude_of_inverse_truncations hDiff
  intro N
  let F (u : ℝ) := inversePhase N (coordinates 0 (f u))
  let V (u : ℝ) := inversePhase N (coordinates 0 (vectorField (g u)))
  have hDeriv (u : ℝ) (h : u ∈ Icc a b) : HasDerivWithinAt F (V u) (Icc a b) u :=
    (inversePhase N).hasFDerivAt.comp_hasDerivWithinAt u (hd u h)
  have hVelocity (u : ℝ) (h : u ∈ Icc a b) : ‖V u‖ ≤ M := by
    obtain ⟨hv, hb⟩ := hg u h
    have hx := vectorField_X0 hv
    change ‖inversePhase N (coordinates 0 (vectorField (g u)))‖ ≤ M
    rw [inversePhase_apply N hx]
    refine (coordinates_norm_le_xNorm (truncatedInverse_X N hx)).trans ?_
    rw [xNorm_zero_eq_normAmp]
    exact (truncatedInverse_velocity N (lower_X (by decide : 0 ≤ 2) hv).1).trans hb
  have hStep : ‖F t - F s‖ ≤ M * |t-s| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hDeriv hVelocity hu ht
  have hEq : F t - F s = coordinates 0 (weightedAmp (f t - f s) (truncatedInverse N)) := by
    dsimp only [F]
    rw [← map_sub, ← coordinates_sub (hs t ht) (hs s hu), inversePhase_apply N hDiff]
  rw [hEq] at hStep
  have hNorm := xNorm_le_coordinates (truncatedInverse_X N hDiff)
  rw [xNorm_zero_eq_normAmp] at hNorm
  rw [mul_assoc]
  exact hNorm.trans (mul_le_mul_of_nonneg_left hStep (Real.sqrt_nonneg _))

end QG.Scalar.Measurements.Stations
