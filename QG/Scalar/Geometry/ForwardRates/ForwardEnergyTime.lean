import QG.Scalar.Geometry.Radial.Evolution.RadialForwardDifference
import QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalNormSix
import QG.Scalar.Geometry.MassVariation.MassRayFreeRates

/-! A time continuity criterion in the original weighted free energy coordinates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow
open private xNorm_interp_two from QG.Scalar.Geometry.Flow.ScaleInterpolation
open private radial_normAmp_eq_integral_sq from QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalNormSix

set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

/-- At degree zero, the physical velocity and configuration gradient
recover the full Fourier energy. No undifferentiated configuration occurs. -/
theorem radial_physical_energy_zero {w : Amp} (hw : SmoothEnergy w) :
    (∑ c : Component, (lpNorm (velocity w c) 2 volume ^ 2 +
      ∑ i : Axis, lpNorm (partialD (position w c) i) 2 volume ^ 2)) =
        2 * xNorm 0 w ^ 2 := by
  have hWeight : xWeight 0 w = w := by funext k; simp [xWeight, weightedAmp]
  have hAm : Amplitude w := hWeight ▸ hw 0
  have hDegree (c : Component) :=
    radial_free_physical_energy_degree hw c 0
  simp only [Finset.univ_unique, Finset.sum_singleton, List.ofFn_zero, spatialDerivative,
    List.foldr_nil] at hDegree
  let F (c : Component) (k : Space3) := ‖w k c‖ ^ 2
  have hInt (c : Component) : Integrable (F c) := (hAm.1 c).integrable_norm_pow (by decide)
  have hn (c : Component) : Integrable (fun k => F c (-k)) :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable (hInt c)
  simp_rw [hDegree]
  simp only [realMate, Complex.norm_conj, Nat.mul_zero, pow_zero, one_mul]
  change (∑ c, ∫ k, F c k + F c (-k)) = 2 * xNorm 0 w ^ 2
  simp_rw [integral_add (hInt _) (hn _), integral_neg_eq_self, ← two_mul]
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun c _ => hInt c),
    xNorm, hWeight, radial_normAmp_eq_integral_sq hAm, Real.sq_sqrt]
  · rfl
  · exact integral_nonneg fun k => Finset.sum_nonneg fun c _ => sq_nonneg _

/-- Strong continuity at energy order zero and a uniform order-six
bound give strong continuity at order five, on any set of dates. -/
theorem radial_forward_orderFive_of_orderZero {K : Set ℝ} {f : ℝ → Amp} {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ t ∈ K, SmoothEnergy (f t))
    (hSix : ∀ t u, t ∈ K → u ∈ K → xNorm 6 (f u - f t) ≤ B)
    (hZero : ∀ t ∈ K, Tendsto (fun u => xNorm 0 (f u - f t)) (𝓝[K] t) (𝓝 0)) :
    ContinuousOn (fun t => coordinates 5 (f t)) K := by
  intro t ht
  let w (u : ℝ) := f u - f t
  have hRelax (n : ℕ) (u : ℝ) (hu : u ∈ K) (hn : n ≤ 6) : xNorm n (w u) ≤ B :=
    (lower_X hn (x_sub (hf u hu 6) (hf t ht 6))).2.trans (hSix t u ht hu)
  have hSmooth (u : ℝ) (hu : u ∈ K) : SmoothEnergy (w u) :=
    fun m => x_sub (hf u hu m) (hf t ht m)
  have hMember : ∀ᶠ u in 𝓝[K] t, u ∈ K := self_mem_nhdsWithin
  have step (m n : ℕ)
      (hInt : ∀ u ∈ K, xNorm m (w u) ^ 2 ≤ xNorm n (w u) * B)
      (h : Tendsto (fun u => xNorm n (w u)) (𝓝[K] t) (𝓝 0)) :
      Tendsto (fun u => xNorm m (w u)) (𝓝[K] t) (𝓝 0) := by
    have hUpper : Tendsto (fun u => Real.sqrt (xNorm n (w u) * B)) (𝓝[K] t) (𝓝 0) := by
      have hMul : Tendsto (fun u => xNorm n (w u) * B) (𝓝[K] t) (𝓝 0) := by
        simpa only [zero_mul] using h.mul (tendsto_const_nhds (x := B))
      have hSqrt := Real.continuous_sqrt.continuousAt (x := 0) |>.tendsto.comp hMul
      change Tendsto (fun u => Real.sqrt (xNorm n (w u) * B)) _ (𝓝 (Real.sqrt 0)) at hSqrt
      simpa only [Real.sqrt_zero] using hSqrt
    refine squeeze_zero' (.of_forall fun _ => xNorm_nonneg _ _) (hMember.mono ?_) hUpper
    intro u hu
    apply (sq_le_sq₀ (xNorm_nonneg _ _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (mul_nonneg (xNorm_nonneg _ _) hB)]
    exact hInt u hu
  have h3 := step 3 0 (fun u hu => by
    have h0 : normAmp (w u) = xNorm 0 (w u) := by
      unfold xNorm
      congr 1
      funext k
      simp [xWeight, weightedAmp]
    rw [← h0]
    exact (xNorm_interp_two (m := 3) (hSmooth u hu)).trans
      (mul_le_mul_of_nonneg_left (hRelax 6 u hu (by decide)) (by rw [h0]; exact xNorm_nonneg 0 (w u))))
    (hZero t ht)
  have h4 := step 4 3 (fun u hu => (radial_forward_xNorm_adjacent 3 (hSmooth u hu)).trans
    (mul_le_mul_of_nonneg_left (hRelax 5 u hu (by decide)) (xNorm_nonneg _ _))) h3
  have h5 := step 5 4 (fun u hu => (radial_forward_xNorm_adjacent 4 (hSmooth u hu)).trans
    (mul_le_mul_of_nonneg_left (hRelax 6 u hu (by decide)) (xNorm_nonneg _ _))) h4
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h5
  filter_upwards [self_mem_nhdsWithin (s := K) (a := t)] with u hu
  rw [dist_eq_norm, ← coordinates_sub (hf u hu 5) (hf t ht 5)]
  exact coordinates_norm_le_xNorm (x_sub (hf u hu 5) (hf t ht 5))

/-- A common Lipschitz increment estimate on the projected physical
rows gives the free order-five distance test. -/
theorem radial_forward_orderFive_of_physical_increments {K : Set ℝ} {f : ℝ → Amp}
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hf : ∀ t ∈ K, SmoothEnergy (f t))
    (hSix : ∀ t u, t ∈ K → u ∈ K → xNorm 6 (f u - f t) ≤ B)
    (hRows : ∀ t u, t ∈ K → u ∈ K → ∀ c,
      lpNorm (velocity (f u - f t) c) 2 volume ≤ C * |u-t| ∧
      ∀ i, lpNorm (partialD (position (f u - f t) c) i) 2 volume ≤ C * |u-t|) :
    ContinuousOn (fun t => coordinates 5 (f t)) K := by
  apply radial_forward_orderFive_of_orderZero hB hf hSix
  intro t ht
  let D : ℝ := Real.sqrt (Fintype.card Component * (1 + Fintype.card Axis) : ℝ)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hUpper : Tendsto (fun u => (D * C) * |u-t|) (𝓝[K] t) (𝓝 0) := by
    have hF : Continuous (fun u : ℝ => (D * C) * |u-t|) :=
      continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const))
    have h := hF.continuousWithinAt (s := K) (x := t)
    change Tendsto (fun u : ℝ => (D * C) * |u-t|) (𝓝[K] t) (𝓝 ((D * C) * |t-t|)) at h
    simpa only [sub_self, abs_zero, mul_zero] using h
  refine squeeze_zero' (.of_forall fun _ => xNorm_nonneg _ _) ?_ hUpper
  filter_upwards [self_mem_nhdsWithin (s := K) (a := t)] with u hu
  let E := C * |u-t|
  have hE : 0 ≤ E := mul_nonneg hC (abs_nonneg _)
  have hV (c : Component) : lpNorm (velocity (f u - f t) c) 2 volume ^ 2 ≤ E ^ 2 :=
    pow_le_pow_left₀ lpNorm_nonneg (hRows t u ht hu c).1 _
  have hQ (c : Component) :
      (∑ i : Axis, lpNorm (partialD (position (f u - f t) c) i) 2 volume ^ 2) ≤
        Fintype.card Axis * E ^ 2 :=
    (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ lpNorm_nonneg ((hRows t u ht hu c).2 i) _).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, E])
  have hSum := Finset.sum_le_sum (s := Finset.univ) fun c _ => add_le_add (hV c) (hQ c)
  rw [radial_physical_energy_zero (fun m => x_sub (hf u hu m) (hf t ht m))] at hSum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hSum
  apply (sq_le_sq₀ (xNorm_nonneg _ _) (mul_nonneg (mul_nonneg hD hC) (abs_nonneg _))).mp
  rw [mul_assoc D C, mul_pow, Real.sq_sqrt (by positivity)]
  change _ ≤ _ * E ^ 2
  nlinarith only [hSum, sq_nonneg (xNorm 0 (f u - f t))]

end QG.Scalar.Geometry.Dirichlet
