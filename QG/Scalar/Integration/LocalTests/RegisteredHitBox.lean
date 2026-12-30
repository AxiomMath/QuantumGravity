import QG.Scalar.Integration.LocalTests.RegisteredNearby

/-! The nearby test approaches one uniformly when sixteen specified slots
stay in a fixed position box. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel Scattering Canonical.RadialDelay
open private one_sub_prod_le_sum from QG.Scalar.Scattering.Delay.DelayMaskLimit

set_option autoImplicit false

/-- A single boxed sixteen-leg cluster bounds the complementary weight,
with no position restriction on the other legs. -/
theorem hitBox_weight (c : Constants) (g : Bump) {n : ℕ} (A : Finset (Fin n))
    (hA : A.card = 16) {R ε : ℝ} (hR : 0 ≤ R) (he : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, ∀ z : Position n, (∀ i ∈ A, ‖positionLeg z i‖ ≤ R) →
      1 - nearbyWeight c g D Finset.univ z ≤ ε := by
  let m := ((nearbyPairs A).card : ℝ)
  let η := ε / (m + 1)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hm' : 0 < m + 1 := by positivity
  have hη : 0 < η := div_pos he hm'
  have hNear : ∀ᶠ y in 𝓝 (0 : Space3), 1 - g.g y < η :=
    (continuous_const.sub g.g.continuous).continuousAt.eventually
      (Iio_mem_nhds (by simpa only [Pi.sub_apply, g.origin, sub_self] using hη))
  obtain ⟨δ, hδ, hNear⟩ := Metric.eventually_nhds_iff.mp hNear
  have hLength : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  let scale (D : ℝ) := 2 * Real.pi / (c.length * D)
  have hScale : Tendsto scale atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hLength)
  have hRadius : 0 < 2 * R + 1 := by positivity
  have hScaleNorm : Tendsto (fun D => ‖scale D‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hScale.norm
  filter_upwards [hScaleNorm.eventually (Iio_mem_nhds (div_pos hδ hRadius))] with D hD
  intro z hz
  have hSmall : ‖scale D‖ * (2 * R + 1) < δ := (lt_div_iff₀ hRadius).mp hD
  have hPair (p : Fin n × Fin n) (hp : p ∈ nearbyPairs A) :
      1 - delayPairWeight c g D p z ≤ η := by
    obtain ⟨_, hp₁, hp₂⟩ := Finset.mem_filter.mp hp
    have hDiff : ‖positionLeg z p.1 - positionLeg z p.2‖ ≤ 2 * R + 1 :=
      (norm_sub_le _ _).trans (by linarith only [hz _ hp₁, hz _ hp₂])
    apply le_of_lt
    apply hNear
    rw [dist_zero_right, norm_smul]
    exact (mul_le_mul_of_nonneg_left hDiff (norm_nonneg _)).trans_lt hSmall
  have hFactors (p : Fin n × Fin n) : 1 - delayPairWeight c g D p z ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (g.bounds _).2, sub_le_self _ (g.bounds _).1⟩
  have hCluster : 1 - nearbyCluster c g D A z ≤ ε := by
    calc
      _ = 1 - ∏ p ∈ nearbyPairs A, (1 - (1 - delayPairWeight c g D p z)) := by
        simp only [nearbyCluster, sub_sub_cancel]
      _ ≤ ∑ p ∈ nearbyPairs A, (1 - delayPairWeight c g D p z) :=
        one_sub_prod_le_sum _ hFactors
      _ ≤ ∑ _p ∈ nearbyPairs A, η := Finset.sum_le_sum hPair
      _ = m * η := by simp [m, nsmul_eq_mul]
      _ ≤ (m + 1) * η := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le
      _ = ε := by dsimp only [η]; field_simp
  have hSelected : A ∈ (Finset.univ : Finset (Fin n)).powersetCard 16 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA⟩
  have hOuter (B : Finset (Fin n)) : 1 - nearbyCluster c g D B z ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (nearbyCluster_bounds c g D B z).2,
      sub_le_self _ (nearbyCluster_bounds c g D B z).1⟩
  simp only [nearbyWeight, sub_sub_cancel]
  refine le_trans ?_ hCluster
  simpa only [Finset.prod_singleton] using
    (Finset.prod_le_prod_of_subset_of_le_one₀ (f := fun B => 1 - nearbyCluster c g D B z)
      (Finset.singleton_subset_iff.mpr hSelected) (fun B _ => (hOuter B).1)
      (fun B _ _ => (hOuter B).2))

/-- The (L^2) error of the complementary multiplier is controlled by its
uniform box error and the (L^2) tail outside that box. -/
theorem hitBox_bound (c : Constants) (g : Bump) {n : ℕ} (A : Finset (Fin n))
    (hA : A.card = 16) {R ε : ℝ} (hR : 0 ≤ R) (he : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, ∀ u v : Lp ℂ 2 (volume : Measure (Position n)),
      (⇑v =ᵐ[volume] {z : Position n | ∀ i ∈ A, ‖positionLeg z i‖ ≤ R}.indicator ⇑u) →
      ‖u - nearbyMultiplier c g D Finset.univ u‖ ≤ ε * ‖u‖ + ‖u - v‖ := by
  filter_upwards [hitBox_weight c g A hA hR he] with D hBox
  intro u v hv
  let M := nearbyMultiplier c g D (Finset.univ : Finset (Fin n))
  let B := {z : Position n | ∀ i ∈ A, ‖positionLeg z i‖ ≤ R}
  let b (z : Position n) := 1 - nearbyWeight c g D Finset.univ z
  have hb (z : Position n) : b z ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (nearbyWeight_bounds c g D Finset.univ z).2,
      sub_le_self _ (nearbyWeight_bounds c g D Finset.univ z).1⟩
  have hRead (w : Lp ℂ 2 (volume : Measure (Position n))) :
      ⇑(w - M w) =ᵐ[volume] fun z => (b z : ℂ) * w z := by
    filter_upwards [Lp.coeFn_sub w (M w), nearbyMultiplier_ae c g D Finset.univ w] with z hSub hM
    change M w z = _ at hM
    rw [hSub]
    change w z - M w z = _
    rw [hM]
    simp only [b, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
  have hInside : ‖v - M v‖ ≤ ε * ‖u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hRead v, hv] with z h₁ h₂
    change v z = B.indicator ⇑u z at h₂
    rw [h₁, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb z).1, h₂]
    by_cases hz : z ∈ B
    · rw [Set.indicator_of_mem hz]
      exact mul_le_mul_of_nonneg_right (hBox z hz) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hz, norm_zero, mul_zero]
      exact mul_nonneg he.le (norm_nonneg _)
  have hOutside : ‖(u - v) - M (u - v)‖ ≤ ‖u - v‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hRead (u - v)] with z hz
    rw [hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb z).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb z).2
  change ‖u - M u‖ ≤ _
  calc
    _ = ‖(v - M v) + ((u - v) - M (u - v))‖ := by rw [map_sub]; congr 1; abel
    _ ≤ ‖v - M v‖ + ‖(u - v) - M (u - v)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hInside hOutside


end QG.Scalar.Integration.RegisteredNearby
