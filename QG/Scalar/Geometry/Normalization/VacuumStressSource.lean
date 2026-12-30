import QG.Scalar.Geometry.Normalization.VacuumRootEnergy

/-! The exact regularized source and its compact mass control. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology ENNReal

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry

open private partialD_fourth from QG.Scalar.Geometry.MassVariation.MassRayConformalPolynomial
open private grad2_continuous from QG.Geometry.Hamiltonian.BulkContinuity

/-- Division-free input, exact source for the regularized stress. -/
theorem regularized_vacuum_source_eq {h : Function3} (hs : ContDiff ℝ 2 h)
    (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    {ε : ℝ} (hε : 0 < ε) (i : Axis) (x : Space3) :
    let u : Function3 := fun y => (h y + ε) ^ ((4 : ℝ)⁻¹)
    partialD u i x * grad2 u x = ε * partialD h i x * grad2 h x / (16 * u x ^ 10) := by
  let u : Function3 := fun y => (h y + ε) ^ ((4 : ℝ)⁻¹)
  have huPos (y : Space3) : 0 < u y :=
    Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (hn y) hε) _
  have hu4 : (fun y => u y ^ 4) = fun y => h y + ε := by
    funext y
    change ((h y + ε) ^ ((4 : ℝ)⁻¹)) ^ (4 : ℕ) = h y + ε
    rw [← Real.rpow_natCast, show (↑(4 : ℕ) : ℝ) = 4 by norm_num,
      ← Real.rpow_mul (add_nonneg (hn y) hε.le), inv_mul_cancel₀ (by norm_num : (4 : ℝ) ≠ 0),
      Real.rpow_one]
  obtain ⟨hu, hΔu⟩ := fourth_root_regularized_laplacian hs hn he hε
  have hd : partialD h i x = 4 * u x ^ 3 * partialD u i x := by
    have hShift : partialD h i x = partialD (fun y => h y + ε) i x := by
      simp [partialD, fderiv_add_const]
    rw [hShift, ← hu4, partialD_fourth (hu.differentiable (by decide) x) i]
  change partialD u i x * grad2 u x = ε * partialD h i x * grad2 h x / (16 * u x ^ 10)
  have hΔ : grad2 u x = ε * grad2 h x / (4 * u x^7) := (hΔu x).1
  rw [hΔ, hd]
  generalize hUx : u x = U
  have hU : 0 < U := hUx ▸ huPos x
  field_simp [hU.ne']
  ring

/-- A compact test sees at most the root-gradient supremum on its
support times the regularized Laplacian mass and its supremum norm. -/
theorem regularized_vacuum_source_pairing_bound {h φ χ : Function3} (hs : ContDiff ℝ 2 h)
    (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    {K : Set Space3} (hK : IsCompact K) (hφ : Continuous φ) (hφK : tsupport φ ⊆ K)
    (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ) (hχn : ∀ x, 0 ≤ χ x)
    (hχK : ∀ x ∈ K, χ x = 1) {ε : ℝ} (hε : 0 < ε)
    {M B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hM : ∀ x, ‖(h x + ε) ^ ((4 : ℝ)⁻¹)‖ ≤ M)
    (hφB : ∀ x ∈ K, ‖φ x‖ ≤ B)
    (i : Axis) (hGi : ∀ x ∈ K, ‖vacuumRootGradient h i x‖ ≤ D) :
    let u : Function3 := fun y => (h y + ε) ^ ((4 : ℝ)⁻¹)
    ‖∫ x, (partialD u i x * grad2 u x) * φ x‖ ≤ (D * B) * (M * ∫ x, ‖grad2 χ x‖) := by
  let u : Function3 := fun y => (h y + ε) ^ ((4 : ℝ)⁻¹)
  obtain ⟨hu, hΔhu⟩ := fourth_root_regularized_laplacian hs hn he hε
  have hΔu (x : Space3) : 0 ≤ grad2 u x := (hΔhu x).2
  have hm := grad2_local_mass_le hu hχ hχc hK hχK hχn hΔu hM
  let F : Function3 := fun x => (partialD u i x * grad2 u x) * φ x
  have hCont : Continuous F :=
    ((partialD_continuous (hu.of_le (by decide)) i).mul (grad2_continuous hu)).mul hφ
  have hE : K.indicator F = F := by
    funext x
    by_cases hx : x ∈ K
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      have hzero : φ x = 0 := image_eq_zero_of_notMem_tsupport (hx ∘ @hφK x)
      simp [F, hzero]
  have hIb : IntegrableOn (fun x => (D * B) * grad2 u x) K :=
    ((continuous_const.mul (grad2_continuous hu)).continuousOn.integrableOn_compact hK)
  have hI : IntegrableOn (fun x => ‖F x‖) K :=
    hCont.norm.continuousOn.integrableOn_compact hK
  have hpt (x : Space3) (hx : x ∈ K) : ‖F x‖ ≤ (D * B) * grad2 u x := by
    simp only [F, norm_mul, Real.norm_of_nonneg (hΔu x)]
    rw [mul_right_comm _ (grad2 u x)]
    apply mul_le_mul_of_nonneg_right _ (hΔu x)
    exact mul_le_mul ((norm_regularized_root_partialD_le (hs.of_le (by decide)) hn hε i x).trans
      (hGi x hx)) (hφB x hx) (norm_nonneg _) hD
  have hNorm : ‖∫ x, F x‖ ≤ ∫ x in K, ‖F x‖ := by
    calc
      ‖∫ x, F x‖ = ‖∫ x in K, F x‖ := by rw [← integral_indicator hK.measurableSet, hE]
      _ ≤ ∫ x in K, ‖F x‖ := norm_integral_le_integral_norm _
  calc
    ‖∫ x, F x‖ ≤ ∫ x in K, ‖F x‖ := hNorm
    _ ≤ ∫ x in K, (D * B) * grad2 u x := setIntegral_mono_on hI hIb hK.measurableSet hpt
    _ ≤ (D * B) * (M * ∫ x, ‖grad2 χ x‖) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hm (mul_nonneg hD hB)

/-- The vacuum equation has unit rigidity once the compact signed
source limits are supplied. Finite root energy is automatic. -/
theorem conformal_eq_one_of_compact_source_cancellation {h : Function3} (hs : ContDiff ℝ 2 h)
    (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    (hEnd : Tendsto h (Bornology.cobounded Space3) (𝓝 1))
    (hD : ∀ i, MemLp (partialD h i) 2 volume)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hLim : Tendsto ε atTop (𝓝 0))
    (hSrc : ∀ (i : Axis) (φ : Function3), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      let u (n : ℕ) : Function3 := fun x => (h x + ε n) ^ ((4 : ℝ)⁻¹)
      Tendsto (fun n => ∫ x, (partialD (u n) i x * grad2 (u n) x) * φ x) atTop (𝓝 0)) :
    h = 1 :=
  conformal_eq_one_of_regularized_root_sources hs hn he hEnd
    (vacuumRootGradient_memLp hs hn he hEnd hD) hε hLim hSrc

end QG.Scalar.Geometry
