import QG.Scalar.Measurements.Stations.Waves.StationWaveTimeProduct
import QG.Scalar.Measurements.Stations.Waves.StationWaveAverage

/-! Product bounds for the two coefficients in the time-test recurrence. -/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationWaveTimeFactors {R : ℝ} (hR : 1 ≤ R) (n : ℕ) :
    ∃ A ≥ (1:ℝ), ∀ {l r : ℝ}, r ∈ Icc (0:ℝ) R →
      ∀ {u v : ℝ → ℝ}, (∀ t ∈ Icc (0:ℝ) l, ContDiffAt ℝ ∞ u t ∧ ContDiffAt ℝ ∞ v t ∧
        R⁻¹ ≤ 1+r^2*u t ∧ 1+r^2*u t ≤ R ∧
        ∀ i ≤ n, |iteratedDeriv i u t| ≤ R ∧ |iteratedDeriv i v t| ≤ R) →
      ∀ {K : Set ℝ}, K ⊆ Ioo 0 l → ∀ {j : ℕ}, j ≤ n →
      ∀ {φ : ℝ → ℝ}, StationWaveTimeTest l K A 1 j φ →
        StationWaveTimeTest l K A (R-R⁻¹/2) j (fun t => (R-(1+r^2*u t))*φ t) ∧
        StationWaveTimeTest l K A (R+1) j (fun t => v t * φ t) := by
  let M := max R (R^2 * R)
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hM : 0 ≤ M := hRpos.le.trans (le_max_left _ _)
  have hε : 0 < R⁻¹ / 2 := half_pos (inv_pos.mpr hRpos)
  obtain ⟨A, hA, hProduct⟩ := stationWaveTimeProduct n hM hε
  refine ⟨A, hA, ?_⟩
  intro l r hr u v hUV K hK j hj φ hφ
  have hTest {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
      (hSmooth : ∀ t ∈ Icc (0:ℝ) l, ContDiffAt ℝ ∞ f t)
      (hValue : ∀ t ∈ Icc (0:ℝ) l, |f t| ≤ C)
      (hDeriv : ∀ t ∈ Icc (0:ℝ) l, ∀ i, 0 < i → i ≤ n → |iteratedDeriv i f t| ≤ M) :
      StationWaveTimeTest l K A (C + R⁻¹ / 2) j (fun t => f t * φ t) := by
    refine ⟨contDiff_iff_contDiffAt.mpr ?_, tsupport_mul_subset_right.trans hφ.support, ?_⟩
    · intro t
      by_cases ht : t ∈ tsupport φ
      · exact (hSmooth t (Ioo_subset_Icc_self (hK (hφ.support ht)))).mul hφ.smooth.contDiffAt
      · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ht] with s hs
        change φ s = 0 at hs
        simp only [hs, mul_zero]
    · intro t ht i hi
      apply hProduct (hi.trans hj) hC (hSmooth t ht) hφ.smooth.contDiffAt (hValue t ht)
      · exact fun k hk hki => hDeriv t ht k hk ((hki.trans hi).trans hj)
      · intro k hk
        simpa only [one_mul] using hφ.bound t ht k (hk.trans hi)
  have hInv : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  constructor
  · have hPrice : (R - R⁻¹) + R⁻¹ / 2 = R - R⁻¹ / 2 := by ring
    rw [← hPrice]
    refine hTest (sub_nonneg.mpr (hInv.trans hR)) ?_ ?_ ?_
    · intro t ht
      exact contDiffAt_const.sub (contDiffAt_const.add (contDiffAt_const.mul (hUV t ht).1))
    · intro t ht
      rw [abs_of_nonneg (sub_nonneg.mpr (hUV t ht).2.2.2.1)]
      exact sub_le_sub_left (hUV t ht).2.2.1 R
    · intro t ht i hi hin
      rw [iteratedDeriv_const_sub hi R, iteratedDeriv_neg, iteratedDeriv_const_add hi 1,
        iteratedDeriv_const_mul_field, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg r)]
      exact (mul_le_mul (pow_le_pow_left₀ hr.1 hr.2 2) ((hUV t ht).2.2.2.2 i hin).1
        (abs_nonneg _) (sq_nonneg R)).trans (le_max_right _ _)
  · have hv := hTest hRpos.le (fun t ht => (hUV t ht).2.1) (fun t ht => by
        simpa only [iteratedDeriv_zero] using ((hUV t ht).2.2.2.2 0 (Nat.zero_le n)).2)
        (fun t ht i _ hi => (((hUV t ht).2.2.2.2 i hi).2).trans (le_max_left _ _))
    refine ⟨hv.smooth, hv.support, ?_⟩
    intro t ht i hi
    exact (hv.bound t ht i hi).trans
      (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (zero_le_one.trans hA) _))

end QG.Scalar.Measurements.Stations
