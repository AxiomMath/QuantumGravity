import QG.Scalar.Measurements.NullFaces.Charts.SeedRegisteredPolarFaces

/-! A positive low-mode certificate on every cut of one original seed. -/

noncomputable section
open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open scoped Topology

namespace QG.Scalar.Laboratory

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b : ℝ} {z : Label}

/-- Both signed scalar reads stay away from zero through the marked rim,
and the original dipole pivot has its fifth-order lower bound. -/
def FaceLowPolarBound (D : QG.Canonical.Null.Diamond e b z) (m : ℝ) : Prop :=
  ∀ r ∈ Icc 0 D.rim, m ≤ |φr D r| ∧ m ≤ |φu D r| ∧ m * r^5 ≤ |lowW D r|

theorem faceLowPolarBound_of_cutFactors {D : QG.Canonical.Null.Diamond e b z}
    {η d : ℝ} (F U Q : ℝ → ℝ)
    (hSize : ∀ r ∈ Icc 0 D.rim, d ≤ |F r| ∧ d ≤ |U r| ∧ d ≤ |Q r|)
    (hF : ∀ r ∈ Icc 0 D.rim, φr D r = η * F r)
    (hU : ∀ r ∈ Icc 0 D.rim, φu D r = η * U r)
    (hQ : ∀ r ∈ Ioc 0 D.rim, lowW D r = r^5 * η^2 * Q r) :
    FaceLowPolarBound D (min (|η| * d) (η^2 * d)) := by
  intro r hr
  obtain ⟨h₁,h₂,h₃⟩ := hSize r hr
  refine ⟨?_,?_,?_⟩
  · rw [hF r hr, abs_mul]
    exact (min_le_left ..).trans (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
  · rw [hU r hr, abs_mul]
    exact (min_le_left ..).trans (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))
  · rcases hr.1.eq_or_lt with h | h
    · subst r
      simpa only [zero_pow (by decide : 5 ≠ 0), mul_zero] using abs_nonneg (lowW D 0)
    · have hR : 0 ≤ r^5 := pow_nonneg hr.1 _
      rw [hQ r ⟨h,hr.2⟩, abs_mul, abs_of_nonneg (mul_nonneg hR (sq_nonneg η))]
      calc
        _ ≤ (η^2*d)*r^5 := mul_le_mul_of_nonneg_right (min_le_right ..) hR
        _ = (r^5*η^2)*d := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg hR (sq_nonneg η))

/-- Joint continuity of the normalized reads produces a single radial
cap and strength/date neighbourhood on which all three margins hold. -/
theorem seedLowCutFactors_eventually {A : Type*} [TopologicalSpace A]
    {a₀ : A} {F U Q : A × ℝ → ℝ}
    (hF : ContinuousAt F (a₀,0)) (hU : ContinuousAt U (a₀,0)) (hQ : ContinuousAt Q (a₀,0))
    (hF₀ : 0 < |F (a₀,0)|) (hU₀ : 0 < |U (a₀,0)|) (hQ₀ : 0 < |Q (a₀,0)|) :
    ∃ m > (0 : ℝ), ∃ r₀ > (0 : ℝ), ∀ᶠ a in 𝓝 a₀, ∀ r ∈ Icc 0 r₀,
      m ≤ |F (a,r)| ∧ m ≤ |U (a,r)| ∧ m ≤ |Q (a,r)| := by
  let m := min |F (a₀,0)| (min |U (a₀,0)| |Q (a₀,0)|) / 2
  have hm : 0 < m := half_pos (lt_min hF₀ (lt_min hU₀ hQ₀))
  have hmF : m < |F (a₀,0)| :=
    (half_lt_self (lt_min hF₀ (lt_min hU₀ hQ₀))).trans_le (min_le_left ..)
  have hmU : m < |U (a₀,0)| :=
    (half_lt_self (lt_min hF₀ (lt_min hU₀ hQ₀))).trans_le ((min_le_right ..).trans (min_le_left ..))
  have hmQ : m < |Q (a₀,0)| :=
    (half_lt_self (lt_min hF₀ (lt_min hU₀ hQ₀))).trans_le ((min_le_right ..).trans (min_le_right ..))
  have hBounds : ∀ᶠ y in 𝓝 (a₀,0), m < |F y| ∧ m < |U y| ∧ m < |Q y| :=
    (continuousAt_const.eventually_lt hF.abs hmF).and
      ((continuousAt_const.eventually_lt hU.abs hmU).and (continuousAt_const.eventually_lt hQ.abs hmQ))
  rw [nhds_prod_eq] at hBounds
  obtain ⟨V,hV,I,hI,hRect⟩ := Filter.mem_prod_iff.mp hBounds
  obtain ⟨d,hd,hIn⟩ := Metric.mem_nhds_iff.mp hI
  refine ⟨m,hm,d/2,half_pos hd,?_⟩
  filter_upwards [hV] with a ha
  intro r hr
  have hr' : r ∈ I := hIn (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hr.1]
    exact hr.2.trans_lt (half_lt_self hd))
  exact ⟨(hRect ⟨ha,hr'⟩).1.le,(hRect ⟨ha,hr'⟩).2.1.le,(hRect ⟨ha,hr'⟩).2.2.le⟩

end QG.Scalar.Laboratory
