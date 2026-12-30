import QG.Scalar.Fields.Newton.Profiles.NewtonBandIntersection
import QG.Scalar.Fields.Newton.Profiles.NewtonWindowBands
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredUpper

/-! The radial pulse on a wide displacement with three separated bands. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.RadialDelay

set_option autoImplicit false

private theorem window_weight_bounds (c : Constants) {b : ℝ} (hb : 0 < b)
    (I : Fin 3 → Set ℝ) (hI : ∀ i, MeasurableSet (I i))
    (hLower : ∀ i, ∀ u ∈ I i, b ≤ u) :
    let w := newtonWindowWeight c I
    let κ := max c.mass⁻¹ (b * c.mass)⁻¹
    (∀ i, Measurable (w i)) ∧ (∀ i k, |w i k| ≤ κ * (c.hbar * ‖k‖)) := by
  intro w κ
  have hMass : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  have hκ : 0 ≤ κ := (inv_nonneg.mpr hMass.le).trans (le_max_left _ _)
  have hLeg : Measurable (legEnergy c) := (measurable_const.mul measurable_norm).div_const _
  have hw (i : Option (Fin 3)) : Measurable (w i) := by
    cases i with
    | none => exact hLeg
    | some i => exact (measurable_const.indicator (hI i)).comp hLeg
  have hWeight (i : Option (Fin 3)) (k : Space3) : |w i k| ≤ κ * (c.hbar * ‖k‖) := by
    have hE : 0 ≤ c.hbar * ‖k‖ := mul_nonneg c.quantum.le (norm_nonneg _)
    cases i with
    | none =>
        change |c.hbar * ‖k‖ / c.mass| ≤ _
        rw [abs_of_nonneg (div_nonneg hE hMass.le), div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hE
    | some i =>
        by_cases hk : legEnergy c k ∈ I i
        · have hLow : b * c.mass ≤ c.hbar * ‖k‖ := (le_div_iff₀ hMass).mp (hLower i _ hk)
          simp only [w, newtonWindowWeight, indicator_of_mem hk, abs_one]
          calc
            1 = (b * c.mass)⁻¹ * (b * c.mass) := (inv_mul_cancel₀ (mul_pos hb hMass).ne').symm
            _ ≤ (b * c.mass)⁻¹ * (c.hbar * ‖k‖) :=
              mul_le_mul_of_nonneg_left hLow (inv_nonneg.mpr (mul_nonneg hb.le hMass.le))
            _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hE
        · simpa only [w, newtonWindowWeight, indicator_of_notMem hk, abs_zero] using mul_nonneg hκ hE
  exact ⟨hw,hWeight⟩

/-- The four additive bands exclude the pulse windows. On incident energy
graphs the error from keeping the pulse is bounded to every inverse power. -/
theorem newton_pulse_bands {c : Constants} {x : Realized c} {pack : Packets x}
    {collision : CollisionData} {F : Factors x}
    (R : RadialProduct.Data pack collision F) (S : Sectors x.H) (hFree : x.F = S.fock c.hbar)
    {b C : ℝ} (hb : 0 < b) (hC : 0 < C) (n : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ (I : Fin 3 → Set ℝ),
      (∀ i, MeasurableSet (I i)) →
      (∀ i, ∀ u ∈ I i, b ≤ u) →
      (∀ i j, i ≠ j → ∀ u ∈ I i, ∀ v ∈ I j, b ≤ |u - v|) →
      ∀ {f : Amp}, Amplitude f → (∀ l, Amplitude (weightAmp (labelWeight l) f)) →
      let a i := (pairAmp f (weightAmp (newtonWindowWeight c I i) f)).re
      2 * b ≤ a none → a none + b ≤ C → (∀ i, 2 * b ≤ a (some i)) →
      ∀ {v z : x.H.E}, Graph ((S.fock c.hbar).energy.power n) v z →
      let u := S.scaling L (S.displacement (L • f) v)
      ‖R.pulse.apply u - u‖ ≤
        K * (L^n)⁻¹ * (1 + normAmp (weightAmp (labelWeight (n + 1)) f))^n * ‖z‖ := by
  have hMass : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  let κ := max c.mass⁻¹ (b * c.mass)⁻¹
  have hκ : 0 ≤ κ := (inv_nonneg.mpr hMass.le).trans (le_max_left _ _)
  obtain ⟨K₀, hK₀, hBand⟩ := newton_band_intersection (c := c) S hκ n
  refine ⟨8 * (b^n)⁻¹ * (κ + K₀)^n, by positivity, ?_⟩
  filter_upwards [newton_window_bands c R.d.windows hb hC, eventually_ge_atTop (1 : ℝ)]
    with L hWindow hL
  intro I hI hLower hSeparate f hf hfW a haLo haHi haCount v z hz u
  let w := newtonWindowWeight c I
  obtain ⟨hw,hWeight⟩ := window_weight_bounds c hb I hI hLower
  obtain ⟨y, hy, hSupport⟩ := hBand w hw hWeight hL hf hfW hz b hb
  have hFix : R.pulse.apply y = y := by
    apply rareReturn_outgoing_pulse_fixes_off_windows R.pulse
    intro m
    rw [hFree]
    exact (hSupport m).mono fun k hk hIn => by
      by_contra hNonzero
      exact (hWindow I hLower hSeparate a haLo haHi haCount (hk hNonzero)) hIn
  let N := normAmp (weightAmp (labelWeight (n + 1)) f)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hCoeff : κ + K₀ * N ≤ (κ + K₀) * (1 + N) := by
    calc
      _ ≤ κ + K₀ * N + (κ * N + K₀) :=
        le_add_of_nonneg_right (add_nonneg (mul_nonneg hκ hN) hK₀)
      _ = _ := by ring
  have hPow := pow_le_pow_left₀ (add_nonneg hκ (mul_nonneg hK₀ hN)) hCoeff n
  calc
    ‖R.pulse.apply u - u‖ ≤ ‖R.pulse.apply u - R.pulse.apply y‖ + ‖R.pulse.apply y - u‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = 2 * ‖u - y‖ := by
      rw [← map_sub, R.pulse.apply.norm_map, hFix, norm_sub_rev y u, two_mul]
    _ ≤ 2 * (4 * (((L * b)^n)⁻¹ * ((κ + K₀ * N)^n * ‖z‖))) :=
      mul_le_mul_of_nonneg_left hy (by norm_num)
    _ ≤ 2 * (4 * (((L * b)^n)⁻¹ * ((((κ + K₀) * (1 + N))^n) * ‖z‖))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPow (norm_nonneg _)) (by positivity)
    _ = _ := by
      simp only [mul_pow, mul_inv_rev, N]
      ring

end QG.Scalar.Fields
