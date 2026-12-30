import QG.Scalar.Fields.Newton.Profiles.NewtonBandIntersection
import QG.Scalar.Fields.Newton.Profiles.NewtonCarrierCover
import QG.Scalar.Fields.Newton.Profiles.NewtonCarrierDensity
import QG.Scalar.Fields.Newton.Profiles.NewtonEnergyCover
import QG.Scalar.Integration.Calibration.SelectedCutScalarCenter
import QG.Scalar.Dynamics.Einstein.Opening.OpeningInterval

/-! The opening displacement cut with simultaneous total and interval energy tests. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Canonical.RadialDelay
open QG.Scalar.Integration (ordinaryFreeEnergyCenter)
open Radiation (shell_impulse_eventual_rpow_le)
open private window_weight_pair from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private ordinaryFreeEnergyCenter_eq_normAmp_sq from QG.Scalar.Integration.Calibration.SelectedCutScalarCenter
open private broad_window_leg_nonneg broad_window_leg_scale broad_window_sum
  from QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadWindow

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

private theorem opening_scaled_pair (b : ℝ) (f : Amp) (w : Space3 → ℝ) :
    (pairAmp (b • f) (weightAmp w (b • f))).re = b^2 * (pairAmp f (weightAmp w f)).re := by
  rw [weightAmp_real_smul]
  change (pairAmp ((b : ℂ) • f) ((b : ℂ) • weightAmp w f)).re = _
  rw [pair_smul_left, pair_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, pow_two]

private theorem opening_scaled_total (c : Constants) {f : Amp} (hf : Amplitude (toEnergy c f)) :
    (pairAmp f (weightAmp (legEnergy c) f)).re = normAmp (toEnergy c f)^2 / c.mass := by
  rw [window_weight_pair, ← ordinaryFreeEnergyCenter_eq_normAmp_sq c hf,
    ordinaryFreeEnergyCenter, ← integral_div]
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  change (c.hbar * ‖k‖ / c.mass) * ScalarModel.sq f k =
    (c.hbar * ‖k‖) * ScalarModel.sq f k / c.mass
  ring

private theorem opening_scaled_rate {D κ C J : ℝ}
    (hD : 0 < D) (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hJ : 0 ≤ J) :
    ∀ᶠ L : ℝ in atTop, ∀ {b X Z : ℝ}, L^(-1/1000 : ℝ) ≤ b^2 → 0 ≤ X →
      X ≤ L^(1/64 : ℝ) → 0 ≤ Z →
      J * (((L * (b^2 / D))^16)⁻¹ * ((κ + C * X)^16 * Z)) ≤ (L^12)⁻¹ * Z := by
  let K := J * D^16 * (κ+C)^16
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop K] with L hL hLarge
  intro b X Z hb hX hXmax hZ
  have hL₀ := zero_lt_one.trans_le hL
  have hWidth : L^(15/16 : ℝ) * D⁻¹ ≤ L * (b^2 / D) := calc
    _ ≤ L^((1 : ℝ) + (-1/1000)) * D⁻¹ := by
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
        (inv_nonneg.mpr hD.le)
    _ = L * (L^(-1/1000 : ℝ) / D) := by
      simp only [Real.rpow_add hL₀, Real.rpow_one, div_eq_mul_inv, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb hD.le) hL₀.le
  have hInv : (((L * (b^2 / D))^16)⁻¹) ≤ (L^15)⁻¹ * D^16 := calc
    _ ≤ ((L^(15/16 : ℝ) * D⁻¹)^16)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hWidth 16)
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hL₀.le,
        show (15/16 : ℝ) * (16 : ℕ) = (15 : ℕ) by norm_num, Real.rpow_natCast]
      field_simp
  have hPower : (κ + C * X)^16 ≤ (κ+C)^16 * L := by
    have hLinear : κ + C * X ≤ (κ+C) * L^(1/64 : ℝ) := by
      rw [add_mul]
      exact add_le_add (le_mul_of_one_le_right hκ (Real.one_le_rpow hL (by norm_num)))
        (mul_le_mul_of_nonneg_left hXmax hC)
    calc
      _ ≤ ((κ+C) * L^(1/64 : ℝ))^16 := pow_le_pow_left₀ (by positivity) hLinear _
      _ = (κ+C)^16 * L^(1/4 : ℝ) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hL₀.le,
          show (1/64 : ℝ) * (16 : ℕ) = 1/4 by norm_num]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1/4 : ℝ) ≤ 1)).trans_eq
          (Real.rpow_one L)) (by positivity)
  calc
    _ ≤ J * (((L^15)⁻¹ * D^16) * (((κ+C)^16 * L) * Z)) := by gcongr
    _ = K * (L^14)⁻¹ * Z := by dsimp only [K]; field_simp
    _ ≤ L^2 * (L^14)⁻¹ * Z := by
      have hK : K ≤ L^2 := hLarge.trans (le_self_pow₀ hL (by decide : 2 ≠ 0))
      gcongr
    _ = _ := by field_simp

/-- On a compact family of normalized directions the finite additive
cut removes the window, the carrier, and the shells of order below five. -/
theorem opening_scaled_exclusion {c : Constants} {H : Hilbert}
    (S : Sectors H) (W : Windows) (start : ℝ) {Q : Set Amp}
    (hQ : ∀ p ∈ Q, Amplitude p ∧ 0 < normAmp p) (hCompact : IsCompact (ampLp '' Q)) :
    ∃ ρ > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ Q, ∀ {f : Amp},
      Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ ρ →
      Amplitude f → (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (toEnergy c f)^2 = 1 →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/64 : ℝ) →
      ∀ {b : ℝ}, 0 < b → b ≤ 1 → L^(-1/1000 : ℝ) ≤ b^2 →
      ∀ {v : H.E} {N : ℝ}, (S.fock c.hbar).energy.graphBound 16 v N →
      let u := S.scaling L (S.displacement (L • (b • f)) v)
      ∃ y, ‖u-y‖ ≤ (L^12)⁻¹ * N ∧
        ∀ n, ∀ᵐ k ∂volume, S.wave n y k ≠ 0 →
          k ∉ windowSet c W n ∧ ¬Canonical.CellRegion.carrier c W start k ∧ 5 ≤ n := by
  classical
  refine newton_energy_cover c (fun p hp => (hQ p hp).1) hCompact _ ?_
  intro p hp
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hSlack : 0 < (32 * c.mass)⁻¹ := by positivity
  obtain ⟨μ, hμ, hNull, ρ, hρ, ε, hε, hSmall⟩ :=
    newton_carrier_density c (hQ p hp).1 hSlack
  obtain ⟨δ, hδ, T, hMass, hCover⟩ := newton_carrier_cover μ hε
  let I := insert (Set.univ : Set ℝ) T
  let iTotal : ↥I := ⟨Set.univ, Finset.mem_insert_self _ _⟩
  let w (s : ↥I) (k : Space3) := s.val.indicator id (legEnergy c k)
  have hLeg : Measurable (legEnergy c) := (measurable_const.mul measurable_norm).div_const _
  have hMeas (s : ↥I) : MeasurableSet s.val := by
    rcases Finset.mem_insert.mp s.property with h | h
    · rw [h]
      exact MeasurableSet.univ
    · exact (hMass _ h).1
  have hw (s : ↥I) : Measurable (w s) := (measurable_id.indicator (hMeas s)).comp hLeg
  have hκ : 0 ≤ c.mass⁻¹ := inv_nonneg.mpr hm.le
  have hBound (s : ↥I) (k : Space3) : |w s k| ≤ c.mass⁻¹ * (c.hbar * ‖k‖) := by
    change |s.val.indicator id (legEnergy c k)| ≤ _
    by_cases hk : legEnergy c k ∈ s.val
    · rw [indicator_of_mem hk, id_eq, abs_of_nonneg (broad_window_leg_nonneg c k),
        legEnergy, div_eq_mul_inv, mul_comm]
    · rw [indicator_of_notMem hk, abs_zero]
      exact mul_nonneg hκ (mul_nonneg c.quantum.le (norm_nonneg _))
  obtain ⟨C, hC, hCut⟩ := newton_band_intersection_finite (↥I) (c := c) S hκ 16
  have hLowRate := shell_impulse_eventual_rpow_le
    (p := 199/200) (q := 999/1000) (A := 1) (B := 1/(2*c.mass))
    (by norm_num) (by positivity)
  have hHighRate := shell_impulse_eventual_rpow_le
    (p := 1) (q := 101/100) (A := 2/c.mass) (B := 1) (by norm_num) one_pos
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [opening_interval_support c W start hδ T hCover, eventually_ge_atTop (1 : ℝ),
    opening_scaled_rate (show 0 < 32*c.mass by positivity) hκ hC
      (Nat.cast_nonneg (α := ℝ) (Fintype.card (↥I))), hLowRate, hHighRate]
    with L hSupport hL hRate hLo hHi
  intro f hE hNear hf hfW hUnit h17 b hb hb₁ hbScale v N hGraph u
  have hL₀ := zero_lt_one.trans_le hL
  have hbSq : b^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hb.le hb₁ 2
  let g := b • f
  have hg : Amplitude g := line_valid hf _
  have hgW (j : ℕ) : Amplitude (weightAmp (labelWeight j) g) := by
    rw [show g = b • f from rfl, weightAmp_real_smul]
    exact line_valid (hfW j) b
  have hg17 : normAmp (weightAmp (labelWeight 17) g) ≤ L^(1/64 : ℝ) := by
    rw [show g = b • f from rfl, weightAmp_real_smul, normAmp_real_smul _ (hfW 17),
      abs_of_pos hb]
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) hb₁).trans h17
  obtain ⟨z, hz, hzN⟩ := hGraph
  have hz' : Graph ((S.fock c.hbar).energy.power ((16 : ℕ) : ℝ)) v z := by
    simpa only [Nat.cast_ofNat] using hz
  let A := b^2 / c.mass
  let d := b^2 / (32 * c.mass)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hd : 0 < d := by dsimp only [d]; positivity
  have hdA : d = A/32 := by dsimp only [d, A]; ring
  obtain ⟨y, hy, hySupport⟩ := hCut w hw hBound hL hg hgW hz' d hd
  refine ⟨y, (hy.trans (hRate hbScale (Real.sqrt_nonneg _) hg17 (norm_nonneg _))).trans
    (mul_le_mul_of_nonneg_left hzN (by positivity)), fun n => ?_⟩
  filter_upwards [hySupport n] with k hk hne
  have hRead : (pairAmp g (weightAmp (w iTotal) g)).re = A := by
    have he : w iTotal = legEnergy c := by
      funext x
      change (Set.univ : Set ℝ).indicator id (legEnergy c x) = _
      simp only [indicator_univ, id_eq]
    rw [he, show g = b • f from rfl, opening_scaled_pair, opening_scaled_total c hE, hUnit]
    dsimp only [A]
    ring
  have hSum : (∑ j, w iTotal (L • k j)) = L * energy c k := by
    change (∑ j, (Set.univ : Set ℝ).indicator id (legEnergy c (L • k j))) = _
    simp only [indicator_univ, id_eq, broad_window_leg_scale c hL₀.le, ← Finset.mul_sum,
      broad_window_sum]
  have hTotal := hk hne iTotal
  change (∑ j, w iTotal (L • k j)) ∈
    Icc (L^2 * ((pairAmp g (weightAmp (w iTotal) g)).re - d))
      (L^2 * ((pairAmp g (weightAmp (w iTotal) g)).re + d)) at hTotal
  rw [hSum, hRead, hdA] at hTotal
  have hELo : L*A/2 ≤ energy c k := calc
    _ = L * (A/2) := by ring
    _ ≤ L * (A - A/32) := mul_le_mul_of_nonneg_left (by linarith only [hA]) hL₀.le
    _ ≤ _ := (mul_le_mul_iff_right₀ hL₀).mp (by convert hTotal.1 using 1; ring)
  have hEHi : energy c k ≤ 2*L*A := calc
    _ ≤ L * (A + A/32) := (mul_le_mul_iff_right₀ hL₀).mp (by convert hTotal.2 using 1; ring)
    _ ≤ L * (2*A) := mul_le_mul_of_nonneg_left (by linarith only [hA]) hL₀.le
    _ = _ := by ring
  have hLow : L^(199/200 : ℝ) ≤ energy c k := calc
    _ ≤ (1/(2*c.mass)) * L^(999/1000 : ℝ) := by simpa only [one_mul] using hLo
    _ = L * (L^(-1/1000 : ℝ)/c.mass) / 2 := by
      rw [show (999/1000 : ℝ) = 1 + (-1/1000) by norm_num, Real.rpow_add hL₀, Real.rpow_one]
      ring
    _ ≤ L*A/2 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hbScale hm.le) hL₀.le) (by norm_num)
    _ ≤ _ := hELo
  have hHigh : energy c k ≤ L^(101/100 : ℝ) := calc
    _ ≤ 2*L*A := hEHi
    _ ≤ 2*L*(1/c.mass) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hbSq hm.le) (by positivity)
    _ = (2/c.mass)*L^(1 : ℝ) := by rw [Real.rpow_one]; ring
    _ ≤ _ := by simpa only [one_mul] using hHi
  refine hSupport hLow hHigh fun s hs => ?_
  let i : ↥I := ⟨s, Finset.mem_insert_of_mem hs⟩
  have hLocal := hSmall s (hMass s hs).1 (hMass s hs).2 hE hNear
  have hLocalBound : (pairAmp g (weightAmp (w i) g)).re ≤ A/32 := by
    rw [show g = b • f from rfl, opening_scaled_pair]
    exact (mul_le_mul_of_nonneg_left hLocal (sq_nonneg b)).trans_eq (by dsimp only [A]; ring)
  calc
    _ ≤ L^2 * ((pairAmp g (weightAmp (w i) g)).re + d) := (hk hne i).2
    _ ≤ L^2 * (A/32 + A/32) :=
      mul_le_mul_of_nonneg_left (add_le_add hLocalBound hdA.le) (sq_nonneg L)
    _ ≤ L * energy c k / 8 := by
      convert mul_le_mul_of_nonneg_left hELo (show 0 ≤ L/8 by positivity) using 1 <;> ring

end QG.Scalar.Dynamics.Einstein
