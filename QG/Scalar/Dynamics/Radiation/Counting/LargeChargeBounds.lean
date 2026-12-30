import QG.Scalar.Dynamics.Radiation.Counting.LargeChargeClockSplit
import QG.Scalar.Dynamics.Radiation.Counting.LargeChargeHigh
import QG.Scalar.Dynamics.Radiation.Counting.LargeChargeMiddle

/-! The divergent-count RMS assertion on the entire 5/3 domain. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields

variable {c : Constants} {x : Realized c} {L b : ℕ → ℝ}

private theorem broad_scale {κ : ℕ → ℝ}
    (hsmall : SmallSignal L b) (hκ : subpower atTop L κ 0) :
    ∀ᶠ n in atTop, ¬ κ n * |b n| ≤ 1 →
      (L n)^(99/100:ℝ) ≤ L n*b n^4 ∧ (L n)^(99/100:ℝ) ≤ countScale L b n := by
  have hAbs : Tendsto (fun n => |b n|) atTop (𝓝 0) := by
    simpa using (tendsto_nhds_of_tendsto_nhdsWithin hsmall.2).abs
  filter_upwards [hsmall.1.eventually_gt_atTop 0, hκ (1/400) (by norm_num),
    hAbs.eventually (ge_mem_nhds zero_lt_one)] with n hL hκ hb
  intro hB
  have hκ₀ : κ n ≤ (L n)^(1/400:ℝ) := (le_abs_self _).trans (by simpa using hκ)
  have h₁ : 1 ≤ (L n)^(1/400:ℝ) * |b n| := (lt_of_not_ge hB).le.trans
    (mul_le_mul_of_nonneg_right hκ₀ (abs_nonneg _))
  have h₄ := one_le_pow₀ (n := 4) h₁
  rw [mul_pow, show |b n|^4 = b n^4 by rw [← abs_pow, abs_of_nonneg (by positivity)],
    ← Real.rpow_natCast ((L n)^(1/400:ℝ)) 4, ← Real.rpow_mul hL.le,
    show (1/400*(4:ℕ):ℝ) = 1/100 by norm_num] at h₄
  have hA : (L n)^(99/100:ℝ) ≤ L n*b n^4 := by
    have h := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ (L n)^(99/100:ℝ) by positivity)
    rwa [mul_one, ← mul_assoc, ← Real.rpow_add hL, show (99/100 + 1/100:ℝ) = 1 by norm_num,
      Real.rpow_one] at h
  have hb₂ : b n^2 ≤ 1 := by nlinarith [sq_abs (b n),abs_nonneg (b n)]
  exact ⟨hA,hA.trans (mul_le_mul_of_nonneg_left
    (show b n^4 ≤ b n^2 by nlinarith [sq_nonneg (b n)]) hL.le)⟩

/-- The retained estimates in the two clock ranges of II. The reciprocal
strength cutoff κ is subpower. For example κ = √n/c₀ for stage n. The
upper-range reference column is required only in the norm and RMS tests. -/
def ChargeBands (w : Field x) (d : History) (r : Amp) (L b : ℕ → ℝ) : Prop :=
  ∃ (κ G F I : ℕ → ℝ) (C : ℕ → Four) (K D : ℝ), 0 ≤ K ∧ 0 ≤ D ∧
    subpower atTop L κ 0 ∧ subpower atTop L G 0 ∧ subpower atTop L F 0 ∧
    subpower atTop L I 0 ∧
    Tendsto (fun n => (L n*b n^4)⁻¹ • C n) atTop (𝓝 (meanCharge c r)) ∧
    (∀ᶠ n in atTop, κ n * |b n| ≤ 1 → ∀ j : ℕ, (2:ℝ)^j ≤ (L n)^(1/100:ℝ) →
      ∀ v : x.H.E, rareReturnOutgoingBand x.F.energy v ((2:ℝ)^j) ((L n)^(9/10:ℝ)) →
        let R := (2:ℝ)^j
        let s := countScale L b n
        let A := if s ≤ (L n)^(1/4:ℝ) then 1 else |G n|
        CenteredChargeBound x (C n) (exitRun w d (L n) (b n) (x.F.scaling (L n) v))
          (A*(K*((s*R+R)/L n)+ |G n| * (L n)^(-(3:ℝ))*R^3)*‖v‖)) ∧
    (∀ᶠ n in atTop, κ n * |b n| ≤ 1 → ∀ j : ℕ, (L n)^(1/100:ℝ) < (2:ℝ)^j →
      (2:ℝ)^j ≤ (L n)^(9/10:ℝ) → ∀ v : x.H.E,
      rareReturnOutgoingBand x.F.energy v ((2:ℝ)^j) ((L n)^(9/10:ℝ)) →
      x.F.energy.graphBound 1
        ((x.F.scaling (L n)).symm (exitRun w d (L n) (b n) (x.F.scaling (L n) v)))
        (|F n| * ((1+countScale L b n ^ 2)*(2:ℝ)^j)*‖v‖)) ∧
    ∀ᶠ n in atTop, 1 < κ n * |b n| → ∀ j : ℕ, (2:ℝ)^j ≤ (L n)^(41/100:ℝ) →
      ∀ v : x.H.E, rareReturnOutgoingBand x.F.energy v ((2:ℝ)^j) ((L n)^(41/100:ℝ)) →
      let R := (2:ℝ)^j
      let u := exitRun w d (L n) (b n) (x.F.scaling (L n) v)
      ∃ y : x.H.E, ‖u-y‖ ≤ D*(L n)^(-(9/10:ℝ))*R^(3/2:ℝ)*‖v‖ ∧
        CenteredChargeBound x (C n) y (|I n| * R*‖v‖)

/-- The clock may alternate across the sequence. The conclusion is
simultaneous on the full maximal power domain, for any classical return. -/
theorem largeCharge_of_bands (w : Field x) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hShift : PhysicalShift w) {f : Factors x} (hAssigned : Assigned x f)
    {a d₀ : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀)
    (hParticle : ∀ v, boundedEnergy x a v → f.particle.symm v = v)
    (hRadial : ClosingListHomogeneous (x := x) f.radial d₀)
    (hFirst : QG.Scalar.Integration.PowerOrderOn x.F.energy x.energyMap univ 1 1)
    (hEighth : QG.Scalar.Integration.PowerOrderOn x.F.energy x.energyMap univ 8 8)
    {d : History} {r : Amp} (hd : closing c d)
    (hsmall : SmallSignal L b) (hs : Tendsto (countScale L b) atTop atTop)
    (hBands : ChargeBands w d r L b) :
    ∀ v ∈ (x.F.energy.power (5/3)).domain, LargeCharge w d r L b v := by
  obtain ⟨κ,G,F,I,C,K,D,hK,hD,hκ,hG,hF',hI,hCentre,hLo,hMid,hBroad⟩ := hBands
  let small (n : ℕ) : Prop := κ n * |b n| ≤ 1
  let _ : DecidablePred small := fun n => inferInstanceAs (Decidable (κ n * |b n| ≤ 1))
  have hClock := broad_scale hsmall hκ
  obtain ⟨M,hM,hBounds⟩ := largeCharge_centre_bounds hsmall hs hCentre
  obtain ⟨A,hA,hEnergy⟩ := trueEnergy_homogeneous hAssigned hFirst ha hd₀ hParticle hRadial
  obtain ⟨J,hJ,hCost⟩ := largeCharge_middle_of_band w d S hF hA hEnergy (small := small)
    hM hsmall.1 hs hF' (hBounds.mono fun _ h => h.1) hMid
  obtain ⟨price,hPrice,hLow⟩ := largeCharge_small_clock_prices w d (small := small)
    hK hsmall.1 hs hG hJ hLo hCost
  obtain ⟨B,hB,hWord⟩ := hShift.small hd hsmall (m := 8) (by norm_num)
  obtain ⟨H,hH,hHigh⟩ := largeCharge_eighth_of_shifted w d S hF hsmall hEighth hB hWord
  obtain ⟨broad,hBPrice,hRetained⟩ := largeCharge_broad_clock_prices w d (small := small)
    hD hH hsmall.1 hI (hClock.mono fun _ h h' => (h h').1)
    (hBounds.mono fun _ h => h.2) hHigh (hBroad.mono fun _ h h' => h (lt_of_not_ge h'))
  obtain ⟨Q,hQ,hV⟩ := hShift.small hd hsmall zero_lt_one
  obtain ⟨tail,hTPrice,hTail⟩ := largeCharge_tail_of_shifted w d L b small S hF hsmall.1 hs
    (hClock.mono fun _ h h' => (h h').2) hFirst hQ hV
  intro v hv
  exact largeCharge_of_small_and_broad w d r small hsmall.1 hs hPrice hBPrice hTPrice
    hCentre hLow hRetained hTail hv

end QG.Scalar.Dynamics.Radiation
