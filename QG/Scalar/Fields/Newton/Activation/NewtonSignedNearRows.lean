import QG.Scalar.Fields.Newton.Activation.NewtonActiveExpansion
import QG.Scalar.Fields.Newton.Activation.NewtonInactiveExpansion
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedEquation

/-! One price for both branches of the actual signed Einstein rows. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Geometry.Dirichlet (amplitude_norm_of_X x_sub)
open QG.Scalar.Geometry (xNorm_add_le)
open QG.Scalar.Laboratory (newtonSignedValue NewtonSignedRow newtonWindowCost newton_signed_rate
  newton_lower_label)
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open private near_dyad_tail from QG.Scalar.Fields.Transfers.NewtonNearOrdinary

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

/-- The stage price is chosen before the design, the polynomials and
the compact set of references. Along a near list, a raw test is used
only in the interior of the upper mass cut. Its first variation is the
one in the Stone graph of the physical row. -/
theorem newton_signed_near_rows (c : Constants) {a C₀ : ℝ} (ha : 0 < a) (hC : 0 < C₀)
    (b : ℕ → ℕ) (ℓ C : ℕ → ℝ) :
    ∃ price : ℕ → ℝ, (∀ j, 1 ≤ price j) ∧
    ∀ {σ : Comparison completedHilbert} {M : UpperMesh} (d : Design c M) {m : ℕ}
      {A : CellRegion.Data (RadialRegistration.before c σ) d.windows a m}
      (P : EinsteinStages A (fun j => (b j : ℝ)) ℓ C₀), P.controls →
      newtonTaylorBudget c * Real.sqrt a ≤ min 1 P.b₀ → Tendsto ℓ atTop atTop →
      ∀ {E : QG.Scalar.Integration.ScheduleInputs} {cost rate : ℕ → ℝ} {first : ℕ},
        WindowTests E (newtonWindowCost cost rate) d.windows first →
        (∀ᶠ j : ℕ in atTop, price j ≤ |rate j|) →
      ∀ {Q : Set Amp}, (∀ p ∈ Q, Amplitude p ∧ 0 < normAmp p) → IsCompact (ampLp '' Q) →
        (∀ p ∈ Q, X 2 p ∧ xNorm 2 p ≤ Real.sqrt (c.mass*a) / 8) →
      ∀ R : ℝ, ∃ ρ > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ p ∈ Q, ∀ {f : Amp}, Amplitude f → (∀ u, Amplitude (weightAmp (labelWeight u) f)) →
        normAmp (weightAmp (labelWeight 322) f) ≤ R →
        X 2 (toEnergy c f) → xNorm 2 (toEnergy c f - p) ≤ ρ →
        let e := normAmp (toEnergy c f)^2
        ∀ i : ℕ, L*e/4 ≤ c.mass*a*scale i → c.mass*a*scale i ≤ 4*(L*e) →
          let j := d.windows.stage (scale i)
          (m ≤ i → 4 ≤ j → 1 ≤ ℓ j → 1 ≤ L →
            L ≤ (j+1 : ℝ) * scale i → scale i ≤ (j+1 : ℝ) * L →
            normAmp (weightAmp (labelWeight 322) f) ≤ j+1 →
            xNorm 2 (toEnergy c f) ≤ Real.sqrt (c.mass*a) / 4 →
            L*e < 2*(c.mass*a)*scale i → NewtonRawStage c a b ℓ j L (scale i) f (C j)) →
          ∃ D : Amp, NewtonSignedRow c completedSectors (P.rows d i) L
              (K * (1 + |rate j|)) (newtonSignedValue d P f L i) f D ∧
            (∀ u, Amplitude (weightAmp (labelWeight u) D)) ∧
            ∀ g : Amp, Amplitude g → (∀ u, Amplitude (weightAmp (labelWeight u) g)) →
              HasDerivAt (fun r : ℝ => newtonSignedValue d P (f + r • g) L i)
                (-2 * (pairAmp D g).im) 0 := by
  obtain ⟨price, hPrice, active⟩ := newton_active_expansion c ha hC b ℓ C
  refine ⟨price, hPrice, ?_⟩
  intro σ M d m A P hP hs hℓ E cost rate first windows paid Q hQ hc hX R
  obtain ⟨lo,hlo,hi,hhi,r,hr,range⟩ := newton_energy_range hQ hc
  obtain ⟨δ,hδ,near⟩ := active d P hP hs hQ hc
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hma := mul_pos hm ha
  let H := 4*hi/(c.mass*a)
  let G := 4*(c.mass*a)/lo
  let Y := Real.sqrt (c.mass*a)/8
  have hY : 0 < Y := div_pos (Real.sqrt_pos.mpr hma) (by norm_num)
  have hH : 0 < H := div_pos (by positivity) hma
  obtain ⟨N, hN, far⟩ := newton_inactive_expansion d P hlo hH
  have hN₀ := zero_lt_one.trans_le hN
  let K := N / c.hbar
  have hK : 0 ≤ K := div_nonneg hN₀.le c.quantum.le
  have hScale : Tendsto scale atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have stage := d.windows.unbounded.comp hScale
  have grow := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp stage
  have ready : ∀ᶠ i in atTop, m ≤ i ∧
      let j := d.windows.stage (scale i)
      4 ≤ j ∧ 1 ≤ ℓ j ∧ G ≤ (j:ℝ) ∧ H ≤ (j:ℝ) ∧ R ≤ (j:ℝ) ∧ price j ≤ |rate j| :=
    (eventually_ge_atTop m).and ((stage.eventually_ge_atTop 4).and
      (((hℓ.comp stage).eventually_ge_atTop 1).and ((grow.eventually_ge_atTop G).and
        ((grow.eventually_ge_atTop H).and ((grow.eventually_ge_atTop R).and (stage.eventually paid))))))
  refine ⟨min Y (min r δ), lt_min hY (lt_min hr hδ), K, hK, ?_⟩
  filter_upwards [near, far, near_dyad_tail (B := hi) hlo hma ready,
    newton_signed_rate windows (B := hi) hma hlo hN₀.le 1,
    NewtonSignedJet.signedRow c completedSectors, eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).eventually_ge_atTop R]
    with L hActive hFar hTail hRate put hL hSize
  intro p hq f hf hw hR he hClose e i left right j raw
  have hL₀ := zero_lt_one.trans_le hL
  have h₁₇ := (newton_lower_label (by decide : 17 ≤ 322) hf (hw 322)).2.trans (hR.trans hSize)
  obtain ⟨hSmall, hClose'⟩ := le_min_iff.mp hClose
  have hGap := x_sub he (hX p hq).1
  have hDist := (amplitude_norm_of_X hGap).2.trans hClose'
  have hE := (amplitude_norm_of_X he).1
  have hRange := range p hq hE (hDist.trans (min_le_left _ _))
  obtain ⟨⟨hi', hj, hWidth, lower, upper, label, hPay⟩, hHi⟩ := hTail e hRange i ⟨left,right⟩
  obtain ⟨U,hU,hExp,bound⟩ := hRate
  have hBound : N * (1 + |rate j|) ≤ L^(1/64:ℝ) := by
    have hExp' := (Real.add_one_le_exp _).trans hExp
    rw [abs_one, one_mul] at hExp'
    exact (bound e hRange i left right).trans (by linarith)
  have hPriceK : N * (1 + |rate j|) ≤ c.hbar * (K * (1 + |rate j|)) := by
    rw [← mul_assoc, show c.hbar * K = N from mul_div_cancel₀ N c.quantum.ne']
  apply put hBound hPriceK
  rcases le_or_gt (2 * (c.mass*a) * scale i) (L*e) with hOut | hIn
  · exact (hFar hf hw hE h₁₇ hRange.1 i hHi hOut).mono
      (le_mul_of_one_le_right hN₀.le (le_add_of_nonneg_right (abs_nonneg _)))
  have hCap : xNorm 2 (toEnergy c f) ≤ Real.sqrt (c.mass*a)/4 := by
    have ht := xNorm_add_le hGap (hX p hq).1
    rw [sub_add_cancel] at ht
    exact ht.trans ((add_le_add hSmall (hX p hq).2).trans_eq (by unfold Y; ring))
  have hLo : L ≤ (j+1 : ℝ) * scale i := by
    have hGl : L ≤ G * scale i := by
      rw [show G = 4*(c.mass*a)/lo from rfl, div_mul_eq_mul_div, le_div_iff₀ hlo]
      exact (mul_le_mul_of_nonneg_left hRange.1 hL₀.le).trans (by linarith only [left])
    exact hGl.trans (mul_le_mul_of_nonneg_right (by change G ≤ (j:ℝ)+1; linarith)
      (by unfold scale; positivity))
  have hHi' : scale i ≤ (j+1 : ℝ) * L :=
    hHi.trans (mul_le_mul_of_nonneg_right (by change H ≤ (j:ℝ)+1; linarith) hL₀.le)
  have hLabel : normAmp (weightAmp (labelWeight 322) f) ≤ j+1 :=
    hR.trans (by change R ≤ (j:ℝ)+1; linarith)
  have hRaw := raw hi' hj hWidth hL hLo hHi' hLabel hCap hIn
  have hJet := hActive p hq hf hw he hCap (hDist.trans (min_le_right _ _)) h₁₇ i hi'
    hj hWidth hLo hHi' hLabel (by linarith only [right]) hIn.le hRaw
  exact hJet.mono (hPay.trans ((le_add_of_nonneg_left zero_le_one).trans
    (le_mul_of_one_le_left (by positivity) hN)))

end QG.Scalar.Fields
