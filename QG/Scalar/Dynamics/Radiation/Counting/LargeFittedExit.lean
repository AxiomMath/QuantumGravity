import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadClockSplit
import QG.Scalar.Dynamics.Radiation.Counting.LargeFittedCharge
import QG.Scalar.Dynamics.Radiation.Counting.LargeRawMoments

/-! The same fitted endpoint for the charge and moments on each subsequence. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {w : Field x} {f : Factors x} {S : Sectors x.H}
    {d : History} {L b : ℕ → ℝ} {r : Amp}

/-- It suffices to fit sequences lying in either strength regime.
Only the radiation assembly chooses the classical return. -/
def FittedRegimePrices (w : Field x) (e : Canonical.Background x)
    (f : Factors x) (S : Sectors x.H) : Prop :=
  ∀ {d r}, closing c d → Canonical.ReturnWave e d r →
    ∀ {L b}, SmallSignal L b → Tendsto (countScale L b) atTop atTop →
      ((∃ a : ℕ, 128 ≤ a ∧ ∀ᶠ n in atTop, |b n| ≤ (L n)^(-(16 : ℝ)/a)) ∨
        subpower atTop L (fun n => |b n|⁻¹) 0) →
      ∃ y grad fit, FittedEndpoint e d L b y grad fit ∧
        FittedChargePrices w f S d L b y grad fit ∧
        FittedMomentPrices w f S d L b y grad fit

theorem FittedRegimePrices.of_raw (hF : x.F = S.fock c.hbar)
    (h : ∀ {d}, closing c d → ∀ {L b}, SmallSignal L b →
      Tendsto (countScale L b) atTop atTop →
      ∃ y grad fit, FittedEndpoint e d L b y grad fit ∧
        FittedChargePrices w f S d L b y grad fit ∧ RawMomentPrices w f S d L b y grad fit) :
    FittedRegimePrices w e f S := by
  intro d r hd hr L b hs ht _
  obtain ⟨y,grad,fit,hEnd,hCharge,hRaw⟩ := h hd hs ht
  exact ⟨y,grad,fit,hEnd,hCharge,fittedMomentPrices_of_raw w f S hF hr hs ht hEnd hRaw⟩

/-- The endpoint and its two fitted prices determine the exit for one sequence. -/
theorem largeExit_of_fitted_point (w : Field x) (f : Factors x) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (ha : Assigned x f) (shift : PhysicalShift w)
    (hEnergy : ∀ p ≥ (0:ℝ), QG.Scalar.Integration.PowerOrderOn x.F.energy x.energyMap univ p p)
    (hParticle : QG.Scalar.Integration.PowerOrderOn x.F.energy f.particle univ 1 1)
    (hFix : ∀ v, boundedEnergy x 1 v → f.particle v = v)
    {d₀ : ℝ} (hd₀ : 0 < d₀) (hRadial : ClosingListHomogeneous (x := x) f.radial d₀)
    (hd : closing c d) (hr : Canonical.ReturnWave e d r)
    (hs : SmallSignal L b) (ht : Tendsto (countScale L b) atTop atTop)
    (h : ∃ y grad fit, FittedEndpoint e d L b y grad fit ∧
      FittedChargePrices w f S d L b y grad fit ∧ FittedMomentPrices w f S d L b y grad fit) :
    LargeExit w d r L b := by
  have hInv (v : x.H.E) (hv : boundedEnergy x 1 v) : f.particle.symm v = v :=
    f.particle.symm_apply_eq.mpr (hFix v hv).symm
  obtain ⟨y,grad,fit,hEnd,hPrice,hMom⟩ := h
  obtain ⟨hC,hMoments⟩ := chargeMoments_of_fitted_prices w f S shift hEnergy
    hd hr hs ht hEnd hMom
  have hBands := chargeBands_of_fitted_prices w f S hF ha hFix hParticle
    hr hs ht hEnd hC hPrice
  exact ⟨largeCharge_of_bands w S hF shift ha one_pos hd₀ hInv hRadial
    (hEnergy 1 zero_le_one) (hEnergy 8 (by norm_num)) hd hs ht hBands, _, hMoments⟩

/-- Recover the physical law at all divergent counts, with no power
condition on the strength and a single expectation centre. -/
theorem largeExit_of_fitted (w : Field x) (f : Factors x) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (ha : Assigned x f) (shift : PhysicalShift w)
    (hEnergy : ∀ p ≥ (0:ℝ), QG.Scalar.Integration.PowerOrderOn x.F.energy x.energyMap univ p p)
    (hParticle : QG.Scalar.Integration.PowerOrderOn x.F.energy f.particle univ 1 1)
    (hFix : ∀ v, boundedEnergy x 1 v → f.particle v = v)
    {d₀ : ℝ} (hd₀ : 0 < d₀) (hRadial : ClosingListHomogeneous (x := x) f.radial d₀)
    (hd : closing c d) (hr : Canonical.ReturnWave e d r)
    (h : FittedRegimePrices w e f S) (hs : SmallSignal L b)
    (ht : Tendsto (countScale L b) atTop atTop) : LargeExit w d r L b := by
  refine largeExit_of_split w d r ?_ ?_ hs ht
  · intro L' b' hs' ht' a hA hb
    exact largeExit_of_fitted_point w f S hF ha shift hEnergy hParticle hFix hd₀ hRadial
      hd hr hs' ht' (h hd hr hs' ht' (.inl ⟨a,hA,hb⟩))
  · intro L' b' hs' ht' hb
    exact largeExit_of_fitted_point w f S hF ha shift hEnergy hParticle hFix hd₀ hRadial
      hd hr hs' ht' (h hd hr hs' ht' (.inr hb))

/-- In the subpower regime the fitted prices may be supplied separately
on sequences with vanishing clock or with a positive eventual lower bound. -/
theorem largeExit_of_clock_prices (w : Field x) (f : Factors x) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (ha : Assigned x f) (shift : PhysicalShift w)
    (hEnergy : ∀ p ≥ (0:ℝ), QG.Scalar.Integration.PowerOrderOn x.F.energy x.energyMap univ p p)
    (hParticle : QG.Scalar.Integration.PowerOrderOn x.F.energy f.particle univ 1 1)
    (hFix : ∀ v, boundedEnergy x 1 v → f.particle v = v)
    {d₀ : ℝ} (hd₀ : 0 < d₀) (hRadial : ClosingListHomogeneous (x := x) f.radial d₀)
    (hd : closing c d) (hr : Canonical.ReturnWave e d r)
    (W : Canonical.RadialDelay.Windows) (hs : SmallSignal L b)
    (ht : Tendsto (countScale L b) atTop atTop)
    (h : ∀ {L b}, SmallSignal L b → Tendsto (countScale L b) atTop atTop →
      ((∃ a : ℕ, 128 ≤ a ∧ ∀ᶠ n in atTop, |b n| ≤ (L n)^(-(16 : ℝ)/a)) ∨
        (subpower atTop L (fun n => |b n|⁻¹) 0 ∧
          (Tendsto (fun n => (b n)^2 * (1 + (W.stage ((L n)^5) : ℝ))) atTop (𝓝 0) ∨
            (∃ ε > (0 : ℝ), ∀ᶠ n in atTop, ε ≤ (b n)^2 * (1 + (W.stage ((L n)^5) : ℝ)))))) →
      ∃ y grad fit, FittedEndpoint e d L b y grad fit ∧
        FittedChargePrices w f S d L b y grad fit ∧ FittedMomentPrices w f S d L b y grad fit) :
    LargeExit w d r L b := by
  refine largeExit_of_split w d r ?_ ?_ hs ht
  · intro L' b' hs' ht' a hA hb
    exact largeExit_of_fitted_point w f S hF ha shift hEnergy hParticle hFix hd₀ hRadial
      hd hr hs' ht' (h hs' ht' (.inl ⟨a,hA,hb⟩))
  · intro L' b' hs' ht' hb
    refine largeExit_of_clock w d r W hs' ht' hb ?_
    intro L'' b'' hs'' ht'' hb'' hClock
    exact largeExit_of_fitted_point w f S hF ha shift hEnergy hParticle hFix hd₀ hRadial
      hd hr hs'' ht'' (h hs'' ht'' (.inr ⟨hb'',hClock⟩))

end QG.Scalar.Dynamics.Radiation
