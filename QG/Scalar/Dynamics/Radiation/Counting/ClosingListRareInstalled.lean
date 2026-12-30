import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareAllScales
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareOriented
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareRegistered
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareStoneRegistered

/-! The installed all-scale rare theorem for scalar closing lists. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields QG.Scalar.Scattering Canonical
open private closingList_carryColumn_assigned closingList_vacuum_carryColumn
  from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareModerate
open private assigned_spectral_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnComplementGraph

variable {c : Constants} {x : Realized c}

/-- The Stone transfer only needs a pulse on the polynomial window.
Supply every quiet graph from the same whole-list prices before using
the oriented expansion at the doubled strengths. -/
theorem closingList_rare_of_installed_moderate (w : Field x) (B : Canonical.Background x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {f : Factors x}
    (hAssigned : Assigned x f) (hFactors : FactorBounds f)
    (hId : lowIdentity x.F.energy (spectralComparison x))
    (A : Shear c) (W : WhiteBasis) (hx : x.θ.boundary = A.boundary S W)
    {a r₀ : ℝ} (ha : 0 < a) (hr₀ : 0 < r₀)
    (hParticle : ∀ v, boundedEnergy x a v → f.particle v = v ∧ f.particle.symm v = v)
    (hRadial : ClosingListHomogeneous (x := x) f.radial r₀)
    (hRadialInv : ClosingListHomogeneous (x := x) f.radial.symm r₀)
    (hPrices : ∀ (L b : ℕ → ℝ), Tendsto L atTop atTop → Tendsto (countScale L b) atTop (𝓝 0) →
      ∀ (d : History), closing c d → scalarList c d →
        let U := fun n => comoving x (L n) (unitaryOp (exitRun w d (L n) (b n)))
        ClosingListLowPrices x.F.energy U L ∧ ClosingListGlobalPrices x.F.energy U)
    (hNorm : ∀ (L b : ℕ → ℝ), SmallSignal L b → Tendsto (countScale L b) atTop (𝓝 0) →
      ∀ (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z)) {r : Amp},
        Canonical.ReturnWave B (closingPulse c T z hz) r →
        ∃ γ, ClosingListNormOnCaps w (closingPulse c T z hz) r L b γ)
    (hPulse : ∀ (L b : ℕ → ℝ), SmallSignal L b → Tendsto (countScale L b) atTop (𝓝 0) →
      ∀ (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z)),
        ScalarOnly (amplitude c.hbar z) → ∀ {r : Amp},
        Canonical.ReturnWave B (closingPulse c T z hz) r →
        (∀ᶠ n in atTop, (L n)^(-(2*(7/2:ℝ)+3)) ≤ closingRareScale L b n) →
        (∀ m : ℕ, ∃ K, ∀ᶠ n in atTop, x.F.energy.graphBound m
          (closingSpectralRun w (closingPulse c T z hz) (L n) (b n) x.F.o) K) →
        ClosingListPulseOriented w S (closingPulse c T z hz) r L b)
    {L b : ℕ → ℝ} (hsmall : SmallSignal L b) (hs : Tendsto (countScale L b) atTop (𝓝 0))
    {d : History} (hd : closing c d) (hdS : scalarList c d) {r : Amp}
    (hr : Canonical.ReturnWave B d r) : Rare w d r L b := by
  obtain ⟨D₀, hD₀, _, _, hRows⟩ :=
    closingList_registered_stoneRows w A S W hx hF hAssigned d hd.1 hdS 0 le_rfl
  have hStoneDilated : ∀ᶠ ℓ : ℝ in atTop, ∃ v K,
      ClosingListStoneRows w ℓ d v K ∧ K ≤ D₀*ℓ^(7/2 : ℝ) :=
    hRows.mono fun _ ⟨v, K, hK, hN, _⟩ => ⟨v, K, hK, hN⟩
  have hStone := hsmall.1.eventually hStoneDilated
  refine closingList_rare_of_moderate_and_stone w B S hF (assigned_spectral_vacuum hAssigned)
    hd hr hsmall hs (C := 7/2) (by norm_num) hD₀ hStone ?_ ?_
  · intro L' b' hL' hs'
    exact closingList_quiet_exitGraph_of_prices w d S hF hAssigned hFactors ha hr₀ hParticle
      hRadial hRadialInv hL' (hPrices L' b' hL' hs' d hd hdS)
  · intro b' hsmall' hs' hScale
    have hCarry := closingList_rareSuffixCarry_moderate w B S hF hAssigned hFactors ha hr₀
      hParticle hRadial hRadialInv hsmall' (by norm_num : 0 ≤ 2*(7/2 : ℝ)+3) hScale
      (hPrices L b' hsmall'.1 hs')
    refine closingList_rareExpansion_of_pulses w B S hF L b' hsmall' ?_ hCarry hd hdS hr
    intro T z hz hzS r hr
    have hPr := hPrices L b' hsmall'.1 hs' (closingPulse c T z hz)
      (closingPulse_closing c T z hz) (closingPulse_scalarList c T z hz hzS)
    have hExit := closingList_carryColumn_assigned w (closingPulse c T z hz) S hF
      hAssigned hFactors ha hr₀ hParticle hRadial hRadialInv hsmall'.1 hPr.1 hPr.2 le_rfl
      (closingList_vacuum_carryColumn (x := x) L)
    have hQuiet (m : ℕ) : ∃ K, ∀ᶠ n in atTop, x.F.energy.graphBound m
        (closingSpectralRun w (closingPulse c T z hz) (L n) (b' n) x.F.o) K := by
      simpa only [Real.rpow_zero, mul_one] using hExit.high m (Nat.cast_nonneg m)
    obtain ⟨q, v, u, hCols, hq, hErr⟩ := hPulse L b' hsmall' hs' T z hz hzS hr hScale hQuiet
    obtain ⟨γ, hγ⟩ := hNorm L b' hsmall' hs' T z hz hr
    exact ⟨q, v, u, hCols, closingList_rareExpansion_of_oriented_vacuum
      w B S hF hId (closingPulse_closing c T z hz) hr hsmall' hs' hγ hCols hq hErr⟩

/-- An oriented pulse vacuum expansion, the bounded-count pulse norm,
and whole-word physical graph prices give the exact rare law at every
quiet scale on the assigned radial registration. -/
theorem closingList_rare_of_installed_pulses (w : Field x) (B : Canonical.Background x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {f : Factors x}
    (hAssigned : Assigned x f) (hFactors : FactorBounds f)
    (hId : lowIdentity x.F.energy (spectralComparison x))
    (A : Shear c) (W : WhiteBasis) (hx : x.θ.boundary = A.boundary S W)
    {a r₀ : ℝ} (ha : 0 < a) (hr₀ : 0 < r₀)
    (hParticle : ∀ v, boundedEnergy x a v → f.particle v = v ∧ f.particle.symm v = v)
    (hRadial : ClosingListHomogeneous (x := x) f.radial r₀)
    (hRadialInv : ClosingListHomogeneous (x := x) f.radial.symm r₀)
    (hPrices : ∀ (L b : ℕ → ℝ), Tendsto L atTop atTop → Tendsto (countScale L b) atTop (𝓝 0) →
      ∀ (d : History), closing c d → scalarList c d →
        let U := fun n => comoving x (L n) (unitaryOp (exitRun w d (L n) (b n)))
        ClosingListLowPrices x.F.energy U L ∧ ClosingListGlobalPrices x.F.energy U)
    (hNorm : ∀ (L b : ℕ → ℝ), SmallSignal L b → Tendsto (countScale L b) atTop (𝓝 0) →
      ∀ (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z)) {r : Amp},
        Canonical.ReturnWave B (closingPulse c T z hz) r →
        ∃ γ, ClosingListNormOnCaps w (closingPulse c T z hz) r L b γ)
    (hPulse : ∀ (L b : ℕ → ℝ), SmallSignal L b → Tendsto (countScale L b) atTop (𝓝 0) →
      ∀ (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z)),
        ScalarOnly (amplitude c.hbar z) → ∀ {r : Amp},
        Canonical.ReturnWave B (closingPulse c T z hz) r →
        ClosingListPulseOriented w S (closingPulse c T z hz) r L b)
    {L b : ℕ → ℝ} (hsmall : SmallSignal L b) (hs : Tendsto (countScale L b) atTop (𝓝 0))
    {d : History} (hd : closing c d) (hdS : scalarList c d) {r : Amp}
    (hr : Canonical.ReturnWave B d r) : Rare w d r L b := by
  refine closingList_rare_of_installed_moderate w B S hF hAssigned hFactors hId A W hx
    ha hr₀ hParticle hRadial hRadialInv hPrices hNorm ?_ hsmall hs hd hdS hr
  intro L' b' hsmall' hs' T z hz hzS r' hr' _ _
  exact hPulse L' b' hsmall' hs' T z hz hzS hr'

end QG.Scalar.Dynamics.Radiation
