import QG.Scalar.Dynamics.Radiation.Counting.FittedReturn
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalEndpointMoments
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalTangent
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalRestoreMoments

/-! The mixed moments at the actual exit, from reached insertions before
restoring the two changes of identification. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation
open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields QG.Scalar.Laboratory

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {d : History}
    {L b : ℕ → ℝ} {y grad : ℕ → Amp} {r : Amp} {F : ℝ → Amp → ℝ}

/-- The fitted Hamiltonian and gradient at the physical endpoint. -/
def FittedEndpoint (e : Canonical.Background x) (d : History) (L b : ℕ → ℝ)
    (y grad : ℕ → Amp) (F : ℝ → Amp → ℝ) : Prop :=
  FittedReturn e d b y ∧
  (∃ A : ℝ, ∀ᶠ n in atTop, |F (L n) (y n) - (normAmp (y n)) ^ 2| ≤ A * |b n| ^ 6) ∧
  ∀ m, ∃ B : ℝ, ∀ᶠ n in atTop, X m (grad n - y n) ∧
    xNorm m (grad n - y n) ≤ B * |b n| ^ 4

def fittedDisplacement (S : Sectors x.H) (L b : ℝ) (y : Amp) : Unitary x.H x.H :=
  (S.displacement ((L*b^2) • toAmp c ((b^2)⁻¹ • y))).trans (S.scaling L)

def fittedFrame (f : Factors x) (S : Sectors x.H) (L b : ℝ) (y : Amp) : Unitary x.H x.H :=
  ((fittedDisplacement (x := x) S L b y).trans f.radial).trans x.energyMap.symm

def freeChargeLabel (c : Constants) (b : ℝ) (y : Amp) (i : Index) : Amp :=
  weightedAmp (toAmp c ((b^2)⁻¹ • y)) fun k => at4 (quantum c k) i

def tangentChargeLabel (c : Constants) (b : ℝ) (y grad : Amp) : Index → Amp :=
  Fin.cases ((b^2)⁻¹ • toEnergy c grad) (fun j => freeChargeLabel c b y j.succ)

def clockVertical {H : Hilbert} (S : Sectors H) (f : Amp) : Spectrum H :=
  (oneDateLadder_exists S (clockLabel f).property).some.Y

/-- Both branches use the same normalized moving column and the same
nonlinear centre, at resolution b². A free endpoint is allowed in the
upper branch. -/
def FittedMomentPrices (w : Field x) (f : Factors x) (S : Sectors x.H) (d : History)
    (L b : ℕ → ℝ) (y grad : ℕ → Amp) (F : ℝ → Amp → ℝ) : Prop :=
  let C (n : ℕ) : Four := L n • (F (L n) (y n), flux (y n))
  let J (n : ℕ) := fittedFrame f S (L n) (b n) (y n)
  let small := {n | |b n| ≤ (L n)^(-(1/8:ℝ))}
  let g (n : ℕ) := freeChargeLabel c (b n) (y n)
  let g' (n : ℕ) := tangentChargeLabel c (b n) (y n) (grad n)
  ∃ (v : ℕ → x.H.E) (α : ℕ → ℂ) (V : ℕ → Unitary x.H x.H),
    (∀ n, ‖α n‖ = 1) ∧ (∀ᶠ n in atTop, ‖v n‖ = 1) ∧
    rapid atTop L (fun n => ‖v n - α n • exitRun w d (L n) (b n) x.o‖) ∧
    FittedClockPrices S J (fun _ => LinearIsometryEquiv.refl ℂ x.H.E)
      (fun n i => clockVertical S (g n i)) b C v (atTop ⊓ 𝓟 small) ∧
    FittedTangentAt S V (atTop ⊓ 𝓟 smallᶜ) ∧
    FittedClockPrices S J V (fun n i => clockVertical S (g' n i)) b C v (atTop ⊓ 𝓟 smallᶜ)

/-- The two ranges of normalized charge products give a single limit on
the original physical law. The Gaussian covariance may be singular. -/
theorem chargeMoments_of_fitted_prices_of_vacuum (w : Field x) (f : Factors x) (S : Sectors x.H)
    (hVac : ExitVacuumPrices w d L b)
    (hr : Canonical.ReturnWave e d r) (hsmall : SmallSignal L b)
    (hs : Tendsto (countScale L b) atTop atTop)
    (hEnd : FittedEndpoint e d L b y grad F)
    (hPrices : FittedMomentPrices w f S d L b y grad F) :
    let C (n : ℕ) : Four := L n • (F (L n) (y n), flux (y n))
    Tendsto (fun n => (L n*b n^4)⁻¹ • C n) atTop (𝓝 (meanCharge c r)) ∧
    ∀ ν : Measure Four, IsProbabilityMeasure ν →
      (∀ u, characteristic ν u = Real.exp (-quadCharge c r u / 2)) →
      ChargeMomentConvergence (fun n => (exitLaw w d (L n) (b n)).map
        (fun p => (b n ^ 2)⁻¹ • (p - C n))) ν := by
  intro C
  obtain ⟨hFit,⟨A,hF⟩,hGrad⟩ := hEnd
  obtain ⟨v,α,V,hα,hv,hClose,hLo,hV,hHi⟩ := hPrices
  obtain ⟨hU,hY⟩ := hFit.limits hr hsmall.2
  obtain ⟨B,hB⟩ := hGrad 1
  have hb₀ := tendsto_nhds_of_tendsto_nhdsWithin hsmall.2
  have hb : ∀ᶠ n in atTop, b n ≠ 0 := hsmall.2.eventually self_mem_nhdsWithin
  obtain ⟨hg,hg'⟩ := fittedEndpoint_labels_for_moment_frames c y grad hr.1 hr.2.1 hb hb₀
    hU (Eventually.of_forall (hFit.difference hr 1)) (hY 1) hB
  let J (n : ℕ) := fittedFrame f S (L n) (b n) (y n)
  let small := {n | |b n| ≤ (L n)^(-(1/8 : ℝ))}
  let g (n : ℕ) (i : Index) := clockLabel (freeChargeLabel c (b n) (y n) i)
  let g' (n : ℕ) (i : Index) := clockLabel (tangentChargeLabel c (b n) (y n) (grad n) i)
  let Lg (n : ℕ) (i : Index) := (oneDateLadder_exists S (g n i).property).some
  let Lg' (n : ℕ) (i : Index) := (oneDateLadder_exists S (g' n i).property).some
  have hLower : FittedClockWickComparison r b C v (atTop ⊓ 𝓟 small) :=
    fittedClock_wick_of_reached_suffixes S hr.1 hr.2.1 (hv.filter_mono inf_le_left) J
      (fun _ => LinearIsometryEquiv.refl ℂ x.H.E) g g Lg Lg
      (Eventually.of_forall fun _ _ _ _ => rfl) (LinearIsometryEquiv.refl ℂ _)
      (fun i => (clockLabel_tendsto (hg i)).mono_left inf_le_left) hLo
  have hUpper : FittedClockWickComparison r b C v (atTop ⊓ 𝓟 smallᶜ) :=
    fittedClock_wick_of_tangent S hr.1 hr.2.1 (hv.filter_mono inf_le_left) J V hV g' Lg'
      (fun i => (clockLabel_tendsto (hg' i)).mono_left inf_le_left) hHi
  obtain ⟨hu,hY₀⟩ := hFit.energy hr hsmall.2
  have hPhase : ∀ _ : ℕ, ‖(1:ℂ)‖ = 1 := fun _ => norm_one
  obtain ⟨hC,hRef⟩ := fittedEndpoint_centre_and_moment_convergence S v hr.1 hr.2.1
    hsmall.1 hs hb₀ y F hu hY₀ hF (fun _ => 1) (fun _ => 1) hPhase hPhase
    (by simpa only [one_smul] using hLower) (by simpa only [one_smul] using hUpper)
  exact ⟨hC,fun ν hν hChar => largePhysicalRestore_moments_of_vacuum w hsmall hs hVac
    hC hα hClose (hRef ν hν hChar)⟩

theorem chargeMoments_of_fitted_prices (w : Field x) (f : Factors x) (S : Sectors x.H)
    (hShift : PhysicalShift w)
    (hOrder : ∀ m ≥ (0:ℝ), QG.Scalar.Integration.PowerOrderOn x.F.energy x.energyMap univ m m)
    (hd : closing c d) (hr : Canonical.ReturnWave e d r) (hsmall : SmallSignal L b)
    (hs : Tendsto (countScale L b) atTop atTop)
    (hEnd : FittedEndpoint e d L b y grad F)
    (hPrices : FittedMomentPrices w f S d L b y grad F) :
    let C (n : ℕ) : Four := L n • (F (L n) (y n), flux (y n))
    Tendsto (fun n => (L n*b n^4)⁻¹ • C n) atTop (𝓝 (meanCharge c r)) ∧
    ∀ ν : Measure Four, IsProbabilityMeasure ν →
      (∀ u, characteristic ν u = Real.exp (-quadCharge c r u / 2)) →
      ChargeMomentConvergence (fun n => (exitLaw w d (L n) (b n)).map
        (fun p => (b n ^ 2)⁻¹ • (p - C n))) ν :=
  chargeMoments_of_fitted_prices_of_vacuum w f S (hShift.vacuum hd hsmall hOrder)
    hr hsmall hs hEnd hPrices

end QG.Scalar.Dynamics.Radiation
