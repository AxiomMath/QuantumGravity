import QG.Scalar.Dynamics.Einstein.Transport.OrbitBankTransfer
import QG.Scalar.Fields.Newton.Evolution.HighSolvedMenu
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitUnitComparison
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitUnitCut
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitUnitPrefix
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitUnitSolve

/-! `sp:II:dy:fit-theorem`. Fix the weighted chart before both delay functions. The
laboratory image and the constants use only the original bank. The cut uses the actual
delayed radial product. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition QG.Spectral Radiation
open Witness QG.Approximation Scattering Canonical Fields
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open QG.Scalar.Laboratory (newtonWindowCost)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

/-- One preparation and one extension cover every delayed physical
product with this bank. The second variation is pulled back using
the pointwise identity of the signed scalar at every auxiliary label. -/
theorem orbit_unit_before_delays (c : Constants) :
    ∃ a₀ > (0:ℝ), ∀ {A : CollisionData} (S : RadialRegistration.Selection c A)
      {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀),
      S.blocks.a ≤ a₀ → ∀ (ha : S.blocks.a ≤ highFlightCap c)
      (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
      (hAngular : HighTrialAngular S.design trial.stages),
    ∃ δ > (0:ℝ), ∃ τ > (0:ℝ),
    ∀ (S' : RadialRegistration.Selection c A)
      (trial' : ChosenTrial S'.fit completedSectors bits ℓ C₀), OrbitBankAgreement S trial S' trial' →
    ∀ {U : UpperClock.Data S'.design
      (physicalReserveData S'.core.fullSignedRealization S'.blocks (trialPhysicalLogCutoff c) S'.reserve)}
      {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon), cap ≤ δ → horizon ≤ τ →
    ∀ {axes : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
      (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
      (bnd : PhysicalRadialBounds S'.low U), U.fit = S'.fit →
      F.radial = RadialRegistration.factor S'.core bnd →
    ∀ {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ},
      WindowTests E (newtonWindowCost cost rate) S'.design.windows first →
      (∀ᶠ j in atTop, highSignedRate c C₀ ℓ S'.blocks.a bits old j ≤ |rate j|) →
      TrialOnsets S'.design.windows → (∀ᶠ j in atTop, broadThinCost bits ℓ j ≤ |rate j|) →
      S'.blocks.a ≤ broadThinCap c → (∀ᶠ j in atTop, bits j ≤ j) →
    ∀ (P : (ℕ → ℝ) → (ℕ → Amp) → Prop),
      (∀ {L x} {φ : ℕ → ℕ}, P L x → StrictMono φ → P (L ∘ φ) (x ∘ φ)) →
      (∀ {L x w}, P L x →
        BroadLabImage (high_solved_menu S trial ha hWide hAngular).choose L x w → P L w) →
    let ops := RadialRegistration.operating S'.core o
    OrbitActiveClock (D.background F p ops) (D.factors F p ops) (lateShear c)
      completedSectors S'.design.windows P := by
  obtain ⟨a₀,ha₀,compare⟩ := orbit_unit_comparison c
  refine ⟨a₀,ha₀,?_⟩
  intro A S bits ℓ C₀ trial hScale ha hWide hAngular
  obtain ⟨γ₁,hγ₁,solve⟩ := orbit_unit_solve S trial ha hWide hAngular
  obtain ⟨γ₂,hγ₂,menu⟩ := (high_solved_menu S trial ha hWide hAngular).choose_spec.2
  obtain ⟨δ,hδ,τ,hτ,choose⟩ := compare S trial hScale ha hWide hAngular (lt_min hγ₁ hγ₂)
  refine ⟨δ,hδ,τ,hτ,?_⟩
  intro S' trial' agree U r₀ cap horizon D hCap hTime axes m F p o bnd hU hr E cost rate old first windows
    hRate hW hPay hThin hSlow P hSub hImage ops
    L s x u t hL hl hp hx hHigh hs _ hu hSize ht hLimit hZero _
  have hClock := (high_orbit_floor hW hL hHigh).mono fun _ h => h.2
  obtain ⟨T,hT,hPrep,B,hLive,control⟩ := choose D hCap hTime hu hSize ht (lateShear c)
    hL hl hx hClock (hLimit 2) hZero
  have hT₀ := (abs_nonneg t).trans hT.le
  obtain ⟨y,z,grad,hArc,hEnergy,hSmall,hGrad⟩ :=
    solve hL hl hx hT₀ hClock hLive (hPrep.mono fun _ h => (le_min_iff.mp h).1)
  have motion := agree.motion (control hArc)
  have live' : ∀ᶠ n in atTop,
      HighLive (c.mass*S'.blocks.a) (L n*xNorm 0 (toEnergy c (x n))^2) (B n) := by
    rw [agree.scale]
    exact hLive
  have arc' : ∀ᶠ n in atTop, ∃ hl : 0 < L n,
      HighSolvedArc S' trial' hl (B n) (x n) T (y n) (z n) (grad n) :=
    hArc.mono fun _ h => ⟨h.choose,agree.arc h.choose_spec⟩
  refine orbit_unit_prefix hl hs hT hSub ?_
  intro r d hEnd hd hDates
  obtain ⟨w,W,hEntry,hExit,hCut,hScreen⟩ :=
    orbit_unit_cut S' trial' D F p o bnd hU hr windows hRate hW hPay hThin
      (agree.scale.trans_le ha) hSlow hWide hL hx hHigh hEnergy live' arc'
      (by rw [agree.scale]; exact hSmall) motion.orders hGrad hEnd hDates
  obtain ⟨hBound,hFree,hPositive⟩ := motion.exit hd hEntry hExit hScreen
  refine ⟨w,W,hImage hp ?_,hEntry,hCut,⟨2,hBound⟩,hFree,hPositive⟩
  refine menu (s := d) hL (orbit_bounded_input hx) hT₀ hClock hLive hArc
    (hPrep.mono fun _ h => (le_min_iff.mp h).2) ?_
  filter_upwards [hd.abs.eventually_le_const hT,hArc,hExit] with n date arc exit
  exact ⟨date,by rw [arc.choose_spec.agree (d n) date,exit]⟩

end QG.Scalar.Dynamics.Einstein
