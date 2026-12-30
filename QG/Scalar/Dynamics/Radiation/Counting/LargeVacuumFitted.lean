import QG.Scalar.Dynamics.Radiation.Counting.LargeFittedMoments
import QG.Scalar.Dynamics.Radiation.Counting.SharpExitPolynomial
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListVacuumCharge
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetSplit

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {d : History} {r : Amp} {L b : ℕ → ℝ}

/-- Fitted subsequences give the divergent-count vacuum law on the full sequence. -/
theorem vacuumMany_of_fitted (w : Field x) (f : Factors x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    (hf : Assigned x f) (hFactors : Canonical.FactorBounds f)
    (hd : closing c d) (hr : Canonical.ReturnWave e d r)
    (hs : SmallSignal L b) (ht : Tendsto (countScale L b) atTop atTop)
    (hExtract : ∀ {P : ℕ → Prop}, (∃ᶠ n in atTop, P n) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ n, P (φ n)) ∧
        ∃ y grad fit, FittedEndpoint e d (L ∘ φ) (b ∘ φ) y grad fit ∧
          FittedMomentPrices w f S d (L ∘ φ) (b ∘ φ) y grad fit) :
    VacuumMany w d r L b := by
  obtain ⟨ν, hν, hGauss⟩ := charge_gaussian c hr.1 hr.2.1
  apply vacuumMany_of_exit w d hr hs.1
  refine largeExitOn_of_extraction w d r {x.o} ?_
  intro P hP
  obtain ⟨φ, hMono, hφ, y, grad, fit, hEnd, hPrices⟩ := hExtract hP
  have hTop := hMono.tendsto_atTop
  have hSmall : SmallSignal (L ∘ φ) (b ∘ φ) := ⟨hs.1.comp hTop, hs.2.comp hTop⟩
  have hCount : Tendsto (countScale (L ∘ φ) (b ∘ φ)) atTop atTop := ht.comp hTop
  have hVac : ExitVacuumPrices w d (L ∘ φ) (b ∘ φ) :=
    closingList_vacuum_price w A S B hx hF hf hFactors hd hSmall
  obtain ⟨hCentre, hMoments⟩ := chargeMoments_of_fitted_prices_of_vacuum w f S hVac
    hr hSmall hCount hEnd hPrices
  have hCharge := closingList_vacuum_charge w d r hSmall hCount hCentre (hMoments ν hν hGauss)
  refine ⟨φ, hφ, ?_, _, hMoments⟩
  intro v hv
  rcases Set.mem_singleton_iff.mp hv with rfl
  exact hCharge

end QG.Scalar.Dynamics.Radiation
