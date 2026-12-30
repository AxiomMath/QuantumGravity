import QG.Scalar.Dynamics.Radiation.Counting.SharpScheduledColour
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingSurroundingInstall
import QG.Scalar.Fields.Operators.Registered

/-! The scheduled half-order derivative on the selected physical registration. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Witness QG.Approximation QG.Spectral Scattering Canonical QG.Scalar.Fields
open QG.Scalar.Integration.RegisteredSplitting (Choice)

variable {c : Constants} {axes : WeightedAxes} {m : ℕ → ℕ}
  {N q₀ j₀ : ℕ} {ε : ℝ} {C : WickVertexCubeFamily N}

/-- On the registered scalar pulse, the derivative differs from the
filtered pair column by a subpower-over-scale error in the free half-order
energy graph. Both dates use the same selected radial schedule and rotation. -/
theorem rareReturn_scheduledClosing_selected_halfOrder
    (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert)
    {p : Packets (QG.Scalar.Integration.finalCut F plan o)} {A₀ : CollisionData} {start : ℝ}
    (Rdata : RadialProduct.Data p A₀ (QG.Scalar.Integration.registeredFactors F plan o))
    (Z : Choice c C q₀ ε j₀ Rdata.d.windows)
    (hcal : RadialRegistration.Calibrated p A₀ (QG.Scalar.Integration.registeredFactors F plan o)
      Rdata.d.windows start)
    (G : LowerClockGatedOperator p A₀ Rdata.ϑ Rdata.bands (c.mass * Rdata.M.B))
    (hrows : LowerOrdinaryRows p A₀) (hrsv : OrdinaryBandReserve p A₀)
    (hhalf : c.mass * Rdata.M.B ≤ c.mass / 2)
    (hShift : Rdata.low.shifts = hardShiftData c (mul_pos (planck_pos c) Rdata.M.low) hhalf)
    (Q : FactorMap (elementaryBoundary c))
    (hRegular : F.regular.map = Z.inner.map.trans Q.map)
    (hPlace : ExtraRotation.Principal (QG.Scalar.Integration.registeredFactors F plan o))
    (hLow : QG.Scalar.Integration.LowSectorIdentities F) {δ : ℝ} (hδ : 0 < δ)
    (hOuter : ∀ v, boundedEnergy (QG.Scalar.Integration.finalCut F plan o) δ v → Q.map v = v)
    (D : RareGapCut) (hFirst : D.first = Z.window.d) (hFirstStage : D.firstStage = j₀)
    (hProfile : D.rho = QG.Scalar.Integration.RegisteredSplitting.profile c)
    (hMatch : ∀ n, D.stage ((2:ℝ)^(Z.window.d+n)) = Rdata.d.windows.stage ((2:ℝ)^(Z.window.d+n)))
    (Tstage : ℕ → ℝ) (h₃ : 2 ≤ Tstage 3) (hGrow : ∀ j ≥ 3, Tstage j ^ 4 ≤ Tstage (j+1))
    (hStage : ∀ t, 3 < D.stage t → Tstage (D.stage t) ≤ t)
    (z : Label) (hz : Annular (amplitude c.hbar z)) (hs : ScalarOnly (amplitude c.hbar z))
    (T : ℝ) (L : ℕ → ℝ) (hL : Tendsto L atTop atTop) :
    let x := QG.Scalar.Integration.finalCut F plan o
    let w := Fields.field F.finalLaws plan o
    let hist := closingPulse c T z hz
    let hd := closingPulse_closing c T z hz
    ∃ E : ℕ → ℝ, subpower atTop L E 0 ∧ ∀ᶠ n in atTop,
      x.F.energy.graphBound (1/2)
        (rareReturn_exitDerivative w hist (L n) -
          rareReturn_filteredPairColumn completedSectors hist hd D (L n)) (E n/L n) := by
  intro x w hist hd
  let f := QG.Scalar.Integration.registeredFactors F plan o
  have hF : x.F = completedSectors.fock c.hbar := rfl
  have hx : x.θ.boundary = (lateShear c).boundary completedSectors whiteBasis := rfl
  have hAssigned : Assigned x f := (F.finalLaws.registeredAssignment plan o f rfl rfl).1.2.2
  have hControl : GraphControl x.F.energy (Q.map.trans f.radial) := (Q.trans F.radial).forward
  obtain ⟨r, R, hr, hrR, hSupp⟩ := hz.2.2
  have hR := hr.trans hrR
  obtain ⟨V, hV, hColour⟩ :=
    rareReturn_scheduledClosing_selected_colourBounds Z D hFirst hFirstStage hProfile hMatch
      Tstage h₃ hGrow hStage
  have hRegular' : f.regular = ((V 0 1).trans (V 1 1)).trans Q.map := by
    change F.regular.map = _
    rw [hRegular, hV]
    rfl
  obtain ⟨q, hq, hInstall⟩ := rareReturn_closingSurrounding_install completedSectors hF
    (lateShear c) whiteBasis D Z.window.d hFirst Tstage h₃ hGrow hStage V Q.map hRegular'
    hPlace hcal.ends hcal.core hcal.generator Rdata G hrows hrsv (mul_pos (planck_pos c) Rdata.M.low)
    hhalf hShift hδ hOuter hControl hr hR hz.1 hs hSupp T
  obtain ⟨K₁, K₂, hK₁, hK₂, hRates⟩ := hColour hr hR (Real.sqrt_nonneg _)
    ((by norm_num : (0:ℝ) ≤ 1/2).trans hq)
  obtain ⟨C₁, C₂, hC₁, hC₂, hSurrounding⟩ := hInstall hK₁ hK₂ hRates
  exact rareReturn_closingSurrounding_halfOrder hAssigned (QG.Scalar.Integration.registeredSupports F plan o hLow)
    w (lateShear c) completedSectors whiteBasis hx z hz hs T D Z.window.d V hr hR hq hSupp L hL
    hK₁ hK₂ hC₁ hC₂ hRates hSurrounding

end QG.Scalar.Dynamics.Radiation
