import QG.Scalar.Laboratory.Communication.Offers.StageDesign
import QG.Scalar.Laboratory.Communication.Controllers.ControllerCharge
import QG.Scalar.Laboratory.Communication.Offers.PositionBudget
import QG.Scalar.Laboratory.Communication.Controllers.RetainRows
import QG.Scalar.Laboratory.Communication.Controllers.RetainEquipment
import QG.Scalar.Laboratory.Communication.Controllers.UniformFlightBand
import QG.Scalar.Laboratory.Communication.Controllers.UniformChargeBefore

/-! Uniform width, centre cut, and charge allowances before registration. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Recognition Canonical.Timing
open ScalarModel.Lab (Forty centres packet)
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-- Choose the width and the dyad threshold on the elementary chart.
The charge estimates apply to the actual projection and residual order. -/
theorem StageDesign.uniform_charge {c : Constants} {k : ℕ} (A : StageDesign (baseField c) k)
    (K : ℝ) :
    ∃ ξ > (0 : ℝ), ∀ b : Budget k, b.width ≤ ξ →
      ∀ᶠ j in atTop, ∀ (r : Registration c) {l : ℕ}, l ≤ graphOrder k →
        ChargeResidualBound r.x l K →
        ∀ (E : Equipment r.field (physicalS j) (linkCount k))
          (U : StockBand E.modes j (tolerance k)),
          E.D = ScaledSpares.stageOrdinary (r.equipment A.E) E →
          U.B = QG.Scalar.Laboratory.LabTriangle.triangle → U.E = b.packet →
          U.d = carry (A.E.B.scaling (physicalS j)) A.K.d → Assigned r.x r.factors →
          PositionBudget U A.η ∧ ∀ s (σ : State r.x.H),
            ProgrammeCosts U (graphOrder k) E.ordinaryRows σ (A.K.scaledPulse A.encoding j s) →
            ProgrammeCharge U E.ordinaryRows σ (tolerance k / 4 * c.mass) := by
  have hε : 0 < tolerance k := by unfold tolerance linkCount; positivity
  have hOrder : 2 ≤ graphOrder k := by unfold graphOrder; omega
  obtain ⟨D, hD, hAllowance⟩ := eventually_chargeAllowance (x := base c) (graphOrder k) hOrder
    K (tolerance k) hε
  obtain ⟨L₀, _, hLip⟩ := uniform_dialAt_lipschitz (PresetScale.unit_fock A.E) A.K.conjugate
  obtain ⟨ξRadial, hξRadial, R, hR, β, hβ, hRadial⟩ := eventually_radial_of_centreCuts c D L₀ hD
  obtain ⟨ξPosition, hξPosition, hPosition⟩ := A.K.positionBudget A.small
  have hDrive : ∀ᶠ j : ℕ in atTop, ‖A.K.d‖ ≤ (j : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  refine ⟨min ξPosition ξRadial, lt_min hξPosition hξRadial, ?_⟩
  intro b hb
  obtain ⟨hbPosition, hbRadial⟩ := le_min_iff.mp hb
  filter_upwards [hAllowance, hDrive, hRadial b.width b.pos hbRadial,
    A.K.eventually_centreCuts A.encoding (baseField c) R β hR hβ]
    with j hAllowance hDrive hRadial hCuts
  obtain ⟨hj, hAllowance⟩ := hAllowance
  intro r l hl hResidual E U hOrd hTriangle hPackets hCarry hAssigned
  let E₀ := r.before E
  let U₀ := r.baseBand (A₀ := E₀.modes) rfl rfl U
  have hOrd₀ : E₀.D = ScaledSpares.stageOrdinary A.E E₀ := r.before_ordinary A.E E hOrd
  have hRows : E₀.ordinaryRows = E.ordinaryRows := r.before_rows A.E E hOrd
  have hWait : lowWait U₀ = lowWait U := rfl
  have hPosition₀ := hPosition b.width b.pos hbPosition U₀ hPackets hCarry
  obtain ⟨L₁, hLipPosition, hPayPosition⟩ := hPosition₀
  refine ⟨⟨L₁, hLipPosition, hPayPosition⟩, ?_⟩
  have hKernel : ‖U.kernel‖ ≤ (j : ℝ) := by
    rw [kernel_eq U hTriangle hj]
    refine (interaction_norm _ _ _).trans ?_
    rw [hCarry]
    exact (carryBound _ _).trans hDrive
  obtain ⟨hBare, hFlagged⟩ := hAllowance U₀ hKernel
  intro s σ hCost
  refine hCost.charge hj hl hD.le hResidual ?_ hBare hFlagged
  intro Q hQ t ht h hh
  have hQ₀ : Q ∈ returns E₀.ordinaryRows := by rwa [hRows]
  obtain ⟨z, he, hn, hMass, hError⟩ := hCuts E₀ U₀ hOrd₀ hCarry s Q hQ₀ t h
  rw [hWait] at hError
  exact hRadial r.x U hAssigned hTriangle hPackets (by rw [hCarry]; exact hLip j)
    (A.K.scaledPulse A.encoding j s) Q (returns_norm E.ordinaryRows_norm Q hQ) t ht h hh
    z he hn hMass hError

end QG.Scalar.Measurements.Laboratory
