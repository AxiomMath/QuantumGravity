import QG.Scalar.Laboratory.Communication.Controllers.OperatingTable
import QG.Scalar.Laboratory.Communication.Controllers.CentreRadial
import QG.Scalar.Laboratory.Communication.Offers.ProgrammeCharge

/-! All pre- and post-offer charge laws of one physical installation.
The residual order is fixed on the field, before any stage is chosen. -/

noncomputable section
open Filter

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel Boson Recognition Canonical.InstalledSupply Canonical.Timing
open ScalarModel.Lab (Program)

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {c : Constants} {x : Realized c} {w₀ w : Field x} {k m r j : ℕ}
  {E₀ : Equipment w₀ 1 (linkCount k)} {install₀ : Program → State x.H}
  {F₀ : Canonical.Spares.Frame E₀.D m} {M ρ κ δ R η : ℝ}
  {P : UnitTable E₀ install₀ F₀ (tolerance k) M ρ κ δ}

/-- A single allowance applies to every permitted projection, preparation
and returned state of the carried programme. -/
def UnitController.Charged (K : UnitController E₀ install₀ F₀ P R η r)
    (e : ℕ ≃ Occupations (StageIndex (linkCount k)) m r) (w : Field x) (b : Budget k)
    (j : ℕ) : Prop :=
  ∀ (E : Equipment w (physicalS j) (linkCount k)) (U : StockBand E.modes j (tolerance k)),
    E.D = ScaledSpares.stageOrdinary E₀ E → U.B = QG.Scalar.Laboratory.LabTriangle.triangle → U.E = b.packet →
    U.d = carry (E₀.B.scaling (physicalS j)) K.d →
    ∀ (s : Preset) (σ : State x.H),
      ProgrammeCosts U (graphOrder k) E.ordinaryRows σ (K.scaledPulse e j s) →
      ProgrammeCharge U E.ordinaryRows σ (tolerance k / 4 * c.mass)

theorem OperatingTable.charges {E : Equipment w (physicalS j) (linkCount k)}
    {U : StockBand E.modes j (tolerance k)}
    {K : UnitController E₀ install₀ F₀ P R η U.r}
    {e : ℕ ≃ Occupations (StageIndex (linkCount k)) m U.r}
    (T : OperatingTable E U K e) {b : Budget k} (hPacket : U.E = b.packet)
    (h : K.Charged e w b j) (s : Preset) :
    ProgrammeCharge U E.ordinaryRows (T.state s) (tolerance k / 4 * c.mass) :=
  h E U T.ordinary T.triangle hPacket T.drive s _ (T.costs s)

/-- The charge allowance can be imposed at the same time as installation.
The radius and mesh fields of the budget are still free after fixing width. -/
theorem UnitController.eventually_charged (H : SparePlan x (linkCount k))
    {F₀ : Canonical.Spares.Frame E₀.D H.m}
    {P : UnitTable E₀ install₀ F₀ (tolerance k) M ρ κ δ}
    (K : UnitController E₀ install₀ F₀ P R η r)
    (e : ℕ ≃ Occupations (StageIndex (linkCount k)) H.m r)
    (hFq : F₀.q = H.Q.q) (hFp : F₀.p = H.Q.p)
    (hUses : ∀ s, uses (P s).circle (StageParity.drive E₀.D 1))
    (w : Field x) (hOrders : QG.Scalar.Integration.RegisteredCutOrders x) {f : Factors x} (hA : Assigned x f)
    (hη : 2 * η ^ 2 < tolerance k ^ 2)
    {l : ℕ} {C : ℝ} (hResidual : ChargeResidualBound x l C) (hl : l ≤ graphOrder k) :
    ∃ ξ₀ > (0 : ℝ), ∀ b : Budget k, b.width ≤ ξ₀ →
      ∀ᶠ j : ℕ in atTop, K.Placeable e w hA b j ∧ K.Charged e w b j := by
  have ht : 0 < tolerance k := by unfold tolerance linkCount; positivity
  obtain ⟨ξ₁,h₁,hPlaced⟩ := K.eventually_placed H e hFq hFp hUses w hOrders hA hη
  obtain ⟨D,hD,hCharge⟩ := eventually_programmeCharge (graphOrder k) l
    (by unfold graphOrder; omega) hl C (tolerance k) ht hResidual
  obtain ⟨ξ₂,h₂,hRadial⟩ := K.eventually_centreRadial e w D hD
  refine ⟨min ξ₁ ξ₂, lt_min h₁ h₂, fun b hb => ?_⟩
  obtain ⟨hSmall,hWidth⟩ := le_min_iff.mp hb
  have hDrive : ∀ᶠ j : ℕ in atTop, ‖K.d‖ ≤ (j : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hPlaced b hSmall, hRadial b.width b.pos hWidth, hCharge, hDrive,
    eventually_ge_atTop 2] with j hPlace hRad hPay hd hj
  refine ⟨hPlace, ?_⟩
  intro E U hOrd hB hE hCarry s σ hCost
  have hKernel : ‖U.kernel‖ ≤ (j : ℝ) := by
    rw [kernel_eq U hB hj]
    refine (interaction_norm _ _ _).trans ?_
    rw [hCarry]
    exact (carryBound _ _).trans hd
  exact hPay U hKernel hCost (hRad E U hOrd hB hE hCarry hA s)

end QG.Scalar.Measurements.Laboratory
