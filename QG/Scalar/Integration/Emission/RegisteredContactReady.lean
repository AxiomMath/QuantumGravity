import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryStageContact
import QG.Scalar.Integration.Emission.RegisteredContactExit

/-! The stage design and ready contact chosen before the realized system. -/

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PartnerPorts
open QG.Canonical.BH.IdleLaw (Live)
open QG.Scalar.Records (degreeLines refiningMesh)
open scoped Classical Topology

namespace QG.Scalar.Integration.RegisteredEmission

open QG.Scalar.Microscopic
open QG.Scalar.Microscopic.PhysicalStationaryOpening (ReadyContact StageDesign openingPorts partnerFrame)
open private meshReciprocal meshReciprocal_bounds from QG.Scalar.BlackHoles.Records.Histories.Mesh

set_option autoImplicit false

/-- Choose the stage design and a common late floor for all realized systems. -/
theorem exists_ready_design (k : ℕ) (Cmin A : ℝ) (hA : 8 * Real.pi + 2 < A) :
    ∃ D : StageDesign, D.A = A ∧ Cmin ≤ D.C ∧
      ∀ᶠ j : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {w : Field x}
        {f : Factors x} {J : ℝ} {F : Barrier} (B : QG.Canonical.BH.System w f J F),
        D.datedExitReady B k j ∧
          ∀ l : Live B, l.val.1 = j → ∀ L : LivePartnerLayout B.clock.s l.val,
            Nonempty (ReadyContact B (D.mesh L k) L rfl) := by
  let ρ := (refiningMesh k).rate
  let a := meshReciprocal k
  let H := (k : ℝ) + 2
  let K := ((degreeLines k).card : ℝ)
  have hρ : 0 < ρ := (refiningMesh k).positive.2.2.2.2.2.1
  have ha : 0 < a := (meshReciprocal_bounds k).1
  have hx₀ : 0 < a / 2 := half_pos ha
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hA₀ : 0 ≤ A := by linarith only [hA, Real.pi_pos]
  obtain ⟨Closs, loss⟩ := stationaryAllocation_lossAxes_uniform_largeMass ρ a (a / 2) H K 1
    hρ ha hx₀ hH hK zero_lt_one
  obtain ⟨Ctrace, trace⟩ := stationaryTrace_uniform_largeMass ρ a (a / 2) H K
    hρ ha hx₀ hH hK
  let C₀ := max Closs Ctrace
  let C := max (max C₀ Cmin) (max 2 (max (partnerPortGridPrice 1 6 : ℝ) (Real.pi ^ 4 / 4)))
  have hC₂ : 2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₁ : 1 < C := (by norm_num : (1 : ℝ) < 2).trans_le hC₂
  have hC : (partnerPortGridPrice 1 6 : ℝ) ≤ C :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hframe : Real.pi ^ 4 / 4 ≤ C :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC₀ : C₀ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  let D : StageDesign := ⟨C, A, hC₁, hC, hframe, hA⟩
  refine ⟨D, rfl, (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  obtain ⟨Mloss, loss⟩ := loss C
  obtain ⟨Mtrace, trace⟩ := trace C
  obtain ⟨Mfit, fit⟩ := terminalFit_largeMass A C hA₀
  obtain ⟨Msep, separate⟩ := terminal_not_main_largeMass C (a / 2) hx₀
  let Cp := partnerPortWindowConstant 6
  let M₀ := max (max Mloss Mtrace) (max Mfit Msep)
  have hR : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [eventually_datedExitReady k D, hR.eventually_ge_atTop (3 * M₀),
    eventually_stationaryOpeningEntry C (a / 2) hx₀,
    eventually_stationaryOpeningMargins C H Cp ρ hC₁.le hH (partnerPortWindowConstant_gt_one 6).le hρ]
    with j hExit hlarge hEntry hMargins c x w f J F B
  refine ⟨hExit B, ?_⟩
  intro l hl L
  let d := D.mesh L k
  have hprice : L.price = d.partner := rfl
  have hwidth : 1 ≤ d.high - d.low := by
    change 1 ≤ (k : ℝ) + 2 - meshReciprocal k
    linarith only [(meshReciprocal_bounds k).2, Nat.cast_nonneg (α := ℝ) k]
  have hr : 0 ≤ r l.val.1 := by unfold r; positivity
  have hlow : r j / 3 ≤ l.val.2.1 := by
    rw [← hl]
    linarith only [l.property.2.1.1, hr]
  have hhigh : l.val.2.1 ≤ 3 * r j := by
    rw [← hl]
    linarith only [l.property.2.1.2, hr]
  have hM₀ : M₀ ≤ l.val.2.1 := by linarith only [hlarge, hlow]
  obtain ⟨hM, hlog, lossAxis⟩ := loss ((le_max_left _ _).trans ((le_max_left _ _).trans hM₀))
    d le_rfl le_rfl le_rfl le_rfl le_rfl hwidth ((le_max_left _ _).trans hC₀) le_rfl
  let G : StationaryContactData d :=
    ⟨L.spacingPositive, hM, fun _ => 1, fun _ => one_mem _,
      separate ((le_max_right _ _).trans ((le_max_right _ _).trans hM₀)) d le_rfl le_rfl,
      fit ((le_max_left _ _).trans ((le_max_right _ _).trans hM₀)) d le_rfl le_rfl⟩
  let allocation := stationaryAllocation (d := d) hM hlog
  obtain ⟨_, hBand, hHigh, hThreshold⟩ := hEntry B l hl d le_rfl le_rfl
  obtain ⟨hLength, hOrdinary, hLower, hUpper, hCross, hCrossUpper, E, hClearance⟩ :=
    hMargins l.val hl hlow hhigh d le_rfl le_rfl le_rfl
  have hDesign : StationaryPartnerDesign (openingPorts B L hprice) :=
    ⟨hLength, hOrdinary, hLower, hUpper, hCross, hCrossUpper,
      physicalPartnerPorts_real x B.H F d L.integers (by decide : (0 : ℕ) < 6)
        L.codeBound L.scales (partnerFrame B l.val) PhysicalOpeningFrames.frameHaar_uniform hprice⟩
  refine ⟨⟨G, allocation, E, hDesign, hClearance, ?_, ?_, hBand, hHigh, hCross.trans_lt hThreshold⟩⟩
  · intro m hm
    obtain ⟨_, _, _, _, hRadiates⟩ := lossAxis m hm
    exact hRadiates F
  · intro G' m hm
    exact trace ((le_max_right _ _).trans ((le_max_left _ _).trans hM₀)) d
      le_rfl le_rfl le_rfl le_rfl le_rfl ((le_max_right _ _).trans hC₀) le_rfl
      (stationaryGates G' allocation F) m hm

end QG.Scalar.Integration.RegisteredEmission
