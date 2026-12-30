import QG.Scalar.Laboratory.Communication.Offers.DatedTransfer
import QG.Scalar.Laboratory.Communication.Controllers.MonitoredTable
import QG.Scalar.Laboratory.Communication.Offers.OperatingClock
import QG.Scalar.Laboratory.Communication.Offers.OperatingTrajectory

/-! A preset retains the trajectory of the very circle used for its
dated comparisons and its signed operated estimates. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel Boson Canonical.InstalledSupply Canonical.Timing
open ScalarModel.Lab (Program Aperture perCut window pilotShift installedStock demodulated)
open AlignedReset (ordinaryReset)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {c : Constants} {x : Realized c} {w : Field x} {j n m d q : ℕ} {δ : ℝ}

local notation "S" => physicalS j

/-- The stock, time evolution and aperture have already been chosen
when an input, an alternative or a test date is supplied. -/
structure RunningPreset (E : Equipment w S n) (U : StockBand E.modes j δ)
    {F : Canonical.Spares.Frame U.D m} (physical : Frame U F q)
    (Z : Aperture w j d) (steps : ℕ) (install : Program → State x.H)
    (σ : State x.H) (s : Preset) (ρ : State x.H) where
  installed : U.D = E.D
  triangle : U.B = QG.Scalar.Laboratory.LabTriangle.triangle
  τ : State x.H
  η : ℝ
  R : DatedRun E U.D install s ρ δ
  H : Trajectory R.C
  block : blockClock U.modes R.C U.d s
  pulse : S * R.C.Δ < δ * window S n
  prepared : Canonical.Spares.prepared F U.modes R.C s τ σ ∧ physical.prepared R.C s ρ
  stock : installedStock x j ρ δ
  demod : demodulated U.labels U.E ρ τ δ
  position : PositionBudget U η
  centre : PhysicalCentreEstimates U H s τ
    (fun i => pilotShift E.modes (PresetTable.means E install s) (σ.vec i)) E.ordinaryRows η
  costs : ProgrammeCosts U q E.ordinaryRows ρ τ
  charge : ProgrammeCharge U E.ordinaryRows ρ (δ / 4 * c.mass)
  monitor : ∃ (Y : Hilbert) (V : x.H.E →L[ℂ] Y.E),
    (∀ v, ev v (apertureFailure Z) = ((‖V v‖ ^ 2 : ℝ) : ℂ)) ∧
    FlightMonitor U q E.ordinaryRows τ V (perCut n steps δ ^ 2 / 64)

/-- Reindex on the equipment's ordinary frame for its measured readouts. -/
def RunningPreset.dated {E : Equipment w S n} {U : StockBand E.modes j δ}
    {F : Canonical.Spares.Frame U.D m} {physical : Frame U F q}
    {Z : Aperture w j d} {steps : ℕ} {install : Program → State x.H}
    {σ : State x.H} {s : Preset} {ρ : State x.H}
    (P : RunningPreset E U physical Z steps install σ s ρ) :
    DatedRun E E.D install s ρ δ := P.installed ▸ P.R

variable {w₀ : Field x} {k : ℕ}
  {E₀ : Equipment w₀ 1 (linkCount k)} {install₀ : Program → State x.H}
  {F₀ : Canonical.Spares.Frame E₀.D m} {M γ κ L₀ r η B : ℝ}
  {P : UnitTable E₀ install₀ F₀ (tolerance k) M γ κ (tolerance k)}
  {E : Equipment w (physicalS j) (linkCount k)} {U : StockBand E.modes j (tolerance k)}
  {K : UnitController E₀ install₀ F₀ P r η U.r}
  {encoding : ℕ ≃ Occupations (StageIndex (linkCount k)) m U.r}
  {b : Budget k} {Z : Aperture w j d}

local notation "stage" => linkCount k
local notation "e" => L₀ * (3 / M) * 5 + κ

/-- Apply the measured comparison on the installed stock with the same
aperture monitor and price for every signed row of this preset. -/
theorem MonitoredTable.runningPreset (T : MonitoredTable E U K encoding b Z)
    {J : Unitary x.H x.H} (hJ : QG.Scalar.Laboratory.LabWorkingGauge E.modes J)
    {A : Op U.D.rem} (hA : ‖A‖ ≤ 1) (s : Preset)
    (hTransfer : WorkingTransfer U (graphOrder k) E.ordinaryRows (K.scaledPulse encoding j s) J A B)
    (hM : 0 < M) (hκ : 0 ≤ κ) (hL : 0 < L₀)
    (hRate : ∀ u ∈ Icc (-1 : ℝ) 4, ∑ i ∈ StageLayout.pilotModes stage,
      |deriv (PresetTable.means E₀ install₀ s i) u| ≤ L₀)
    (hη : 0 < η) (hHalf : η ≤ 1 / 2) (hWeight : 1 - η ≤ (P s).circle.weight U.r)
    (hPre : 512 * (η + e^2) ≤ B)
    (hPost : 512 * (η + 2 * (2 * e + Real.sqrt (90 / (stage : ℝ)^28))^2) ≤ B)
    (hB : 0 ≤ B) (hSmall : 4 * B < 1) (hBudget : 16 * B ≤ clockProjectionBudget stage 32 (tolerance k)) :
    Nonempty (RunningPreset E U T.Z Z b.steps (fun v => T.state (.inl v))
      (ordinaryReset T.F encoding) s (T.state s)) := by
  rcases T.toOperatingTable.exists_controlled_preset s hM hκ hL hRate with
    ⟨C,H,G,_,_,hW,_,_,_,hBlock,hPrepared,hCentre,⟨hw,hState⟩,hPulse,hControl⟩
  rcases hTransfer.datedRun (T.costs s) hJ hA encoding T.disjoint
      T.toOperatingTable.clockLadders T.toOperatingTable.clockSharpStock hControl H hCentre
      hη hHalf hw (hWeight.trans_eq hW.symm) hPre hPost hB hSmall hBudget with ⟨D,hC,_,_⟩
  subst C
  exact ⟨⟨T.installed,T.triangle,_,η,D,H,hBlock,hPulse,
    ⟨hPrepared,AlignedReset.prepared_of_physicalState_eq hState⟩,T.stock s,T.demod s,
    T.position,hCentre,T.costs s,T.charge s,T.H,T.V,T.factor,T.monitor s⟩⟩

end QG.Scalar.Measurements.Laboratory
