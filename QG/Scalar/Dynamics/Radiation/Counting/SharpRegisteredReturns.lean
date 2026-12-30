import QG.Scalar.Dynamics.Radiation.Counting.SharpReturns
import QG.Scalar.Integration.Calibration.RegisteredCalibrationComparison
import QG.Scalar.Integration.Placement.RegisteredClockShell
import QG.Scalar.Integration.Experiments.RegisteredCommonChart

/-! The calibrated factors and late support on the restricted registration. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson QG.Approximation Fields QG.Spectral
open QG.Canonical.BindingRanges
open QG.Scalar.Integration
open Scattering Scattering.ParticleCalibration

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

open private loss from QG.Scalar.Integration.Calibration.RegisteredCalibrationComparison

variable {c : Constants} {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)
    (F : FactorFamily (elementaryBoundary c)) {axes : WeightedAxes} {m : ℕ → ℕ}
    (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)

local notation "x" => D.final F p o
local notation "f" => D.factors F p o
local notation "w" => D.field F p o
set_option quotPrecheck false in
local notation "E₀" => (elementaryBoundary c).boundary.fock.energy

abbrev registeredLateSourceBlocks {J : ℝ} (d : Canonical.BH.HighClock x f J) : RegisteredClockBlocks :=
  ⟨d.s, d.line, d.H, d.join, d.put, d.separate⟩

/-- Passing to the smaller classical chart preserves the original placement,
physical Fock modes and the entire inverse-placed late source. -/
theorem sharpLateClockSourceSupport_of_shell {J lo hi : ℝ}
    (d : Canonical.BH.HighClock x f J) (h : (registeredLateSourceBlocks D F p o d).Shell F.placement lo hi) :
    LateClockSourceSupport d (1/20) := by
  intro j hj u
  exact h.hard j hj u

private theorem placement_smallGraphLoss {H : Hilbert} {E : Spectrum H}
    {U : Unitary H H} (hE : E.nonnegative)
    (h : ∀ t η, 0 < t → 0 < η → PowerOrderOn E U univ (t+η) t) :
    SmallGraphLoss E U := by
  intro t ht η hη
  rcases ht.eq_or_lt with rfl | ht
  · refine ⟨1, zero_le_one, fun v z hz => ⟨U v, (Spectral.powerZero _ _ _).mpr rfl, ?_⟩⟩
    have hzη : Graph (E.power η) v z := by simpa only [zero_add] using hz
    obtain ⟨y, hy, hyNorm⟩ := powerMono hE hη.le hzη
    calc
      ‖U v‖ = ‖v‖ := U.norm_map v
      _ = ‖y‖ := congrArg norm (Spectral.powerZero _ _ _ |>.mp hy)
      _ ≤ 1*‖z‖ := by simpa only [one_mul] using hyNorm
  obtain ⟨C, hC, hPrice⟩ := h t η ht hη
  exact ⟨C, hC, fun v z hz => hPrice v (mem_univ v) z hz⟩

/-- On the restricted final cut the two calibration factors and the two
support tests supply all six small losses of the installed sharpness proof.
The hard fraction is on the whole inverse-placed clock input. -/
theorem sharpReturns_of_registeredCalibration
    {windows : Canonical.RadialDelay.Windows} {start duration : ℝ} {first : ℕ} {T : Table c}
    (C : Calibration c windows start duration first T)
    {u : Packets (finalCut F p o)} {A : CollisionData}
    (hParticle : F.particle = C.particle)
    (hCal : RadialRegistration.Calibrated u A (registeredFactors F p o) windows start)
    {J : ℝ} {barrier : Barrier} {Y : Canonical.BH.System w f J barrier}
    {b : Radius} {cal : Body.Calibration b} {M : Body.Assignment f cal}
    (bind : Binding M) {table : Canonical.BH.IdleLaw.Table Y}
    {place : Canonical.BH.IdleLaw.Placement M table} {chart : Canonical.BH.IdleLaw.Chart place}
    (link : Canonical.BH.IdleLaw.Link place chart)
    (hLate : LateClockSourceSupport Y.clock (1/20))
    (hRegular : ∀ t ≥ (0:ℝ), PowerOrderOn E₀ F.regular.map.symm univ t t)
    (hPlacement : ∀ t η, 0 < t → 0 < η → PowerOrderOn E₀ F.placement.map.symm univ (t+η) t) :
    Canonical.SharpReturns w (D.background F p o) := by
  have hAssigned : Assigned x f :=
    (F.finalLaws.registeredAssignment p o (registeredFactors F p o) rfl rfl).1.2.2
  obtain ⟨⟨hParticle₀, hParticleInv⟩, hRadial, hRadialInv⟩ :=
    RegisteredCalibration.factors C F p o hParticle hCal
  have hNonneg : (x).F.energy.nonnegative := (freeOrbit (x).F c.quantum).positive
  have hRegularInv : SmallGraphLoss (x).F.energy (f).regular.symm := loss hNonneg hRegular
  have hPlacementInv : SmallGraphLoss (x).F.energy (f).placement.symm :=
    placement_smallGraphLoss hNonneg hPlacement
  exact sharpReturns_of_factors (D.background F p o) hAssigned bind link
    completedSectors (lateShear c) whiteBasis rfl (by norm_num) hLate
    hParticle₀ hParticleInv hRadial hRadialInv hRegularInv hPlacementInv
    (s := Ioi (0 : ℝ)) isOpen_Ioi ⟨1, Set.mem_Ioi.mpr (by norm_num)⟩ Set.Subset.rfl

end QG.Scalar.Dynamics.Radiation
