import QG.Scalar.Integration.Emission.RegisteredResidualShift
import QG.Scalar.Integration.Placement.RegisteredLateGrowth
import QG.Scalar.Integration.Placement.RegisteredPricedOpening

/-! The physical copy presentation on a registered carrier already
gives all six sharp orders for the four late maps. The prices and
floor here are selected before any of the openings. -/

noncomputable section

open Set

namespace QG.Scalar.Integration.RegisteredOpeningColumns

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation
open Canonical.BH.IdleLaw (Live Feed)
open QG.Scalar.Microscopic.PhysicalAdmittedDepths (mixedLevels)
open QG.Scalar.Microscopic.PhysicalAdmittedSignedGram (admitted_apart admitted_transport)
open QG.Scalar.Binding.GlobalTableSpectrum (floor)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {C τ K : ℝ}
    {D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration N C τ}
    {O : RegisteredOccupiedInputs D} (L : RegisteredOpeningColumns O)

theorem physicalGrowth (H : L.Bounds) (P : PrincipalFactors c)
    (hK : 17 ≤ K) (bands : RegisteredEmission.AllDepths C K N)
    (hn : 5 * ((floor N : ℝ) + 1/2)^4 ≤ r N)
    {axes : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
    {w : Field (finalCut F p o)} {f : Factors (finalCut F p o)} {J : ℝ} {barrier : Barrier}
    {Y : Canonical.BH.System w f J barrier} (W : QG.Scalar.Microscopic.PhysicalStationaryOpening.Family Y)
    {feed : ∀ s : Live Y, Feed QG.Scalar.Binding.radiusCalibration (W.table.atKey s)}
    {IZ : Iso (finalCut F p o).H (finalCut F p o).H}
    (copies : ∀ s : Live Y, Canonical.EmissionSpace.Copies QG.Scalar.Binding.radiusCalibration (W.table.atKey s).initial
      (feed s).bodies.τ (feed s).bodies.C (W.table.atKey s).d (W.table.atKey s).polygonShapes IZ)
    (hfloor : N ≤ Y.clock.s.floor) (hC : ∀ s, (feed s).bodies.C ≤ max C (r s.val.1 ^ (1/10:ℝ)))
    (hgen : L.generators.generators =
      QG.Scalar.Microscopic.PhysicalAdmittedDepths.generators (T := W.table) (feed := feed) copies)
    (source : L.bank.source =
      mixedLevels (T := W.table) (feed := feed) copies (registeredPhysicalSources L.sources F p o)
        (admitted_apart W feed copies) (admitted_transport W feed copies)) :
    RegisteredLateGrowth (L.family H P) ∧
      CompletionGrowth (elementaryBoundary c).boundary.fock.energy
        (QG.Scalar.Microscopic.RadialEmissionBank.completion L.bank) ∧
      RegisteredEmission.PhysicalTuples (elementaryInputs c).witness C N
        L.generators.generators := by
  have tuples := L.tuples F p o W (feed := feed) copies hfloor hC hgen
  have all := bands L.generators tuples
  have hr : 9 ≤ r Y.clock.s.floor := by
    have h₁ : (1024:ℝ) ≤ floor N := by exact_mod_cast (le_max_left 1024 N)
    calc
      _ ≤ 5 * (2:ℝ) ^ 4 := by norm_num
      _ ≤ 5 * ((floor N : ℝ) + 1/2)^4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by linarith) _) (by norm_num)
      _ ≤ r N := hn
      _ ≤ _ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hfloor
  have shift := RegisteredEmission.mixed_growth W (feed := feed) copies
    (registeredPhysicalSources L.sources F p o) (admitted_apart W feed copies)
    (admitted_transport W feed copies) (registeredPhysicalEmission L.bank F p o) source hr (K := K) all
  exact ⟨L.lateGrowth H P hK (all 0) shift,
    CutGrowth.emission L.bank L.onDyad hK (all 0) shift, tuples⟩

end QG.Scalar.Integration.RegisteredOpeningColumns
