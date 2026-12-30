import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonCarrier
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonOccupationScreen

/-! Uniform polygon, packing and detector margins at the schedule's
existing live floor. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (Shape41 Packed reserve)
open QG.Canonical.PolygonView

namespace QG.Scalar.Microscopic.PhysicalLiveCarrier

open PhysicalPolygonRows (Windows)

/-- The polygon and packing floor can be chosen before the schedule,
collapse, incident and frame data. -/
theorem exists_floor : ∃ N : ℕ, ∀ s : IdleLaw.Setting, N ≤ s.1 →
    s.2.1 ∈ Icc (0.45 * r s.1) (2.1 * r s.1) →
    Windows s ∧ PackedRadialBins.Margin s ∧ 100 ≤ s.1 := by
  have hMass := PhysicalPolygonScale.eventually_mass_row_bounds
    PhysicalPolygonGauge.patchMargin PhysicalPolygonGauge.patchMargin
    PhysicalPolygonGauge.patchMargin_pos PhysicalPolygonGauge.patchMargin_pos
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have h : ∀ᶠ j : ℕ in atTop, ∀ s : IdleLaw.Setting, s.1 = j →
      s.2.1 ∈ Icc (0.45 * r j) (2.1 * r j) →
      Windows s ∧ PackedRadialBins.Margin s ∧ 100 ≤ j := by
    filter_upwards [hMass, hr.eventually_ge_atTop 5, eventually_ge_atTop 100] with j hw hr hj s hs hm
    exact ⟨hw s hs hm, PackedRadialBins.margin_of_mass (by linarith only [hm.1, hr]), hj⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  exact ⟨N, fun s hs hm => hN s.1 hs s rfl hm⟩

/-- The one floor applies to every live key of every compatible collapse. -/
theorem live_margins {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : QG.ScalarModel.BH.Barrier} {B : QG.Canonical.BH.System w f J F}
    {N : ℕ} (hN : ∀ s : IdleLaw.Setting, N ≤ s.1 →
      s.2.1 ∈ Icc (0.45 * r s.1) (2.1 * r s.1) →
      Windows s ∧ PackedRadialBins.Margin s ∧ 100 ≤ s.1)
    (hfloor : N ≤ B.clock.s.floor) (l : QG.Canonical.BH.IdleLaw.Live B) :
    Windows l.val ∧ PackedRadialBins.Margin l.val ∧ 100 ≤ l.val.1 :=
  hN l.val (hfloor.trans l.property.1.1) l.property.2.1

/-- The exact chart uses the TT-only shape and frame reader, regardless
of the scalar-detector parity. -/
theorem readsTT {ι : Type*} [Countable ι]
    (P : PhysicalPolygonArmPatches.Allocation ι PhysicalPolygonPoles.positivePatch) (colour : ι)
    {s : IdleLaw.Setting} {μ : Measure Mat3} (hw : Windows s) (hμ : uniformFrames μ) :
    PhysicalPolygonOccupationScreen.ReadsTT (PhysicalPolygonCarrier.chart P colour hw hμ) :=
  PhysicalPolygonOccupationScreen.readsTT_of_read _ (fun _ => rfl)

/-- The actual chart supplies the occupation screen at the original
setting once the existing floor pays the scalar frequency margin. -/
theorem scalarClockBand {ι : Type*} [Countable ι]
    (P : PhysicalPolygonArmPatches.Allocation ι PhysicalPolygonPoles.positivePatch) (colour : ι)
    {s : IdleLaw.Setting} {μ : Measure Mat3} (hw : Windows s) (hμ : uniformFrames μ)
    (hj : 100 ≤ s.1) :
    PhysicalPolygonOccupationScreen.ScalarClockBand (PhysicalPolygonCarrier.chart P colour hw hμ) :=
  PhysicalPolygonOccupationScreen.scalarClockBand_of_index _ hj

end QG.Scalar.Microscopic.PhysicalLiveCarrier
