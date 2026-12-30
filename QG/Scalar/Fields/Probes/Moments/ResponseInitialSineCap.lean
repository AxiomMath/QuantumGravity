import QG.Scalar.Fields.Probes.Moments.ResponseInitialPhysicalPrice
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEnergyProjection

/-! The ordinary energy cap of the completed initial sine column. -/

noncomputable section
open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Recognition QG.Spectral

namespace QG.Scalar.Fields
open QG.Scalar.Microscopic QG.Boson
open QG.Canonical.BH.IdleLaw (Feed Live)
open QG.Canonical.BindingRanges (emissionPrice)
open RadialEmissionBank (PhysicalSources physicalLevels physicalLevel_energy)
open private mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private energy_fixes_superset r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph
open private response_projection_supported from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand

variable {c : Constants} {x : Realized c} {f : Factors x} {F : Barrier}
  {w : Field x} {J : ℝ} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b}

/-- The actual admitted band from the selected polygon source and the
8r reserve band bound the whole defect-corrected sine column in the
original Fock law. The scale of this row is r^(5/3), with price exactly r. -/
theorem response_selected_initial_sine_cap
    (A : PhysicalStationaryOpening.Family B)
    (G : ∀ s : Live B, Feed p (A.table.atKey s))
    (windows : ∀ s : Live B, PhysicalPolygonResidualSupport.Windows s.val (G s).bodies.C)
    (S : PhysicalSources x)
    (actions : (PhysicalSelectedEmissionCopies.source A G windows S).PhysicalIntertwining)
    (clock : PhysicalClockFactor.Inputs (PhysicalSelectedEmissionCopies.factorInputs
      A G windows S actions) f)
    (hSecond : ∀ j v, PhysicalSecondColumns.dyad
      (PhysicalSelectedEmissionCopies.factorInputs A G windows S actions) j
      ((clock.defect j).second v) = (clock.defect j).second v) :
    ∃ C ≥ (0 : ℝ), ∀ (j : ℕ) (u : x.H.E),
      let scale := r j ^ (5/3 : ℝ)
      let out := response_initialClockColumn clock u (j, true)
      1 ≤ scale ∧ scale ^ (3/5 : ℝ) = r j ∧
        (∀ᵐ e ∂x.F.energy.law out, e ≤ C * scale) := by
  let E := PhysicalSelectedEmissionCopies.factorInputs A G windows S actions
  let banks := PhysicalSelectedEmissionCopies.bank A G windows S actions
  obtain ⟨lo, hLo, hi, hHi, hAdmitted⟩ :=
    PhysicalPolygonEnergyProjection.source_admitted_bands A G windows S
  have hHi₀ : 0 ≤ hi := by linarith
  refine ⟨c.mass * hi, mul_nonneg mass_pos.le hHi₀, ?_⟩
  intro j u scale out
  have hr := r_one_le j
  have hr₀ := zero_le_one.trans hr
  have hrScale : r j ≤ scale := by
    simpa only [scale, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hr (show (1 : ℝ) ≤ 5/3 by norm_num)
  let cap := c.mass * hi * scale
  let P := x.F.energy.P (Iic cap)
  have hAdmittedCap (v : x.H.E) : P (E.source.level 0 (j, true) v) =
      E.source.level 0 (j, true) v := by
    exact energy_fixes_superset x measurableSet_Icc measurableSet_Iic (fun _ he => he.2)
      (hAdmitted 0 j v)
  have hReserveCap (v : x.H.E) : P (E.source.level 0 (j, false) v) =
      E.source.level 0 (j, false) v := by
    rw [E.defectLevel]
    apply energy_fixes_superset x measurableSet_Icc measurableSet_Iic _
      (physicalLevel_energy banks false 0 j v)
    intro e he
    refine he.2.trans ?_
    have hUpper : emissionPrice false j + 1 ≤ hi * scale := by
      simp only [emissionPrice, Bool.false_eq_true, ite_false]
      calc
        8 * r j + 1 ≤ 17 * r j := by linarith
        _ ≤ hi * r j := mul_le_mul_of_nonneg_right hHi hr₀
        _ ≤ hi * scale := mul_le_mul_of_nonneg_left hrScale hHi₀
    simpa only [cap, mul_assoc] using mul_le_mul_of_nonneg_left hUpper mass_pos.le
  have hOut : P out = out := by
    change P ((clock.defect j).second (PhysicalClockFactor.sine clock j u)) =
      (clock.defect j).second (PhysicalClockFactor.sine clock j u)
    let v := (clock.defect j).second (PhysicalClockFactor.sine clock j u)
    have hSum : E.source.level 0 (j, true) v + E.source.level 0 (j, false) v = v :=
      hSecond j (PhysicalClockFactor.sine clock j u)
    change P v = v
    calc
      _ = P (E.source.level 0 (j, true) v + E.source.level 0 (j, false) v) := congrArg P hSum.symm
      _ = _ := by rw [map_add, hAdmittedCap, hReserveCap, hSum]
  have hScale : scale ^ (3/5 : ℝ) = r j := by
    dsimp only [scale]
    rw [← Real.rpow_mul hr₀, show (5/3 : ℝ) * (3/5) = 1 by norm_num, Real.rpow_one]
  have hCap := response_projection_supported x.F.energy (F := Iic cap) measurableSet_Iic out
  rw [show x.F.energy.P (Iic cap) out = out from hOut] at hCap
  exact ⟨hr.trans hrScale, hScale, hCap⟩

end QG.Scalar.Fields
