import QG.Scalar.Integration.Emission.RegisteredAdmittedBand
import QG.Scalar.Integration.Placement.RegisteredOccupiedProtection

/-! Hard laboratory columns without scalar vacancies lie in the
complement fixed by the admitted emission factor. -/

noncomputable section

open Filter
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.BH
open QG.Scalar.Binding (radiusCalibration)
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs physicalLevels physicalLevel_reads
  factorUnitary factorUnitary_fixes_complement)
open QG.Scalar.Microscopic.OpeningOccupiedRestrictions (AdmittedEnclosure)
open QG.Scalar.Integration.RegisteredEmission (PhysicalTuples eventually_placed_zero legProjection
  legProjection_apart admitted_level_zero)
open private apply_eq_zero_of_inner from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

theorem eventually_laboratory_emission (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {S : PhysicalSources x}
      {E : FactorInputs S} (Y : AdmittedEnclosure E),
      PhysicalTuples x C N Y.generators → ∀ {v : x.H.E},
      QG.Scalar.Binding.MovingCompatibility.NoScalarVacancyWaves x v →
      QG.Scalar.Binding.OccupiedHard.HardFraction x (1/40) v → factorUnitary E v = v := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((eventually_placed_zero radiusCalibration (ε := 1/40) (by norm_num)).and
      (hr.eventually ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/10)).eventually_ge_atTop C)))
  filter_upwards [eventually_ge_atTop M] with N hN
  intro c x S E Y hGen v hVacancy hHard
  have hRadial (side : Bool) (d j : ℕ) : (physicalLevels S side).level d j v = 0 := by
    apply apply_eq_zero_of_inner ((physicalLevels S side).projection d j).1
    exact fun w => QG.Scalar.Binding.MovingCompatibility.inner_eq_zero_of_noScalarVacancy _
      (physicalLevel_reads S side d j w) hVacancy
  refine (factorUnitary_fixes_complement E v ?_ (hRadial true)).1
  rintro d ⟨j, side⟩
  cases side
  · rw [E.defectLevel]
    exact hRadial false d j
  · apply apply_eq_zero_of_inner (E.source.projection d (j, true)).1
    intro w
    have hZero : legProjection x (1/40) (E.source.level d (j, true) w) = 0 := by
      refine admitted_level_zero Y d j ?_ w
      intro u hu
      obtain ⟨hj, _, _, _, _, _, _, _, _, _, _, hs, hmass, _, hC, hτ, hF, hv⟩ := hGen d j u hu
      have h := hM j (hN.trans hj)
      exact h.1 hs hmass (hC.trans (max_le h.2 le_rfl)) hτ hF hv
    exact inner_eq_zero_symm.mp (legProjection_apart hZero hHard)

end QG.Scalar.Measurements.Laboratory
