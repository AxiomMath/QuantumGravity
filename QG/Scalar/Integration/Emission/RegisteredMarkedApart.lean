import QG.Scalar.Integration.Emission.RegisteredAllowed
import QG.Scalar.Integration.Emission.RegisteredPolygonSlots

/-! The marked polygon generators avoid the hard occupied range and satisfy the
clock admission tests on their original chart. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH Witness Boson
open QG.Scalar.Binding.OccupiedHard (HardFraction)
open QG.Scalar.Microscopic.PhysicalPolygonOccupationScreen (scalarClockBand_of_index)

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

/-- A fixed width allowance admits a single late floor for all the marked
polygon copies, hard operators, and copy depths. -/
theorem eventually_markedWavesApart (C₀ : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {IZ : Iso x.H x.H}
      (D : RawCopies x IZ C₀ N) {Q : Op x.H}, IsSelfAdjoint Q →
      (∀ v, HardFraction x (1/20) (Q v)) →
      ∀ d i u, u ∈ D.waves d i → Q u = 0 := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((eventually_generators_apart QG.Scalar.Binding.radiusCalibration (by norm_num : (0 : ℝ) < 1/20)).and
      (hr.eventually ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/10)).eventually_ge_atTop C₀)))
  filter_upwards [eventually_ge_atTop M] with N hN
  intro c x IZ D Q hQ hHard d i u hu
  obtain ⟨q, rfl, hWave⟩ := hu
  have h := hM (D.s q).1 (hN.trans (D.floor q))
  exact h.1 (D.copies q) rfl (D.band q) ((D.price q).trans (max_le h.2 le_rfl))
    (D.small q) hQ hHard d u hWave

/-- At a floor of at least 100, the chart gives the scalar band and the
TT reader for every generator, including those at depth zero. -/
theorem RawCopies.waves_allowed
    {c : Constants} {x : Realized c} {IZ : Iso x.H x.H} {C₀ : ℝ} {N : ℕ}
    (D : RawCopies x IZ C₀ N) (hN : 100 ≤ N) {d j : ℕ} {v : x.H.E}
    (hv : v ∈ D.waves d j) :
    ScalarModel.BH.IdleLaw.allowed x (r j) v := by
  obtain ⟨q, rfl, F, hF, z, f, hRange, hPlaced⟩ := hv
  exact placed_allowed (D.readsTT q)
    (scalarClockBand_of_index (D.chart q) (hN.trans (D.floor q))) hF hPlaced

end QG.Scalar.Integration.RegisteredEmission
