import QG.Scalar.Integration.Experiments.RegisteredMarkedStarts

/-! Simultaneous bounds on a marked table of a supplied private schedule. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.Marked

open ScalarModel ScalarModel.BH Witness Canonical
open QG.Scalar.Microscopic.PhysicalLargeBodyOpening (Stored)
open ScalarModel.BH.IdleLaw (spacing)
open Canonical.BH.IdleLaw (Live Opening Bodies)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- The marked table and the opening tests use the same index. The body
estimate is uniform over every assigned system at a later clock floor. -/
structure TableBounds {c : Constants} {τ : ℝ} {N : ℕ}
    {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    (T : QG.Scalar.Binding.PrivateBinding.Table S N) (K Khead : ℝ) : Prop where
  floor : 4 ≤ N
  separate : RegisteredOpeningSeparation (max 22 S.C) N
  depths : RegisteredEmission.AllDepths (max 22 S.C) K N
  quiet : RegisteredQuiet.Admitted (max 22 S.C) N
  moving : 5 * ((QG.Scalar.Binding.GlobalTableSpectrum.floor N : ℝ) + 1 / 2) ^ 4 ≤ r N
  rows : RegisteredHead.Rows c N Khead
  price : ∀ j ≥ N, max 22 S.C ≤ (r j)^(1/10 : ℝ)
  fixed : ∀ {v : (elementaryInputs c).witness.H.E},
    QG.Scalar.Binding.OccupiedHard.HardFraction (elementaryInputs c).witness (1/20) v →
      (QG.Scalar.Binding.OccupiedReserve.marked T).fixed.fixed v = 0
  bodies : ∀ {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {barrier : Barrier}
    (Y : Canonical.BH.System w f J barrier),
    N ≤ Y.clock.s.floor → Assigned x f → ∀ (s : Live Y) (U : Opening Y s.val),
      Stored U QG.Scalar.Binding.radiusCalibration τ (max 22 S.C) → 0 < spacing s.val ∧
        ∃ V : Bodies QG.Scalar.Binding.radiusCalibration U, V.C = max 22 S.C ∧ V.τ = τ

/-- One pair of prices works at every sufficiently late marked table of
the supplied schedule, before choosing the registered clock. -/
theorem eventually_tables (c : Constants) {τ : ℝ} (hτ : τ ∈ Ioc 0 (1/2048))
    (S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ) :
    ∃ K ≥ (17 : ℝ), ∃ Khead ≥ (1 : ℝ),
      ∀ᶠ N : ℕ in atTop, ∃ T : QG.Scalar.Binding.PrivateBinding.Table S N, TableBounds T K Khead := by
  let C₀ := max 22 S.C
  have hC₀ : 22 ≤ C₀ := le_max_left _ _
  obtain ⟨K, hK, hBand⟩ := RegisteredEmission.eventually_admitted_band C₀
  obtain ⟨Khead, hKhead, hRows⟩ := RegisteredHead.rows c
  obtain ⟨firstHard, hHard⟩ := QG.Scalar.Binding.OccupiedHard.eventually_reserve_fixed_zero
    (x := (elementaryInputs c).witness) QG.Scalar.Binding.radiusCalibration (by norm_num : (0 : ℝ) < 1/20)
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨firstPrice, hPrice⟩ := eventually_atTop.mp (hr.eventually
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/10)).eventually_ge_atTop C₀))
  refine ⟨K, hK, Khead, hKhead, ?_⟩
  filter_upwards [QG.Scalar.Binding.PrivateBinding.eventually_table S, eventually_ge_atTop (4 : ℕ),
    eventually_registeredOpeningSeparation C₀, hBand, RegisteredQuiet.eventually_admitted C₀,
    eventually_registeredMovingFloor, hRows, eventually_ge_atTop firstPrice,
    eventually_ge_atTop firstHard, eventually_registeredOpeningBodies hC₀ hτ]
    with N T hFloor hSeparate hDepths hQuiet hMoving hNRows hNPrice hNHard hBodies
  refine ⟨T, {
    floor := hFloor
    separate := hSeparate
    depths := hDepths
    quiet := hQuiet
    moving := hMoving
    rows := hNRows
    price := fun j hj => hPrice j (hNPrice.trans hj)
    fixed := fun hv => hHard N hNHard (.marked T) hv
    bodies := ?_ }⟩
  intro x w f J barrier Y
  exact hBodies c x w f J barrier Y

end QG.Scalar.Integration.Marked
