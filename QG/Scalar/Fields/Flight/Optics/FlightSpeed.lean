import QG.Scalar.Fields.Slices.ADMWaitBounds
import QG.Canonical.EnergyLabels
import QG.ScalarModel.NullFace

/-! Near-flat ADM speed and scalar seed support along the signed flight. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel Canonical.BH.RegularFlow QG.Scalar.Geometry Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

/-- The enlarged signed interval has a uniform coordinate speed bound. -/
theorem flight_speed {c : Constants} (G : QG.Scalar.Geometry.EinsteinFlow c) :
    ∃ r > (0:ℝ), r ≤ G.size ∧ ∀ {y : Amp} {d : ℝ}, SmoothEnergy y →
      xNorm 6 y ≤ d → d ∈ Ioc 0 r →
      ∀ p : Four, |p.1| ≤ 4 * G.time / d →
        let z := G.flow y p.1
        let a := G.base.lift z
        let h := spatialMetric c z a p.2
        let N := 1 + a.2.1 p.2
        let V := fun j => a.2.2 j p.2
        h.PosDef ∧ 0 < N ∧
          ∀ v : Space3, (fun j => v j) ∈ admVelocities h N V → ‖v‖ ≤ 5 := by
  obtain ⟨ρ, hρ, hNear⟩ := stationary_adm_nearFlat_bounds c
  obtain ⟨r, hr, hrG, hSmall⟩ := G.uniform_graph_entrance hρ
  refine ⟨r, hr, hrG, ?_⟩
  intro y d hy hSize hd p hp z a h N V
  have hdG : d ∈ Ioc 0 G.size := ⟨hd.1, hd.2.trans hrG⟩
  have hFlow := (G.solved y hy d hSize (G.public_size hdG)).1
  have hz : SmoothEnergy z := (hFlow.2 p.1 (abs_le.mp hp)).2.1
  obtain ⟨hh, hN, hV, hPair⟩ :=
    hNear z (G.base.w (coordinates 2 z)) hz (hSmall hy hSize hd hp) p.2
  have hNpos : 0 < N := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hN.1
  refine ⟨hh, hNpos, ?_⟩
  intro v hv
  let shift : Space3 := WithLp.toLp 2 V
  change admSpatialPair h (fun j => (v + shift) j) (fun j => (v + shift) j) ≤ N ^ 2 at hv
  have hShifted : ‖v + shift‖ / 2 ≤ N :=
    (sq_le_sq₀ (div_nonneg (norm_nonneg _) (by norm_num)) hNpos.le).mp
      ((hPair (v + shift)).1.trans hv)
  have hvShift : ‖v + shift‖ ≤ 4 := by
    linarith only [hShifted.trans (show N ≤ 2 from hN.2)]
  calc
    ‖v‖ = ‖v + shift - shift‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖v + shift‖ + ‖shift‖ := norm_sub_le _ _
    _ ≤ 4 + 1 / 1000 := add_le_add hvShift hV
    _ ≤ 5 := by norm_num

/-- The scalar position and velocity vanish off one ball for the entire seed family. -/
theorem flight_seed_data {c : Constants} {χ : Test} (hχ : ScalarModel.Null.Completion χ) :
    ∃ R : ℝ, ∀ {θ : ScalarModel.Null.Param} {z : Label}, ScalarModel.Null.Seed c χ θ z →
      ∀ r : Space3, R < ‖r‖ →
      position (energyData c z) sc r = 0 ∧ velocity (energyData c z) sc r = 0 := by
  have hCompact : HasCompactSupport (χ : Space3 → ℝ) := hχ.1.1
  obtain ⟨R, hR⟩ := hCompact.isBounded.subset_closedBall (0 : Space3)
  refine ⟨R, ?_⟩
  intro θ z hSeed r hr
  have hχr : χ r = 0 := image_eq_zero_of_notMem_tsupport fun h =>
    hr.not_ge (by simpa only [Metric.mem_closedBall, dist_zero_right] using hR h)
  have hData := QG.Canonical.Energy.data_energyData c z
  have hPosition : position (energyData c z) sc = ⇑z.1.2 :=
    congrArg QG.Geometry.Fields.phi hData
  have hVelocity : velocity (energyData c z) sc = ⇑z.2.2 :=
    congrArg QG.Geometry.Fields.pi hData
  constructor
  · rw [hPosition, hSeed.1]
    rfl
  · rw [hVelocity]
    rw [hSeed.2.2 r, hχr, mul_zero]

end QG.Scalar.Fields
