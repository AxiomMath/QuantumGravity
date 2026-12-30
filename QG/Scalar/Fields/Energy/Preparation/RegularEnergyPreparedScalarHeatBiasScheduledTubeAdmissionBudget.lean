import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeAdmission
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeProbeMargins

/-! Pay the installed tube's placed rows from the recentered probe budget. -/

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH.FractionSymbol
open QG.Canonical.BH (native)
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Geometry
open QG.Scalar.Integration (ScheduleInputs)
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private translate_zero_amp from QG.Scalar.Geometry.Radial.Mesh.RadialNativePlacedTube

set_option maxHeartbeats 1400000

/-- A Lebesgue probe row for a recentered amplitude gives the same
aperture floor and integrability on its translate. The support radius
increases by at most the size of the placement. -/
private theorem regularHeatScheduledTube_probe_translate_row
    {s : Schedule} {j : ℕ} (S : Stage s j) (u : Amp) {x : Space3} {X H l : ℝ}
    (hx : x ∈ closedBall (0 : Space3) X)
    (hRow : Function.support (weight S.probe S.cutoff u) ⊆ closedBall (0 : Space3) H ∧
      Integrable (weight S.probe S.cutoff u) ∧
      Integrable (fun y => weight S.probe S.cutoff u y • y) ∧ l ≤ normalization S.probe S.cutoff u) :
    Function.support (weight S.probe S.cutoff (DS.translate x u)) ⊆ closedBall (0 : Space3) (H + X) ∧
    Integrable (weight S.probe S.cutoff (DS.translate x u)) ∧
    Integrable (fun y => weight S.probe S.cutoff (DS.translate x u) y • y) ∧
    l ≤ normalization S.probe S.cutoff (DS.translate x u) := by
  obtain ⟨hSupp, hW, hMom, hFloor⟩ := hRow
  let w := weight S.probe S.cutoff u
  have hPres := measurePreserving_add_right (volume : Measure Space3) x
  have hMove : Integrable (fun y => w y • (y - x)) := by
    simpa only [w, smul_sub, Pi.sub_apply, Pi.sub_def] using hMom.sub (hW.smul_const x)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    change weight S.probe S.cutoff (DS.translate x u) y ≠ 0 at hy
    rw [stage_weight_translate] at hy
    have hxy := mem_closedBall_zero_iff.mp (hSupp hy)
    apply mem_closedBall_zero_iff.mpr
    calc
      ‖y‖ = ‖y + x - x‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖y + x‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ H + X := add_le_add hxy (mem_closedBall_zero_iff.mp hx)
  · change Integrable (fun y => weight S.probe S.cutoff (DS.translate x u) y)
    simpa only [stage_weight_translate, Function.comp_def] using hPres.integrable_comp_of_integrable hW
  · simpa only [stage_weight_translate, Function.comp_def, w, add_sub_cancel_right] using
      hPres.integrable_comp_of_integrable hMove
  · simpa only [stage_normalization_translate] using hFloor

/-- Given paid compact probe rows, the inverse-eighth placement collar
supplies the entire probe row and the inverse-dilated order-six overlap
before admission. It works on both activation families and lies on the
original mesh and taper. -/
theorem regularHeatScheduledTube_paid_activation_admission_rows {J : ℝ}
    (a : QG.Canonical.BH.Pair J) {s : Schedule} (S : ∀ j, Stage s j)
    (ε : ℕ → Bool → ℝ) (hε : ∀ n i, 0 < ε n i)
    (X ρ d H l K : ℕ → ℝ)
    (hPaid : ∀ᶠ j in atTop, ReferenceActivationCost a s 10 j (2 * s.band j))
    (hWidth : ∀ᶠ j in atTop, ∀ i, ((ε (s.m j) i)⁻¹) ^ (2 : ℕ) ≤ 2 * s.band j)
    (hMargin : ∀ᶠ j in atTop, 2 ≤ s.band j ∧ 0 ≤ X j ∧ 0 < d j ∧ 0 < H j ∧ 0 < l j ∧
      0 < ρ j ∧ ρ j ≤ 1 / s.band j ^ (8 : ℕ) ∧ (d j)⁻¹ ≤ 2 * s.band j ∧ K j ≤ 2 * s.band j)
    (hProbe : ∀ᶠ j in atTop, ∀ R, active R j → ∀ i : Bool, ∀ t ∈ Icc 0 (2 * activation s R / R),
      ∀ u : Amp, Amplitude u →
      let v := native R j (referencePath a i t)
      let T := S j
      let D := lpNorm (fun k => u k sc - v k sc) 2 volume
      D < d j →
        Function.support (weight T.probe T.cutoff u) ⊆ closedBall (0 : Space3) (H j) ∧
        Integrable (weight T.probe T.cutoff u) ∧ Integrable (fun y => weight T.probe T.cutoff u y • y) ∧
        l j ≤ normalization T.probe T.cutoff u ∧ ‖centre T.probe T.cutoff u‖ ≤ K j * D) :
    ∃ R₀ > (0 : ℝ), ∀ᶠ j in atTop,
      0 < H j + X j ∧ 0 < l j ∧
      (∀ γ : regularHeatScheduledTubeActivationIndex s R₀ j, ∀ z : Amp, Amplitude z →
        ∀ x ∈ closedBall (0 : Space3) (X j),
        lpNorm (fun k => z k sc -
          DS.translate x (regularHeatScheduledTubeReference a γ) k sc) 2 volume < ρ j →
        xNorm 6 (dilatedEnergy (γ.val.1 / r j)⁻¹ (toEnergy units ((S j).radialData z)) -
          referencePath a γ.val.2.1 γ.val.2.2) < ε (s.m j) γ.val.2.1) ∧
      (∀ z ∈ regularHeatScheduledTubePlacedAmplitudes a s j R₀ (X j) (ρ j),
        let T := S j
        Function.support (weight T.probe T.cutoff z) ⊆ closedBall (0 : Space3) (H j + X j) ∧
        Integrable (weight T.probe T.cutoff z) ∧ Integrable (fun y => weight T.probe T.cutoff z y • y) ∧
        l j ≤ normalization T.probe T.cutoff z) := by
  obtain ⟨R₁, hOnce⟩ := eventually_atTop.mp (regularHeatScheduledTube_pre_admission_overlap a S
    (fun j i => ε (s.m j) i) (fun j i => hε _ _) hPaid hWidth)
  let R₀ := max 1 R₁
  refine ⟨R₀, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hMargin, hProbe] with j hM hP
  obtain ⟨hBand, hX, hd, hH, hl, hρ, hρBand, hdBand, hKBand⟩ := hM
  have hRow (γ : regularHeatScheduledTubeActivationIndex s R₀ j) (z : Amp) (hz : Amplitude z)
      (x : Space3) (hx : x ∈ closedBall (0 : Space3) (X j))
      (hNear : lpNorm (fun k => z k sc -
        DS.translate x (regularHeatScheduledTubeReference a γ) k sc) 2 volume < ρ j) :
      let T := S j
      xNorm 6 (dilatedEnergy (γ.val.1 / r j)⁻¹ (toEnergy units (T.radialData z)) -
        referencePath a γ.val.2.1 γ.val.2.2) < ε (s.m j) γ.val.2.1 ∧
      Function.support (weight T.probe T.cutoff z) ⊆ closedBall (0 : Space3) (H j + X j) ∧
      Integrable (weight T.probe T.cutoff z) ∧ Integrable (fun y => weight T.probe T.cutoff z y • y) ∧
      l j ≤ normalization T.probe T.cutoff z := by
    let u := DS.translate (-x) z
    let v := regularHeatScheduledTubeReference a γ
    let T := S j
    have hv : Amplitude v := NativePlaneLocality.amplitude_native
      ((zero_lt_one.trans_le (le_max_left (1 : ℝ) R₁)).trans_le γ.property.1) j
      ((a.ref γ.val.2.1).evolution.lift _).2.2.1
    have hu : Amplitude u := amplitude_translated hz (-x)
    have hUndo : DS.translate (-x) (DS.translate x v) = v := by
      rw [QG.Canonical.BH.FractionSymbol.translate_add, neg_add_cancel, translate_zero_amp]
    have hBack : DS.translate x u = z := by
      change DS.translate x (DS.translate (-x) z) = z
      rw [QG.Canonical.BH.FractionSymbol.translate_add, add_neg_cancel, translate_zero_amp]
    let D := lpNorm (fun k => u k sc - v k sc) 2 volume
    have hDist : D < ρ j := by
      have h := scalar_L2_distance_translate hz (amplitude_translated hv x) (-x)
      rw [hUndo] at h
      exact h.trans_lt hNear
    obtain ⟨hδ, hCenter⟩ := regularHeatScheduledTube_paid_probe_budget hBand hd hdBand hKBand
      (show 0 ≤ D from lpNorm_nonneg) (hDist.trans_le hρBand)
    obtain ⟨hSupp, hInt, hMom, hFloor, hRec⟩ :=
      hP _ γ.property.2.1 γ.val.2.1 γ.val.2.2 γ.property.2.2 u hu hδ
    have hOverlap := hOnce γ.val.1 ((le_max_right _ _).trans γ.property.1) j γ.property.2.1
      γ.val.2.1 γ.val.2.2 γ.property.2.2 z hz x hInt hMom (hl.trans_le hFloor) (hNear.le.trans hρBand)
      (hRec.trans hCenter)
    refine ⟨hOverlap, ?_⟩
    rw [← hBack]
    exact regularHeatScheduledTube_probe_translate_row T u hx ⟨hSupp, hInt, hMom, hFloor⟩
  refine ⟨add_pos_of_pos_of_nonneg hH hX, hl, fun γ z hz x hx hNear => (hRow γ z hz x hx hNear).1, ?_⟩
  rintro z ⟨hz, γ, x, hx, hNear⟩
  exact (hRow γ z hz x hx hNear).2

end QG.Scalar.Fields
