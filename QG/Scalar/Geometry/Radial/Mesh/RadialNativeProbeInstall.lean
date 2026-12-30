import QG.Scalar.Geometry.Radial.Evolution.RadialProjectedProbeTail
import QG.Scalar.Geometry.Radial.Mesh.RadialStageADMMargin

/-! Probe installation on the same finite stage meshes. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson
open QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (Schedule units step)

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 700000

private theorem probe_cutoff_rescale {c : ℝ → ℝ} {b e : ℝ}
    (hc : step c b (2 * b)) (hb : 0 < b) (he : 0 < e) :
    step (fun x => c (b / e * x)) e (2 * e) := by
  have h := div_pos hb he
  have hedge : b / e * e = b := div_mul_cancel₀ b he.ne'
  refine ⟨by linarith, fun m => (hc.2.1 m).comp (contDiff_const.mul contDiff_id),
    fun x y hxy => hc.2.2.1 (mul_le_mul_of_nonneg_left hxy h.le), ?_, ?_⟩
  · intro x hx
    exact hc.2.2.2.1 _ ((mul_le_mul_of_nonneg_left hx h.le).trans_eq hedge)
  · intro x hx
    have htwo : b / e * (2 * e) = 2 * b := by rw [← mul_left_comm, hedge]
    exact hc.2.2.2.2 _ (htwo.symm.trans_le (mul_le_mul_of_nonneg_left hx h.le))

/-- Reuse the supplied stage mesh and taper with the common annular probes
and a cutoff obtained by rescaling a fixed stage cutoff. -/
def stageWithNativeProbes {s : Schedule} {j n : ℕ} (S : Stage s j) (T : Stage s 0)
    (p : Fin n → Amp) {e : ℝ} (he : 0 < e)
    (hp : ∀ i, Annular (p i) ∧ scalar (p i) = p i ∧ radialScalar (p i)) : Stage s j :=
  { S with
    count := n
    probe := p
    probes := fun i => ⟨(hp i).1, (hp i).2.1⟩
    radial := fun i => (hp i).2.2
    centredPower := fun _ hz y => radial_probes_centredPower p (fun i => (hp i).2.2) hz y
    edge := e
    edgePositive := he
    cutoff := fun x => T.cutoff (T.edge / e * x)
    cutoffStep := probe_cutoff_rescale T.cutoffStep T.edgePositive he }

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- On the supplied meshes with the actual native reference probes,
a stage-independent scalar Fourier L² width gives probe margins and
late-stage projected membership. A narrower tube with compact-chart
coverage and radial selected conformal slots has an exact valid symbol.
The narrower tube can vary with the stage. -/
theorem continuation_install_native_probe_tubes (A : QG.Canonical.BH.Continuation g J)
    (t H₀ : ℝ) {s : Schedule} (S : ∀ n, Stage s n)
    (hconv : ∀ z : Amp, Amplitude z →
      Tendsto (fun n => normAmp (scalar ((S n).project z) - scalar z)) atTop (𝓝 0)) :
    ∃ d > (0 : ℝ), ∃ H ≥ max H₀ 0, ∃ T : ∀ n, Stage s n,
      (∀ n z, (T n).project z = (S n).project z) ∧
      (∀ n L, L ∈ Icc (1 / 4 : ℝ) 4 →
        4 * (T n).edge ≤ probePower (T n).probe (L • dilate L (toAmp units (A.y t)))) ∧
      ∀ ρ ∈ Ioc 0 d,
        let U (n : ℕ) : Stage s n := { T n with tube := nativePlacedScalarTube A t H ρ }
        (∀ᶠ n in atTop, ∀ z ∈ nativePlacedScalarTube A t H (ρ / 2),
          z ∈ (U n).tube ∧
          ∀ y, (U n).edge < probePower (U n).probe ((U n).project (DS.translate y z)) →
            (U n).project (DS.translate y z) ∈ (U n).tube) ∧
        (∃ lower > (0 : ℝ), ∃ B > (0 : ℝ), ∀ n, ∀ z ∈ (U n).tube,
          Function.support (weight (U n).probe (U n).cutoff z) ⊆ closedBall (0 : Space3) B ∧
          Integrable (weight (U n).probe (U n).cutoff z) ∧
          Integrable (fun y => weight (U n).probe (U n).cutoff z y • y) ∧
          lower ≤ normalization (U n).probe (U n).cutoff z) ∧
        ∀ (tube : ℕ → Set Amp), (∀ᶠ n in atTop, tube n ⊆ (U n).tube) →
          ∀ (date : Amp → ℝ) (K : Set ℝ), IsCompact K →
          let W (n : ℕ) : Stage s n := { U n with tube := tube n }
          (∀ b > 0, ∀ᶠ n in atTop, ∀ z ∈ (W n).tube,
            let q := (W n).radialData z
            let u := toEnergy units q
            date q ∈ K ∧ xNorm 6 (u - A.y (date q)) < b ∧
            ∀ x x' : Space3, ‖x‖ = ‖x'‖ →
              (A.solve (date q) u).1.1 x = (A.solve (date q) u).1.1 x') →
          ∀ᶠ n in atTop, let V := installStageRadialSymbol (W n) A date
          V.valid ∧ ∀ z ∈ V.tube,
            (∀ y, V.edge < probePower V.probe (V.project (DS.translate y z)) →
              V.project (DS.translate y z) ∈ V.tube) →
            Continuous (fun y => V.localSymbol (V.project (DS.translate y z))) → V.onTube z := by
  obtain ⟨n, p, e, he, hp, hpower⟩ := continuation_select_native_probes A t
  let T (j : ℕ) := stageWithNativeProbes (S j) (S 0) p he hp
  obtain ⟨d₁, hd₁, H, hH, hmem⟩ :=
    continuation_eventually_projected_membership A t H₀ (T 0) T
      (fun _ _ => rfl) (fun _ => rfl) (fun z hz => hconv z hz)
  obtain ⟨d₂, hd₂, lower, hl, B, hB, hmargin⟩ :=
    continuation_stage_probe_margins A t (T 0) H hpower
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, H, hH, T, fun _ _ => rfl, fun _ => hpower, fun ρ hρ => ?_⟩
  let U (j : ℕ) : Stage s j := { T j with tube := nativePlacedScalarTube A t H ρ }
  have hmembers := hmem ρ ⟨hρ.1, hρ.2.trans (min_le_left _ _)⟩
  have hProbes (j : ℕ) (z : Amp) (hz : z ∈ (U j).tube) :
      Function.support (weight (U j).probe (U j).cutoff z) ⊆ closedBall (0 : Space3) B ∧
      Integrable (weight (U j).probe (U j).cutoff z) ∧
      Integrable (fun y => weight (U j).probe (U j).cutoff z y • y) ∧
      lower ≤ normalization (U j).probe (U j).cutoff z := by
    obtain ⟨hz, L, hL, a, ha, hza⟩ := hz
    exact hmargin z hz ⟨L, hL, a, ha, hza.trans_le (hρ.2.trans (min_le_right _ _))⟩
  refine ⟨hmembers, ⟨lower, hl, B, hB, hProbes⟩, fun tube hSub date K hK hCover => ?_⟩
  let W (j : ℕ) : Stage s j := { U j with tube := tube j }
  have hAmp : ∀ᶠ j in atTop, ∀ z ∈ (W j).tube, Amplitude z :=
    hSub.mono fun _ hj _ hz => (hj hz).1
  have hValid := installStageRadialSymbol_eventually_valid_of_probe_margins W A date hK
    hAmp hCover (hSub.mono fun j hj =>
      ⟨lower, hl, B, hB, fun z hz => hProbes j z (hj hz)⟩)
  filter_upwards [hValid, hAmp] with j hj ha
  exact ⟨hj, fun z hz hProjected hCont =>
    stage_onTube_of_continuous_active_projected _ (ha z hz) hj hz hProjected hCont⟩

end QG.Scalar.Geometry
