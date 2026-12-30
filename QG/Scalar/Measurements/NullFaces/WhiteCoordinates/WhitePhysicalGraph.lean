import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteGraph
import QG.Scalar.Laboratory.Resets.CylinderWeightedGram

/-! The weighted white graph contains the label-regular modes and supplies
the physical one-body `L²` assumption of the cylinder energy formula. -/

noncomputable section

open Set Submodule Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson Boson.Removal
open private whiteVal whiteWeighted_mem whiteGraphWeight_measurable
  from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteGraph

private theorem labelWeightedWhite_mem {hbar : ℝ} (hh : 0 ≤ hbar) {u : realFrameSpace}
    (h : Amplitude (weightAmp (labelWeight 1) (frameRep u))) :
    u ∈ whiteWeightedDomain (whiteGraphWeight hbar) := by
  have hl : u ∈ whiteWeightedDomain (labelWeight 1) := by
    refine (packFrame_memLp _ h).ae_eq (ae_of_all _ fun p => ?_)
    apply PiLp.ext
    intro a
    rfl
  have hcmp (p : Space3) (hp : p ∈ (univ : Set Space3)) :
      |whiteGraphWeight hbar p| ≤ (1 + hbar) * |labelWeight 1 p| := by
    have hx : 0 ≤ ‖p‖ := norm_nonneg _
    have ha : 1 ≤ 1 + hbar * ‖p‖ := by nlinarith
    have hw : 1 + ‖p‖ ≤ labelWeight 1 p := by
      unfold labelWeight
      rw [pow_one]
      have hx' := Real.rpow_nonneg hx (-3 / 4 : ℝ)
      exact le_mul_of_one_le_right (by linarith) (by linarith)
    have hg : whiteGraphWeight hbar p ≤ 1 + hbar * ‖p‖ :=
      Real.sqrt_le_self_iff.mpr (Or.inr ha)
    have hb : 1 + hbar * ‖p‖ ≤ (1 + hbar) * (1 + ‖p‖) := by nlinarith
    have hg0 : 0 ≤ whiteGraphWeight hbar p := Real.sqrt_nonneg _
    rw [abs_of_nonneg hg0, abs_of_nonneg (by linarith : 0 ≤ labelWeight 1 p)]
    exact hg.trans (hb.trans (mul_le_mul_of_nonneg_left hw (by positivity)))
  obtain ⟨hU, _⟩ := whiteWeighted_of_support (whiteGraphWeight_measurable hbar)
    (show 0 ≤ 1 + hbar by positivity) hcmp ⟨u, hl⟩ (ae_of_all _ fun p hp => (hp (mem_univ p)).elim)
  exact hU

private theorem whiteWeighted_amplitude {w : Space3 → ℝ} {u : realFrameSpace}
    (hu : u ∈ whiteWeightedDomain w) : Amplitude (weightAmp w (frameRep u)) := by
  refine ⟨fun a => ?_, ?_⟩
  · let T := PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) a
    exact (T.comp_memLp' (whiteWeighted_mem w ⟨u, hu⟩)).ae_eq (ae_of_all _ fun p => rfl)
  · filter_upwards [(frameRep_real u).1.2] with p hp
    exact screen_smul (w p : ℂ) hp

private theorem undo_weightAmp (w : Space3 → ℝ) (f : Amp) :
    undoScalar (weightAmp w f) = weightAmp w (undoScalar f) := by
  funext p a
  by_cases h : a = sc <;> simp [undoScalar, weightAmp, h, mul_comm, mul_left_comm]

private theorem energy_weighted_configuration {hbar : ℝ} {u : realFrameSpace}
    (hu : u ∈ whiteWeightedDomain (whiteGraphWeight hbar)) :
    Amplitude (weightAmp (fun p => Real.sqrt (hbar * ‖p‖)) (configuration u)) := by
  have hGraph := undo_valid (whiteWeighted_amplitude hu)
  rw [undo_weightAmp] at hGraph
  change Amplitude (weightAmp (whiteGraphWeight hbar) (configuration u)) at hGraph
  refine ⟨fun a => ?_, ?_⟩
  · refine (hGraph.1 a).norm.mono' ?_ (ae_of_all _ fun p => ?_)
    · have hw : Continuous (fun p : Space3 => (Real.sqrt (hbar * ‖p‖) : ℂ)) :=
        Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.mul continuous_norm))
      exact hw.aestronglyMeasurable.mul ((config_valid u).1 a).aestronglyMeasurable
    · have hs : Real.sqrt (hbar * ‖p‖) ≤ whiteGraphWeight hbar p :=
        Real.sqrt_le_sqrt (by linarith)
      have hg : 0 ≤ whiteGraphWeight hbar p := Real.sqrt_nonneg _
      simp only [weightAmp, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hg]
      exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)
  · filter_upwards [(config_valid u).2] with p hp
    exact screen_smul (Real.sqrt (hbar * ‖p‖) : ℂ) hp

/-- The weighted multiplier graph supplies the actual one-particle energy
moment in momentum Lebesgue and spin counting measure. -/
theorem energyMode_memLp_of_whiteGraph {hbar : ℝ} (_hh : 0 ≤ hbar) {n : ℕ}
    (b : WhiteBasis) (i : Fin n) (hi : b i.val ∈ whiteWeightedDomain (whiteGraphWeight hbar)) :
    MemLp (energyMode b hbar i) 2 (dm 1) := by
  have h := modeProd_memLp (d := 1) (energy_weighted_configuration hi)
  exact h.ae_eq (ae_of_all _ fun p => by
    simp only [energyMode, modeProd, Fin.prod_univ_one, weightAmp, Pi.smul_apply, smul_eq_mul])

end QG.Scalar.Laboratory
