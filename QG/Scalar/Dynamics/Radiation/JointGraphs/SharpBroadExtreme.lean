import QG.Scalar.Dynamics.Radiation.Profiles.BroadLowGraph
import QG.Scalar.Dynamics.Radiation.Profiles.BroadTaylorRow
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadLabels
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadLowTail

/-! Summation of the low-frequency insertions at extreme dyadic radii. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- The extreme-radius contribution is small on the order-three graph,
uniformly in the retained shells and their low-row realizations. -/
theorem BroadInputs.extreme {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) {L R D : ℕ → ℝ} {y : ℕ → Amp}
    {v : ℕ → movingEnergyCore (completedSectors.fock c.hbar).energy}
    (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y)
    (hw : ∀ᶠ n in atTop, BroadInfrared (L n) (toAmp c (y n)))
    (h : BroadInputs (base c) L R D (fun n => (v n).1)) :
    ∀ᶠ n in atTop, ∀ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n)))
        (keep : ℕ → Prop) [DecidablePred keep],
      (∀ i, keep i → L n^32 < r (w.d+i)) →
      ∀ T : ℕ → Module.End ℂ (movingEnergyCore (completedSectors.fock c.hbar).energy),
        (∀ i, keep i → BroadLowRow C w i hl hf (T i)) →
          ‖∑' i, if keep i then (T i (v n)).1 else 0‖ ≤ L n^(-3 : ℝ)*D n := by
  filter_upwards [hL.eventually (broad_low_graph C w 0), hL.eventually broad_low_tail,
    BroadInputs.scaled (v := v) hL h 3 (η := 1) one_pos, hy.smooth, hw, h.1]
    with n graph tail scaled smooth infrared input
  intro hl hf keep _inst hKeep T hT
  obtain ⟨hR, hRMax, _⟩ := input
  have hRL : R n ≤ L n := hRMax.trans (Real.rpow_le_self_of_one_le hl (by norm_num))
  have hL32 : L n ≤ L n^32 := le_self_pow₀ hl (by decide)
  let g := ‖movingCorePower (completedSectors.fock c.hbar).energy 3 (broadCoreScale c hR (v n))‖
  have hG : g ≤ L n * D n := by simpa only [Real.rpow_one] using scaled hR le_rfl
  let q (i : ℕ) := L n^7*r (w.d+i)^(-3/8 : ℝ)
  have hq (i : ℕ) : 0 ≤ q i := by
    have hr : 0 ≤ r (w.d+i) := by unfold r; positivity
    unfold q
    positivity
  have hTerm (i : ℕ) (hi : keep i) : ‖(T i (v n)).1‖ ≤ q i*g :=
    broad_graph_norm hR (graph hl hR hRL i (hL32.trans (hKeep i hi).le)
      smooth.1 hf infrared (hT i hi)) (v n)
  let f (i : ℕ) : completedHilbert.E := if keep i then (T i (v n)).1 else 0
  have hDom (i : ℕ) : ‖f i‖ ≤ q i*g := by
    by_cases hi : keep i
    · simpa only [f, ite_eq_left hi] using hTerm i hi
    · simp only [f, ite_eq_right hi, norm_zero]
      exact mul_nonneg (hq i) (norm_nonneg _)
  have hMajor : Summable (fun i => q i*g) := ((broad_extreme_total w.d).mul_left (L n^7)).mul_right g
  have hSum : Summable f := Summable.of_norm_bounded hMajor hDom
  change ‖∑' i, f i‖ ≤ _
  refine le_of_tendsto' hSum.hasSum.norm fun I => ?_
  have hFiltered : ∑ i ∈ I, f i = ∑ i ∈ I.filter keep, (T i (v n)).1 := by
    rw [Finset.sum_filter]
  change ‖∑ i ∈ I, f i‖ ≤ _
  rw [hFiltered]
  calc
    _ ≤ ∑ i ∈ I.filter keep, q i*g :=
      norm_sum_le_of_le _ (fun i hi => hTerm i (Finset.mem_filter.mp hi).2)
    _ = (∑ i ∈ I.filter keep, q i)*g := (Finset.sum_mul ..).symm
    _ ≤ L n^(-4 : ℝ)*g := mul_le_mul_of_nonneg_right
      (tail w.d (I.filter keep) (fun i hi => hKeep i (Finset.mem_filter.mp hi).2)) (norm_nonneg _)
    _ ≤ L n^(-4 : ℝ)*(L n*D n) :=
      mul_le_mul_of_nonneg_left hG (Real.rpow_nonneg (zero_le_one.trans hl) _)
    _ = _ := by
      rw [← mul_assoc, ← Real.rpow_add_one (zero_lt_one.trans_le hl).ne']
      norm_num

end QG.Scalar.Dynamics.Radiation
