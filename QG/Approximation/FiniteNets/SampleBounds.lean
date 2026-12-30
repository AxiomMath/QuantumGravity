import QG.Approximation.FiniteNets.Projections
import QG.Oscillator.ProductAction
import QG.Oscillator.Telescope

/-! A continuous bound for every letter that is independent of the resolution and the two counts. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator

variable {n g s : ℕ}

theorem project_norm_le (B : Resolution g s) (u : Slice) :
    ‖B.project u‖ ≤ ‖inL2 u‖ := by
  have ho := orthogonal_error B u _ (reconstruct_mem B u)
  rw [map_sub,inner_sub_right,sub_eq_zero,real_inner_self_eq_norm_sq] at ho
  have he : ‖B.project u‖^2 = ‖inL2 (reconstruct B u)‖^2 := by
    rw [← real_inner_self_eq_norm_sq,project_inner,flat_eq_inner,ho]
  have hl := (le_abs_self _).trans (abs_real_inner_le_norm (inL2 (reconstruct B u)) (inL2 u))
  rw [ho] at hl
  rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he]
  nlinarith [norm_nonneg (inL2 u)]

def labelSize (z : Label) : ℝ := ‖inL2 z.1‖ + ‖inL2 z.2‖

theorem labelSize_continuous : Continuous labelSize :=
  (inL2.continuous.comp continuous_fst).norm.add (inL2.continuous.comp continuous_snd).norm

def sampleSize (hbar : ℝ) (z : Cutoffs.Sample n) : ℝ :=
  ∑ i, max ‖(sampleDate hbar z i).val‖
    (max (labelSize (Cutoffs.labelAt z i)) (labelSize (z.1 i).2.1))

theorem sampleSize_continuous (hbar : ℝ) (n : ℕ) :
    Continuous (sampleSize (n := n) hbar) := by
  apply continuous_finsetSum
  intro i _
  exact (continuous_subtype_val.comp (continuous_sampleDate hbar i)).norm.max
    ((labelSize_continuous.comp (show Continuous fun z : Cutoffs.Sample n =>
      Cutoffs.labelAt z i by unfold Cutoffs.labelAt; fun_prop)).max
     (labelSize_continuous.comp (by fun_prop)))

theorem sample_bounded (B : Resolution g s) {hbar R : ℝ} {z : Cutoffs.Sample n}
    (hz : sampleSize hbar z ≤ R) (w : Cutoffs.Mixed n) :
    BoundedProduct B R (w.map (sampleLetter hbar z)) := by
  have hb (i : Fin n) := (Finset.single_le_sum
    (f := fun j => max ‖(sampleDate hbar z j).val‖
      (max (labelSize (Cutoffs.labelAt z j)) (labelSize (z.1 j).2.1)))
    (fun _ _ => le_max_of_le_left (norm_nonneg _)) (Finset.mem_univ i)).trans hz
  have hl (v : Label) : ‖B.project v.1‖ + ‖B.project v.2‖ ≤ labelSize v :=
    add_le_add (project_norm_le ..) (project_norm_le ..)
  intro l hm
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp hm
  cases m with
  | energy => trivial
  | heat i => exact le_of_max_le_left (hb i)
  | disp i => exact (hl _).trans (le_of_max_le_left (le_of_max_le_right (hb i)))
  | gen i => exact (hl _).trans (le_of_max_le_left (le_of_max_le_right (hb i)))
  | dir i => exact (hl _).trans (le_of_max_le_right (le_of_max_le_right (hb i)))

theorem sampleBound (hbar : ℝ) {K : Set (Cutoffs.Sample n)} (hK : IsCompact K) :
    ∃ i : ℕ, ∀ z ∈ K, sampleSize hbar z ≤ i := by
  obtain ⟨R,hR⟩ := hK.bddAbove_image (sampleSize_continuous hbar n).continuousOn
  obtain ⟨i,hi⟩ := exists_nat_gt R
  exact ⟨i,fun z hz => (hR (Set.mem_image_of_mem _ hz)).trans hi.le⟩

end QG.Approximation
