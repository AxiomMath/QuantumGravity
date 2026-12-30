import QG.Scalar.Laboratory.Communication.Probes.ListCore

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {m d e : ℕ} {a : Fin m → Bool}

namespace SignSplit

variable (P : SignSplit a d e)

theorem join_prod (G : Space3 → ℝ) (p : Modes d × Modes e) :
    (∏ i, G (P.collect (p.1.1,p.2.1) i)) = ∏ i, G ((join p.1 p.2).1 i) := by
  rw [P.collect_prod]
  simp only [Removal.join, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

theorem pure_frequency (hp : d = 0 ∨ e = 0) (p : Modes d × Modes e) (i : Fin (d+e)) :
    ‖(join p.1 p.2).1 i‖ ≤ ‖signedFrequency a (P.collect (p.1.1,p.2.1))‖ := by
  calc
    ‖(join p.1 p.2).1 i‖ ≤ ∑ j : Fin (d+e), ‖(join p.1 p.2).1 j‖ :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    _ = _ := by
      rw [P.frequency]
      simp only [Removal.join, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
      rcases hp with rfl | rfl
      · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, zero_sub, norm_neg]
        exact (Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).symm
      · simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, sub_zero]
        exact (Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).symm

end SignSplit

end QG.Scalar.Measurements.Laboratory
