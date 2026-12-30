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

theorem mixed_core (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ)
    (i : Fin d) (j : Fin e) (p : Modes d × Modes e) :
    listCore R a ρ (P.collect (p.1.1,p.2.1)) ≤
      radialTail (ρ • ((∑ l, p.1.1 l) - ∑ l, p.2.1 l)) *
        (∏ l ∈ Finset.univ.erase i, radialTail (p.1.1 l)) *
          ∏ l ∈ Finset.univ.erase j, radialTail (p.2.1 l) := by
  have hLeft : (∏ l, radialTail (p.1.1 l)) ≤
      ∏ l ∈ Finset.univ.erase i, radialTail (p.1.1 l) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun l => radialTail (p.1.1 l)) (Finset.mem_univ i)]
    exact mul_le_of_le_one_left (Finset.prod_nonneg (fun l _ => (radialTail_pos (p.1.1 l)).le))
      (radialTail_le_one (p.1.1 i))
  have hRight : (∏ l, radialTail (p.2.1 l)) ≤
      ∏ l ∈ Finset.univ.erase j, radialTail (p.2.1 l) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun l => radialTail (p.2.1 l)) (Finset.mem_univ j)]
    exact mul_le_of_le_one_left (Finset.prod_nonneg (fun l _ => (radialTail_pos (p.2.1 l)).le))
      (radialTail_le_one (p.2.1 j))
  let k := ρ • ((∑ l, p.1.1 l) - ∑ l, p.2.1 l)
  rw [listCore, P.vector, P.collect_prod]
  change _ ≤ radialTail k * (∏ l ∈ Finset.univ.erase i, radialTail (p.1.1 l)) *
    ∏ l ∈ Finset.univ.erase j, radialTail (p.2.1 l)
  calc
    _ ≤ radialTail k * ((∏ l, radialTail (p.1.1 l)) * ∏ l, radialTail (p.2.1 l)) := by
      rw [mul_assoc]
      exact mul_le_of_le_one_left
        (mul_nonneg (radialTail_pos k).le (mul_nonneg
          (Finset.prod_nonneg (fun l _ => (radialTail_pos (p.1.1 l)).le))
          (Finset.prod_nonneg (fun l _ => (radialTail_pos (p.2.1 l)).le))))
        (labSplitTimeFactor_norm_le_one R hρ _)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hLeft hRight (Finset.prod_nonneg (fun l _ => (radialTail_pos (p.2.1 l)).le))
          (Finset.prod_nonneg (fun l _ => (radialTail_pos (p.1.1 l)).le)))
        (radialTail_pos k).le

end SignSplit

end QG.Scalar.Measurements.Laboratory
