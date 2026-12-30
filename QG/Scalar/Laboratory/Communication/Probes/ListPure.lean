import QG.Scalar.Laboratory.Communication.Probes.ListJoined
import QG.Scalar.Laboratory.Communication.Probes.TimeLegs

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

theorem pure_core (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ)
    (hp : d = 0 ∨ e = 0) {A : Finset (Fin (d+e))} (hA : A.card = 2)
    (p : Modes d × Modes e) :
    listCore R a ρ (P.collect (p.1.1,p.2.1)) ≤
      labSplitTimeDecayConstant R * ∏ i, if i ∈ A then
        timeLeg (ρ • (join p.1 p.2).1 i) else radialTail ((join p.1 p.2).1 i) := by
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hA
  let u (k : Fin (d+e)) := radialTail ((Removal.join p.1 p.2).1 k)
  let v (k : Fin (d+e)) := timeLeg (ρ • (Removal.join p.1 p.2).1 k)
  let rest : Finset (Fin (d+e)) := Finset.univ \ {i,j}
  have hTime := timeLeg_pair R hρ (P.pure_frequency hp p i) (P.pure_frequency hp p j)
  have hSplit : (∏ k ∈ rest, u k) * (∏ k ∈ ({i,j} : Finset (Fin (d+e))), u k) =
      ∏ k, u k := Finset.prod_sdiff (Finset.subset_univ _)
  have hRadial : (∏ k, u k) ≤ ∏ k ∈ rest, u k := by
    rw [← hSplit]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => (radialTail_pos _).le)
      (Finset.prod_le_one₀ (fun _ _ => (radialTail_pos _).le) (fun _ _ => radialTail_le_one _))
  have hReplace : (∏ k, if k ∈ ({i,j} : Finset (Fin (d+e))) then v k else u k) =
      (v i * v j) * ∏ k ∈ rest, u k := by
    rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.filter_notMem_eq_sdiff, Finset.prod_pair hij]
  have hCoeff : 0 ≤ labSplitTimeDecayConstant R * v i * v j :=
    mul_nonneg (mul_nonneg (labSplitTimeDecayConstant_nonneg R) (timeLeg_pos _).le)
      (timeLeg_pos _).le
  rw [listCore, P.join_prod]
  change _ * _ * (∏ k, u k) ≤
    labSplitTimeDecayConstant R * ∏ k, if k ∈ ({i,j} : Finset (Fin (d+e))) then v k else u k
  calc
    _ ≤ ‖labSplitTimeFactor R ρ (signedFrequency a (P.collect (p.1.1,p.2.1)))‖ *
        ∏ k, u k :=
      mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (norm_nonneg _) (radialTail_le_one _))
        (Finset.prod_nonneg fun _ _ => (radialTail_pos _).le)
    _ ≤ labSplitTimeDecayConstant R * v i * v j * (∏ k ∈ rest, u k) :=
      mul_le_mul hTime hRadial (Finset.prod_nonneg fun _ _ => (radialTail_pos _).le) hCoeff
    _ = _ := by rw [hReplace, ← mul_assoc, ← mul_assoc]

end SignSplit

end QG.Scalar.Measurements.Laboratory
