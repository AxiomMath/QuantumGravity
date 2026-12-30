import QG.Approximation.Regulators.WeightRange
import QG.Approximation.Regulators.ControlledModel
import QG.Approximation.Regulators.SiteBounds

/-! Read both coercive form bounds on arbitrary finite occupation sections. This uses the Hermites in the prescribed Lebesgue coordinates. -/

noncomputable section
open Finset Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

variable {H : Hilbert} {n w k : ℕ} {hbar c C : ℝ} (hh : 0 < hbar)
    (U : H.E ≃ₗᵢ[ℂ] Osc n)

def sectionPoly (s : Finset (Occupation n)) (f : Occupation n → ℂ) :=
  ∑ j ∈ s, f j • unitPoly hh U j

theorem quadratic_section (T : CoreOp n) (s : Finset (Occupation n)) (f : Occupation n → ℂ) :
    quadratic hh U (sectionPoly hh U s f) T =
      (finiteMatrixForm s (coreEntry hh U T) f f).re := by
  simp only [quadratic_apply,sectionPoly,map_sum,map_smul,sum_inner,inner_sum,
    inner_smul_left,inner_smul_right,finiteMatrixForm,coreEntry,starRingEnd_apply]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem weight_section (d : Occupation n → ℝ)
    (s : Finset (Occupation n)) (f : Occupation n → ℂ) :
    quadratic hh U (sectionPoly hh U s f) (weight hh U d) = ∑ j ∈ s, d j * ‖f j‖^2 := by
  rw [quadratic_section,coreEntry_weight,finiteMatrixForm_diagEntry_re]

theorem coercive_order {T : CoreOp n} (h : EntryOrder w k C (coreEntry hh U T))
    (hf : ∀ p, c * quadratic hh U p (weight hh U (powerWeight k)) ≤ quadratic hh U p T) :
    WeightedOrder w c C (occupationPower n k) (coreEntry hh U T) := by
  refine ⟨h.width,h.bound,fun s f => ?_⟩
  have hi := hf (sectionPoly hh U s f)
  rw [weight_section,quadratic_section] at hi
  exact hi

variable {hh U} {r : Reference hh U} {T : CoreOp n}

theorem Reference.floor_nonneg (g : Reference hh U) (p : CorePoly n) : 0 ≤ g.floor p := by
  apply le_trans _ (le_max_left _ _)
  rw [quadratic_apply,weight_form]
  exact mul_nonneg g.positive.le (sum_nonneg fun _ _ => by positivity)

theorem Reference.StrictTrial.order (h : r.StrictTrial T k c)
    (he : EntryOrder w k C (coreEntry hh U T)) :
    WeightedOrder w c (C+1) (occupationPower n k) (translateEntries (coreEntry hh U T) 1) := by
  have hf : ∀ p, c * quadratic hh U p (weight hh U (powerWeight k)) ≤ quadratic hh U p T :=
    fun p => (le_add_of_nonneg_left (r.floor_nonneg p)).trans (h.lower p)
  have ho := coercive_order hh U he hf
  have hb := he.translate (t := 1) (c := 1) (by norm_num)
  refine ⟨hb.width,hb.bound,fun s f => ?_⟩
  rw [finiteMatrixForm_translateEntries_re,one_mul]
  exact (ho.floor s f).trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))

theorem Reference.Trial.positive (h : r.Trial T)
    (s : Finset (Occupation n)) (f : Occupation n → ℂ) :
    0 ≤ (finiteMatrixForm s (coreEntry hh U T) f f).re := by
  rw [← quadratic_section]
  exact (r.floor_nonneg _).trans (h.lower _)

end QG.Approximation
