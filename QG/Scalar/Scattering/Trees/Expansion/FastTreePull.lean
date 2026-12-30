import QG.Scalar.Scattering.Trees.Expansion.FastTreeLeg
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Pull back almost-everywhere tests for the momentum pair at a tree vertex. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Scattering

open ScalarModel

private def fastTreeCoeff (i : Fin 7) (l : Fin 4) : ℤ :=
  let e (m : Fin 4) : ℤ := if l = m then 1 else 0
  ![e 0, e 1, e 2, e 0 - e 2, e 3, e 1 - e 3, -(e 0 + e 1)] i

private theorem fastTreeLeg_single (i : Fin 7) (l : Fin 4) (v : Space3) :
    fastTreeLeg i (Pi.single l v) = (fastTreeCoeff i l : ℝ) • v := by
  have h (m : Fin 4) :
      (Pi.single l v : Shell 4) m = ((if l = m then 1 else 0 : ℤ) : ℝ) • v := by
    by_cases hm : m = l
    · subst m
      simp
    · simp [Ne.symm hm]
  rw [fastTreeLeg_apply]
  fin_cases i <;> simp [fastTreeCoeff, h, sub_smul, add_smul, neg_smul]

private theorem fastTreeCoeff_separates :
    ∀ i j : Fin 7, i ≠ j → ∃ l : Fin 4,
      (fastTreeCoeff i l = 0 ∧ fastTreeCoeff j l ≠ 0) ∨
      (fastTreeCoeff j l = 0 ∧ fastTreeCoeff i l ≠ 0) := by decide

private theorem fastTree_pair_surjective_of_coeff {i j : Fin 7} {l : Fin 4}
    (hi : fastTreeCoeff i l = 0) (hj : fastTreeCoeff j l ≠ 0) :
    Function.Surjective ((fastTreeLeg i).prod (fastTreeLeg j)) := by
  rintro ⟨u, v⟩
  obtain ⟨k, hk⟩ := fastTreeLeg_surjective i u
  let d : ℝ := fastTreeCoeff j l
  have hd : d ≠ 0 := Int.cast_ne_zero.mpr hj
  let w := d⁻¹ • (v - fastTreeLeg j k)
  refine ⟨k + Pi.single l w, Prod.ext ?_ ?_⟩
  · change fastTreeLeg i (k + Pi.single l w) = u
    rw [map_add, hk, fastTreeLeg_single, hi, Int.cast_zero, zero_smul, add_zero]
  · change fastTreeLeg j (k + Pi.single l w) = v
    rw [map_add, fastTreeLeg_single]
    change fastTreeLeg j k + d • (d⁻¹ • (v - fastTreeLeg j k)) = v
    rw [smul_inv_smul₀ hd]
    abel

private theorem fastTree_pair_surjective {i j : Fin 7} (hij : i ≠ j) :
    Function.Surjective ((fastTreeLeg i).prod (fastTreeLeg j)) := by
  obtain ⟨l, h | h⟩ := fastTreeCoeff_separates i j hij
  · exact fastTree_pair_surjective_of_coeff h.1 h.2
  · rintro ⟨u, v⟩
    obtain ⟨k, hk⟩ := fastTree_pair_surjective_of_coeff h.1 h.2 (v, u)
    exact ⟨k, Prod.ext (congrArg Prod.snd hk) (congrArg Prod.fst hk)⟩

/-- Any two distinct tree momenta with nonzero signed scales pull back
Lebesgue null sets to Lebesgue null sets on the four independent momenta. -/
theorem fastTree_pull {i j : Fin 7} (hij : i ≠ j) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Measure.QuasiMeasurePreserving
      (fun k : Shell 4 => (a • fastTreeLeg i k, b • fastTreeLeg j k)) volume volume := by
  let L := (fastTreeLeg i).prod (fastTreeLeg j)
  have hL : Measure.QuasiMeasurePreserving L volume volume := by
    refine ⟨L.continuous_of_finiteDimensional.measurable, ?_⟩
    obtain ⟨d, _, hd⟩ := L.exists_map_addHaar_eq_smul_addHaar volume
      ((volume : Measure Space3).prod volume) (fastTree_pair_surjective hij)
    rw [hd]
    exact Measure.AbsolutelyContinuous.rfl.smul_left d
  exact (MeasureTheory.QuasiMeasurePreserving.prodMap
    (Measure.quasiMeasurePreserving_smul (volume : Measure Space3) ha)
    (Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hb)).comp hL

end QG.Scalar.Scattering
