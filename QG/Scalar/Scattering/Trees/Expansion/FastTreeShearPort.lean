import QG.Scalar.Scattering.Trees.Expansion.FastTreeWhite
import QG.Scalar.Scattering.Trees.Expansion.FastTreePort
import QG.Scalar.Scattering.DatedPackets.DatedShearPolar
import QG.Scalar.Fields.Returns.Gap.RareReturnBareOpening

/-! The ordered shear uses all three screen projections and the reflected
white coefficient. The projection cost is uniform down to zero frequency. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

open Boson Boson.TensorTests Fields

open private tensorScreen_coord_bound from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorScreen
open private datedShear_plane_neg from QG.Scalar.Scattering.DatedPackets.DatedShearPolar
open private cutoff_weight_neg from QG.Scalar.Fields.Returns.Gap.RareReturnBareOpening

private theorem screen_bound (x : Component) (z : Space3) (i : Component) :
    ‖screenCoordinate x z i‖ ≤ 2 := by
  rcases x with ⟨a,b⟩ | ⟨⟩
  · exact tensorScreen_coord_bound a b i z
  rcases i with ⟨a,b⟩ | ⟨⟩ <;> norm_num [screenCoordinate]

private theorem turn_norm (i : Component) : ‖fastTreeTurn i‖ = 1 := by
  unfold fastTreeTurn
  split <;> simp

private def factor (c : Constants) :=
  ‖(6 / ((c.hbar : ℂ) * Real.sqrt 2))‖ * Fintype.card (Spins 3) * 8

private theorem shear_bound (c : Constants) (z : Space3 × Space3) (w : ℝ) (B : ℝ)
    (h : ∀ s, ‖(w : ℂ) * fastShear_uncut c (planeTriple z) s‖ ≤ B)
    (h' : ∀ s, ‖(w : ℂ) * fastShear_uncut c (-(planeTriple z)) s‖ ≤ B)
    (x y d : Component) :
    ‖(w : ℂ) * fastTreeShear c x y d z‖ ≤ factor c * B := by
  have hW (s : Spins 3) : ‖(w : ℂ) * fastTreeWhite c s z‖ ≤ B := by
    unfold fastTreeWhite
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_div_assoc, mul_add,
      ← Complex.conj_ofReal w, ← map_mul, Complex.conj_ofReal]
    simp only [norm_mul _ (fastTreeTurn _), norm_mul _ (conj (fastTreeTurn _)),
      Complex.norm_conj, turn_norm, mul_one, norm_div, Complex.norm_ofNat]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_conj, mul_two]
    exact add_le_add (h s) (h' s)
  have hB := (norm_nonneg _).trans (h (fun _ => sc))
  unfold fastTreeShear
  rw [mul_left_comm, Finset.mul_sum, norm_mul]
  let K := 6 / ((c.hbar : ℂ) * Real.sqrt 2)
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
  calc
    _ ≤ ‖K‖ * ∑ _s : Spins 3, B * 2 * 2 * 2 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) (norm_nonneg _)
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, norm_mul, norm_mul, norm_mul]
      gcongr
      · exact hW s
      all_goals exact screen_bound _ _ _
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [factor, K]
      ring

theorem fastTreeShear_port (c : Constants) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    ∃ B ≥ (0 : ℝ), ∀ {m leaf x y z}, FastTreePort δ R m leaf x y z →
      ∀ d, ‖fastTreeShear c x y d z‖ ≤ B * fastTreeCost leaf m := by
  obtain ⟨B,hB,h⟩ := FastTreeRow.port c hδ hR
  refine ⟨factor c * B, by unfold factor; positivity, ?_⟩
  intro m leaf x y z hp d
  have hw (s) : ‖fastShear_uncut c (-(planeTriple z)) s‖ ≤ B * fastTreeCost leaf m := by
    rw [← datedShear_plane_neg]
    exact h hp.neg (.shear s) trivial
  rw [mul_assoc]
  simpa only [Complex.ofReal_one, one_mul] using
    shear_bound c z 1 (B * fastTreeCost leaf m)
      (fun s => by rw [Complex.ofReal_one, one_mul]; exact h hp (.shear s) trivial)
      (fun s => by rw [Complex.ofReal_one, one_mul]; exact hw s) x y d

/-- A square-integrable price for the physical opening on the lab shell. -/
theorem fastTreeShear_shell (c : Constants) (A : Shear c) :
    ∃ B ≥ (0 : ℝ), ∀ x y d z,
    ‖(A.cut.weight (planeTriple z) : ℂ) * fastTreeShear c x y d z‖ ≤
      B * shellMajorant A.cut.first z.1 := by
  obtain ⟨B,hB,h⟩ := fastShear_physical c
  obtain ⟨_,hprice,_⟩ := h A
  refine ⟨factor c * B, by unfold factor; positivity, fun x y d z => ?_⟩
  rw [mul_assoc]
  refine shear_bound c z _ _ (fun s => hprice (planeTriple z) s 0) ?_ x y d
  intro s
  have he : A.cut.weight (-planeTriple z) = A.cut.weight (planeTriple z) :=
    cutoff_weight_neg _ _
  simpa only [fastShear_kernel, he, shellMajorant, Pi.neg_apply, norm_neg]
    using hprice (-(planeTriple z)) s 0

end QG.Scalar.Scattering
