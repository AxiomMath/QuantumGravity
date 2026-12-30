import QG.Scalar.Geometry.ForwardRates.PositionInput
import QG.Scalar.Geometry.Radial.Evolution.RadialFreeEnergyJets
import QG.Scalar.Geometry.Radial.Regularity.RadialHighScalarJetBounds
import QG.Scalar.Geometry.MassVariation.MassRayCanonicalResidual

/-! Ordered Hölder estimates for the two types of mixed load factors. -/

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation

open private lpNorm_six_bound_of_directions from QG.Scalar.Geometry.Dirichlet.AuxSobolev
open private radial_productLists_length from QG.Scalar.Geometry.Radial.Evolution.RadialOrderedProduct
open private SpatialJetMemLp.mul_of_holder from QG.Scalar.Geometry.MassVariation.MassRayCanonicalResidual
open private spatialDifferentialWord_add from QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets

set_option maxHeartbeats 1000000

/-- An ordered position word of length at most `m` costs one free energy norm in spatial
Lebesgue L⁶. -/
theorem radial_free_position_word_six_price {m : ℕ} {w : Amp} (hw : SmoothEnergy w)
    (l : List Axis) (hl : l.length ≤ m) (i : ScalarModel.Component) :
    MemLp (spatialDerivative (position w i) l) 6 volume ∧
      lpNorm (spatialDerivative (position w i) l) 6 volume ≤
        (3 * compactSobolevConstant * 2) * xNorm m w := by
  have hLow : MemLp (spatialDerivative (position w i) l) 2 volume ∨
      MemLp (spatialDerivative (position w i) l) 6 volume := by
    cases l with
    | nil => exact Or.inr (position_memLp_six hw i)
    | cons k l => exact Or.inl ((free_spatial_jets hw i _).1.2 (by simp))
  have hGrad (k : Axis) :
      MemLp (partialD (spatialDerivative (position w i) l) k) 2 volume ∧
        lpNorm (partialD (spatialDerivative (position w i) l) k) 2 volume ≤ 2 * xNorm m w :=
    radial_position_word_l2 (k :: l) (by simp) (by simp; omega) hw i
  simpa only [mul_assoc] using lpNorm_six_bound_of_directions
    (spatial_smooth (position_smooth_order hw i) l 1) hLow hGrad

/-- Apply Hölder to the ordered Leibniz expansion through order `m`. -/
theorem mixed_load_ordered_mul {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r] [Fact (1 ≤ r)]
    {f g : Function3} (hf : SpatialJetMemLp p f) (hg : SpatialJetMemLp q g)
    {m : ℕ} {B G : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G)
    (hp : ∀ a : List Axis, a.length ≤ m → lpNorm (spatialDerivative f a) p volume ≤ B)
    (hq : ∀ a : List Axis, a.length ≤ m → lpNorm (spatialDerivative g a) q volume ≤ G) :
    SpatialJetMemLp r (f * g) ∧
      ∀ l : List Axis, l.length ≤ m →
        lpNorm (spatialDerivative (f * g) l) r volume ≤ 2 ^ m * (B * G) := by
  refine ⟨SpatialJetMemLp.mul_of_holder hf hg, fun l hl => ?_⟩
  let P := productLists l
  let U (i : Fin P.length) := spatialDerivative f P[i].1 * spatialDerivative g P[i].2
  have hu (i : Fin P.length) : MemLp (U i) r volume :=
    (hf.memLp P[i].1).mul (hg.memLp P[i].2)
  change lpNorm (spatialDerivative (fun x => f x * g x) l) r volume ≤ _
  rw [spatial_product hf.smooth hg.smooth]
  simp_rw [sum_map_eq_finset]
  have he : (fun x => ∑ i, U i x) = ∑ i, U i :=
    funext fun x => (Finset.sum_apply x _ _).symm
  change lpNorm (fun x => ∑ i, U i x) r volume ≤ _
  rw [he]
  refine (lpNorm_sum_le (s := Finset.univ) (fun i _ => hu i) (Fact.out)).trans ?_
  calc
    _ ≤ ∑ _ : Fin P.length, B * G := by
      refine Finset.sum_le_sum fun i _ => (spatial_lpNorm_mul (hf.memLp P[i].1) (hg.memLp P[i].2)).trans ?_
      have h := productLists_spec (List.getElem_mem (l := P) i.isLt)
      exact mul_le_mul (hp _ (h.1.length_le.trans hl)) (hq _ (h.2.1.length_le.trans hl)) lpNorm_nonneg hB
    _ = (P.length : ℝ) * (B * G) := by simp
    _ ≤ 2 ^ m * (B * G) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hB hG)
      change ((productLists l).length : ℝ) ≤ _
      rw [radial_productLists_length, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) hl

/-- Uniform estimates of finitely many summands price their pointwise
sum through the same ordered spatial derivatives. -/
theorem mixed_load_ordered_sum {ι : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : ι → Function3} (hf : ∀ i, SpatialJetMemLp p (f i)) {m : ℕ} {B : ι → ℝ}
    (h : ∀ i l, l.length ≤ m → lpNorm (spatialDerivative (f i) l) p volume ≤ B i) :
    SpatialJetMemLp p (fun x => ∑ i, f i x) ∧
      ∀ l : List Axis, l.length ≤ m →
        lpNorm (spatialDerivative (fun x => ∑ i, f i x) l) p volume ≤ ∑ i, B i := by
  classical
  have hWord (s : Finset ι) (l : List Axis) :
      spatialDerivative (∑ i ∈ s, f i) l = ∑ i ∈ s, spatialDerivative (f i) l := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, spatialDerivative_zero]
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      rw [← ih]
      simp only [← spatialDifferentialWord_real]
      exact spatialDifferentialWord_add (hf i).smooth (SpatialJetMemLp.sum s fun j _ => hf j).smooth l
  have he : (fun x => ∑ i, f i x) = ∑ i, f i :=
    funext fun x => (Finset.sum_apply x _ _).symm
  rw [he]
  refine ⟨SpatialJetMemLp.sum Finset.univ fun i _ => hf i, fun l hl => ?_⟩
  rw [hWord]
  exact (lpNorm_sum_le (s := Finset.univ) (fun i _ => (hf i).memLp l) Fact.out).trans
    (Finset.sum_le_sum fun i _ => h i l hl)

end QG.Scalar.Geometry.Dirichlet
