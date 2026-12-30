import QG.Scalar.Scattering.SoftLimits.Packets.SoftResidue
import QG.Scalar.Scattering.SoftLimits.Packets.SoftSignedTT
import QG.Scalar.Scattering.Collision.Angular.PairHardTensor
import QG.Scalar.Scattering.SoftLimits.Marks.SoftNominalTensor

/-! Boundedness and continuity of the residue with the inverse radius removed. -/

noncomputable section
open Filter Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson

open private norm_unitDirection_eq_one from QG.Scalar.Scattering.SoftLimits.Packets.SoftBoostUniform
open private continuousAt_unitDirection_of_ne_zero
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedWindowContinuity
open private softNominal_Tsoft_continuousAt from QG.Scalar.Scattering.SoftLimits.Marks.SoftNominalTensor

/-- The residue is uniformly bounded over a compact conserving hard family,
all nonzero marks, and all spin labels. -/
theorem softResidue_bound (c : Constants) {U V : Set (Shell 2)} (hUV : Hard U V) :
    ∃ C ≥ (0 : ℝ), ∀ p ∈ U, ∀ y ∈ V, total p = total y →
      ∀ l : Space3, l ≠ 0 → ∀ i j, ‖softResidue c p y l i j‖ ≤ C := by
  obtain ⟨B, hB, hTree⟩ := pairHard_tree_bound c hUV
  have hEnergy : Continuous (fun p : Shell 2 => (total p).1) := by
    unfold total nullVec
    fun_prop
  obtain ⟨D, hD⟩ := hUV.1.bddAbove_image hEnergy.continuousOn
  let E := max D 0
  have hE : 0 ≤ E := le_max_right _ _
  let C := B * (|c.vertex| / 2 * (4 * E))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro p hp y hy ht l hl i j
  have hpEnergy : (total p).1 ≤ E := (hD (mem_image_of_mem _ hp)).trans (le_max_left _ _)
  have hsum : ∑ a, signedLegs p y a = 0 := by rw [signedLegs_sum_eq, ht, sub_self]
  rcases hj : j 2 with ⟨a, b⟩ | s
  · let T (z : Shell 2) := ∑ k, Tsoft (nullVec (z k)) (unitDirection l) a b
    have hTensor (z : Shell 2) : |T z| ≤ 2 * (total z).1 := by
      calc
        _ ≤ ∑ k, |Tsoft (nullVec (z k)) (unitDirection l) a b| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k, 2 * ‖z k‖ := Finset.sum_le_sum fun k _ => by
          simpa only [nullVec, abs_of_nonneg (norm_nonneg _)] using
            (softSignedTT _ (minkowski_null_self (z k))
              (unitDirection l) (norm_unitDirection_eq_one hl) a b).2
        _ = _ := by simp only [Finset.mul_sum, total, Prod.fst_sum, nullVec]
    have hDiff : |T p - T y| ≤ 4 * E :=
      (abs_sub _ _).trans ((add_le_add (hTensor p) (hTensor y)).trans (by
        rw [← ht]
        linarith only [hpEnergy]))
    simp only [softResidue, hj]
    change ‖treeEntry c p y i (firstTwo j) / 2 *
      ((c.vertex / 2 * (T p - T y) : ℝ) : ℂ)‖ ≤ C
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul (hTree p hp y hy hsum i (firstTwo j))
      (mul_le_mul_of_nonneg_left hDiff (by positivity)) (by positivity) hB
  · simpa only [softResidue, hj, norm_zero] using hC

/-- At a conserving hard pair with nonzero limiting soft gaps, the residue
converges along any filter on which the three momenta converge. -/
theorem softResidue_tendsto (c : Constants) {ι : Type*} {d : Filter ι}
    {p y : ι → Shell 2} {l : ι → Space3} {u v : Shell 2} {l₀ : Space3}
    (hp : Tendsto p d (𝓝 u)) (hy : Tendsto y d (𝓝 v)) (hl : Tendsto l d (𝓝 l₀))
    {U V : Set (Shell 2)} (hUV : Hard U V) (hu : u ∈ U) (hv : v ∈ V)
    (ht : total u = total v) (h₀ : l₀ ≠ 0)
    (hgap : ∀ i, let t := signedLegs u v i
      t.1 - ⟪t.2, unitDirection l₀⟫_ℝ ≠ 0)
    (i : Spins 2) (j : Spins 3) :
    Tendsto (fun n => softResidue c (p n) (y n) (l n) i j) d (𝓝 (softResidue c u v l₀ i j)) := by
  rcases hj : j 2 with ⟨a, b⟩ | s
  · have hRegular : (u, v) ∈ treeRegular 2 2 := hard_subset_treeRegular hUV
      ⟨⟨hu, hv⟩, by change total u - total v = 0; rw [ht, sub_self]⟩
    have hTree := (smooth_treeEntry c i (firstTwo j) (u, v) hRegular.1.1
      hRegular.2.1.1 hRegular.2.2).continuousAt.tendsto.comp (hp.prodMk_nhds hy)
    have hUnit : Tendsto (fun n => unitDirection (l n)) d (𝓝 (unitDirection l₀)) :=
      (continuousAt_unitDirection_of_ne_zero h₀).tendsto.comp hl
    have hUnitNe : unitDirection l₀ ≠ 0 := by
      apply norm_ne_zero_iff.mp
      rw [norm_unitDirection_eq_one h₀]
      exact one_ne_zero
    have hNull : Continuous nullVec := by unfold nullVec; fun_prop
    have hLeg (k : PairIndex 2 2) :
        Tendsto (fun n => signedLegs (p n) (y n) k) d (𝓝 (signedLegs u v k)) := by
      rcases k with k | k
      · exact hNull.continuousAt.tendsto.comp ((continuous_apply k).continuousAt.tendsto.comp hp)
      · exact (hNull.continuousAt.tendsto.comp
          ((continuous_apply k).continuousAt.tendsto.comp hy)).neg
    have hTensor : Tendsto
        (fun n => ∑ k, Tsoft (signedLegs (p n) (y n) k) (unitDirection (l n)) a b) d
        (𝓝 (∑ k, Tsoft (signedLegs u v k) (unitDirection l₀) a b)) :=
      tendsto_finsetSum _ fun k _ =>
        (softNominal_Tsoft_continuousAt hUnitNe (hgap k) a b).tendsto.comp
          ((hLeg k).prodMk_nhds hUnit)
    have hSum (x z : Shell 2) (w : Space3) :
        (∑ k, Tsoft (signedLegs x z k) (unitDirection w) a b) =
          (∑ k, Tsoft (nullVec (x k)) (unitDirection w) a b) -
            ∑ k, Tsoft (nullVec (z k)) (unitDirection w) a b := by
      simp only [Fintype.sum_sum_type, signedLegs, Sum.elim_inl, Sum.elim_inr,
        Function.comp_apply, softSignedTT_neg, Matrix.neg_apply, Finset.sum_neg_distrib,
        sub_eq_add_neg]
    have hSoft := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (hTensor.const_mul (c.vertex / 2))
    simpa only [Function.comp_def, hSum, softResidue, hj] using
      (hTree.div_const (2 : ℂ)).mul hSoft
  · simpa only [softResidue, hj] using (tendsto_const_nhds (x := (0 : ℂ)) (f := d))

end QG.Scalar.Scattering
