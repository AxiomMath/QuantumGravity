import QG.Scalar.Fields.Peierls.PeierlsGaugeDual
import QG.Canonical.EnergyBoundary

/-! Critical coefficient norms from the homogeneous ADM energy slots. -/

noncomputable section

open Matrix MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Fields

open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian

open private ofReal_three_halves from QG.Canonical.EnergyBoundary
open private holder_six_six from QG.Scalar.Geometry.Dirichlet.PerturbHolder

private theorem cutoffDot_memLp {F G : Metric3} {p q r : ENNReal}
    [ENNReal.HolderTriple p q r]
    (hF : ∀ i j, MemLp (fun x => F x i j) p volume)
    (hG : ∀ i j, MemLp (fun x => G x i j) q volume) :
    MemLp (fun x => dot3 (F x) (G x)) r volume := by
  simp only [dot3]
  exact memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => (hF i j).fun_mul (hG i j)

private theorem cutoffCurvature_memLp {c : Constants} {h H : Metric3} {q : ENNReal}
    (hB : ∀ i j, MemLp (fun x => (h x)⁻¹ i j) ⊤ volume)
    (hv : MemLp (fun x => Real.sqrt (h x).det) ⊤ volume)
    (hH : ∀ i j, MemLp (fun x => H x i j) q volume) (i j : Axis) :
    MemLp (fun x => cutoffCurvatureTerm c h (H x) x i j) q volume := by
  have hdot : MemLp (fun x => dot3 (h x)⁻¹ (H x)) q volume := cutoffDot_memLp hB hH
  have hra : MemLp (fun x => raised (h x)⁻¹ (H x) i j) q volume := by
    simp only [raised, Matrix.of_apply]
    refine memLp_finsetSum _ fun k _ => memLp_finsetSum _ fun l _ => ?_
    have he : MemLp (fun x => (h x)⁻¹ i k * (h x)⁻¹ j l) ⊤ volume :=
      (hB i k).fun_mul (hB j l)
    exact he.fun_mul (hH k l)
  simp only [cutoffCurvatureTerm, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, div_eq_mul_inv]
  exact (hv.mul_const c.gamma⁻¹).fun_mul ((hdot.fun_mul (hB i j)).sub hra)

/-- The ADM commutator coefficients live in the critical dual classes under
the spatial homogeneous-energy norms. The order-two term needs only the
L⁶ lapse and L⁶ metric variation. -/
theorem gaugeCutoffCoefficients_memLp
    {c : Constants} {z : QG.Geometry.Fields} {p : Potentials} {m : Function3}
    {Y : Vector3} {U : Space3 → Direction}
    (hh : ∀ i j, MemLp (fun x => z.metric c p x i j) ⊤ volume)
    (hB : ∀ i j, MemLp (fun x => (z.metric c p x)⁻¹ i j) ⊤ volume)
    (hv : MemLp (fun x => Real.sqrt (z.metric c p x).det) ⊤ volume)
    (hΓ : ∀ k i j, MemLp (fun x => gamma3 (z.metric c p) x k i j) 2 volume)
    (hP : ∀ i j, MemLp (fun x => z.momentum c p x i j) 2 volume)
    (hS : ∀ i, MemLp (scalarFlow (z.metric c p) z m Y i) 2 volume)
    (hm₀ : MemLp m ⊤ volume) (hm₆ : MemLp m 6 volume)
    (hmd : ∀ i, MemLp (partialD m i) 2 volume)
    (hY₀ : ∀ i, MemLp (Y i) ⊤ volume) (hY₆ : ∀ i, MemLp (Y i) 6 volume)
    (hUh : ∀ i j, MemLp (fun x => (U x).metric i j) 6 volume)
    (hUP : ∀ i j, MemLp (fun x => (U x).momentum i j) 2 volume)
    (hUφ : MemLp (fun x => (U x).phi) 6 volume) :
    (∀ i, MemLp (gaugeCutoffFirstCoeff c z p m Y U i) (3/2) volume) ∧
      ∀ i j, MemLp (gaugeCutoffSecondCoeff c z p m Y U i j) 3 volume := by
  have h : Real.HolderTriple 6 2 (3/2) := by rw [Real.holderTriple_iff]; norm_num
  let _ : ENNReal.HolderTriple 6 2 (3/2) := by simpa [ofReal_three_halves] using h.ennrealOfReal
  let _ := holder_six_six
  have hf (α : Axis → ℝ) :
      MemLp (fun x => (gaugeCutoffJetPair c z p m Y (U x) x) (α, 0)) (3/2) volume := by
    have hM (i j : Axis) :
        MemLp (fun x => cutoffMetricTerm (z.metric c p) Y α x i j) 6 volume := by
      simp only [cutoffMetricTerm, Matrix.of_apply]
      exact memLp_finsetSum _ fun k _ =>
        (((hh k j).fun_mul (hY₆ k)).mul_const (α i)).add
          (((hh i k).fun_mul (hY₆ k)).mul_const (α j))
    have hT (i j : Axis) :
        MemLp (fun x => cutoffLieMomentumTerm (z.momentum c p) Y α x i j) 2 volume := by
      simp only [cutoffLieMomentumTerm, Matrix.of_apply]
      exact memLp_finsetSum _ fun k _ =>
        ((((hY₀ k).fun_mul (hP i j)).sub ((hP k j).fun_mul (hY₀ i))).sub
          ((hP i k).fun_mul (hY₀ j))).mul_const (α k)
    have hG (i j : Axis) :
        MemLp (fun x => cutoffLapseHessian (z.metric c p) m α 0 x i j) 2 volume := by
      simp only [cutoffLapseHessian, Matrix.of_apply, Matrix.zero_apply, mul_zero, zero_add]
      exact (((hmd j).const_mul (α i)).add ((hmd i).const_mul (α j))).sub
        (memLp_finsetSum _ fun k _ => ((hΓ k i j).fun_mul hm₀).mul_const (α k))
    have hC := cutoffCurvature_memLp (c := c) hB hv hG
    have hF : MemLp (fun x => ∑ i, scalarFlow (z.metric c p) z m Y i x * α i) 2 volume :=
      memLp_finsetSum _ fun i _ => (hS i).mul_const (α i)
    change MemLp (fun x =>
      dot3 (cutoffMetricTerm (z.metric c p) Y α x) (U x).momentum -
        dot3 (cutoffLieMomentumTerm (z.momentum c p) Y α x -
          cutoffCurvatureTerm c (z.metric c p) (cutoffLapseHessian (z.metric c p) m α 0 x) x)
            (U x).metric -
        (∑ i, scalarFlow (z.metric c p) z m Y i x * α i) * (U x).phi) (3/2) volume
    exact ((cutoffDot_memLp hM hUP).sub (cutoffDot_memLp
      (fun i j => show MemLp (fun x => _ - _) 2 volume from (hT i j).sub (hC i j)) hUh)).sub
        (hF.fun_mul hUφ)
  have hs (β : Mat3) : MemLp (fun x => gaugeCutoffJetPair c z p m Y (U x) x (0, β)) 3 volume := by
    have hG (i j : Axis) :
        MemLp (fun x => cutoffLapseHessian (z.metric c p) m 0 β x i j) 6 volume := by
      simp only [cutoffLapseHessian, Matrix.of_apply, Pi.zero_apply, zero_mul, add_zero,
        mul_zero, Finset.sum_const_zero, sub_zero]
      exact hm₆.mul_const (β i j)
    have hC := cutoffCurvature_memLp (c := c) hB hv hG
    change MemLp (fun x =>
      dot3 (cutoffMetricTerm (z.metric c p) Y 0 x) (U x).momentum -
        dot3 (cutoffLieMomentumTerm (z.momentum c p) Y 0 x -
          cutoffCurvatureTerm c (z.metric c p) (cutoffLapseHessian (z.metric c p) m 0 β x) x)
            (U x).metric -
        (∑ i, scalarFlow (z.metric c p) z m Y i x * 0) * (U x).phi) 3 volume
    simp only [cutoffMetricTerm, cutoffLieMomentumTerm, dot3, Matrix.of_apply, Pi.zero_apply,
      mul_zero, zero_add, Finset.sum_const_zero, zero_mul, Matrix.sub_apply, zero_sub,
      neg_mul, Finset.sum_neg_distrib, neg_neg, sub_zero]
    exact cutoffDot_memLp hC hUh
  exact ⟨fun i => hf (Pi.single i 1), fun i j => hs (Matrix.single i j 1)⟩

end QG.Scalar.Fields
