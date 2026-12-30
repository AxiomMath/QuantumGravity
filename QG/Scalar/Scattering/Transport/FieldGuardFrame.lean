import QG.Scalar.Scattering.Transport.FieldCutRange
import QG.Scalar.Scattering.Transport.FieldCutRelabel
import QG.Scalar.Fields.Occupation.TripleShell

/-! The scalar cut tests pass through the physical frame integral and ordered triple sum. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel ScalarModel.BH
open private guardFrameAverageOp_inner signedFrameOp from QG.Scalar.Fields.Occupation.TripleShell

set_option autoImplicit false

private theorem fieldCutTest_guardFrameAverage {c : Constants} {g n : ℕ}
    (μ : Measure Mat3) [IsProbabilityMeasure μ] (j : ℕ) (A : Mat3 → Mat3) (hA : Measurable A)
    (a : Fin 3 ↪ Fin n) (l : Spins n) (v : ℕ → Fields.GuardShellL2 n)
    (hv : ∃ C : ℝ, ∀ i, ‖v i‖ ≤ C)
    (ha : ∀ Q : Mat3, FieldCutTest c g (fun i => ⇑(Fields.guardAverageOp c j Q a l (v i)))) :
    FieldCutTest c g (fun i => ⇑(Fields.guardFrameAverageOp c μ j A hA a l (v i))) := by
  refine ⟨fun i => Lp.memLp _, ?_⟩
  intro u hu huLp t ht s
  obtain ⟨C, hC⟩ := hv
  obtain ⟨d, hd, hmajor⟩ := hu.majorant s
  let w (i : ℕ) : Fields.GuardShellL2 n := (huLp (t i) s).toLp (fun q => u (t i) q s)
  let D := hd.toLp d
  have hNorm (i : ℕ) : ‖w i‖ ≤ ‖D‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(huLp (t i) s).coeFn_toLp, hd.coeFn_toLp, hmajor (t i)] with q hw hdq hq
    change ‖(huLp (t i) s).toLp (fun q => u (t i) q s) q‖ ≤ ‖hd.toLp d q‖
    rw [hw, hdq, Real.norm_eq_abs]
    exact hq.trans (le_abs_self _)
  have hInner (z : Fields.GuardShellL2 n) (i : ℕ) :
      ⟪z, w i⟫_ℂ = ∫ q, conj (z q) * u (t i) q s := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(huLp (t i) s).coeFn_toLp] with q hq
    change (w i) q = u (t i) q s at hq
    simp only [RCLike.inner_apply, hq, mul_comm]
  let F (i : ℕ) (Q : Mat3) := ⟪Fields.guardAverageOp c j (A Q) a l (v i), w i⟫_ℂ
  have hFrame (Q : Mat3) : Tendsto (fun i => F i Q) atTop (𝓝 0) :=
    ((ha (A Q)).pair u hu huLp t ht s).congr fun i =>
      (hInner (Fields.guardAverageOp c j (A Q) a l (v i)) i).symm
  have hPair (i : ℕ) := guardFrameAverageOp_inner c μ j A hA a l (v i) (w i)
  have hBound (i : ℕ) (Q : Mat3) : ‖F i Q‖ ≤ C * ‖D‖ := by
    let T := Fields.guardAverageOp c j (A Q) a l
    have hT : ‖T (v i)‖ ≤ ‖v i‖ :=
      (T.le_opNorm (v i)).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (Fields.guardAverageOp_norm_le_one c j (A Q) a l) (norm_nonneg (v i)))
    exact (norm_inner_le_norm (T (v i)) (w i)).trans
      (mul_le_mul (hT.trans (hC i)) (hNorm i) (norm_nonneg _) ((norm_nonneg _).trans (hC i)))
  have hLimit : Tendsto (fun i => ∫ Q, F i Q ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (μ := μ) (F := F) (f := fun _ => (0 : ℂ)) (fun _ => C * ‖D‖)
      (fun i => (hPair i).1.aestronglyMeasurable) (integrable_const _)
      (fun i => ae_of_all _ (hBound i)) (ae_of_all _ hFrame)
  exact hLimit.congr fun i => (hPair i).2.symm.trans
    (hInner (Fields.guardFrameAverageOp c μ j A hA a l (v i)) i)

/-- The normalized two-orientation frame integral and ordered triple sum satisfy the scalar tests. -/
theorem FieldCutTest.guardTriples {c : Constants} {g n : ℕ}
    (μ : Measure Mat3) [IsProbabilityMeasure μ] (j : ℕ) (l : Spins n)
    (v : ℕ → Fields.GuardShellL2 n) (hv : ∃ C : ℝ, ∀ i, ‖v i‖ ≤ C)
    (ha : ∀ (Q : Mat3) (a : Fin 3 ↪ Fin n),
      FieldCutTest c g (fun i => ⇑(Fields.guardAverageOp c j Q a l (v i)))) :
    FieldCutTest c g (fun i => ⇑(Fields.guardTriplesOp n c μ j l (v i))) := by
  classical
  have hSigned (a : Fin 3 ↪ Fin n) : FieldCutTest c g (fun i => ⇑(signedFrameOp c μ j a l (v i))) := by
    have hNeg : Measurable (fun Q : Mat3 => -Q) := continuous_neg.measurable
    let T := Fields.guardFrameAverageOp c μ j id measurable_id a l
    let S := Fields.guardFrameAverageOp c μ j (fun Q => -Q) hNeg a l
    have hT := fieldCutTest_guardFrameAverage μ j id measurable_id a l v hv (fun Q => ha Q a)
    have hS := fieldCutTest_guardFrameAverage μ j (fun Q => -Q) hNeg a l v hv (fun Q => ha Q a)
    let half : ℂ := ((1 / 2 : ℝ) : ℂ)
    refine (((hT.add hS).mul (measurable_const (a := half)) (fun _ => le_rfl)).congr fun i => ?_)
    filter_upwards [Lp.coeFn_smul half (T (v i) + S (v i)), Lp.coeFn_add (T (v i)) (S (v i))]
      with q hScale hAdd
    change half * (T (v i) q + S (v i) q) = (half • (T (v i) + S (v i))) q
    exact (hScale.trans (congrArg (fun z : ℂ => half * z) hAdd)).symm
  let z (a : Fin 3 ↪ Fin n) (i : ℕ) := signedFrameOp c μ j a l (v i)
  have hSum := FieldCutTest.sum (c := c) (g := g) Finset.univ
    (v := fun a i => ⇑(z a i)) (fun a _ => hSigned a)
  let scale : ℂ := ((1 / (r j) ^ 6 : ℝ) : ℂ)
  refine ((hSum.mul (measurable_const (a := scale)) (fun _ => le_rfl)).congr fun i => ?_)
  filter_upwards [Lp.coeFn_smul scale (∑ a, z a i), Lp.coeFn_finsetSum Finset.univ (fun a => z a i)]
    with q hScale hSum
  simp only [Finset.sum_apply, Fields.guardTriplesOp, smul_apply, sum_apply]
  change scale * (∑ a, z a i q) = (scale • ∑ a, z a i) q
  simpa only [Finset.sum_apply] using
    (hScale.trans (congrArg (fun z : ℂ => scale * z) hSum)).symm

end QG.Scalar.Scattering
