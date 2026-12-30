import QG.Scalar.Geometry.Spacetime.ADMAlgebra
import QG.Scalar.Geometry.Spacetime.HarmonicRicci

/-! Algebraic harmonic gauge completion on a priced Cauchy slice. -/

noncomputable section
open Matrix
open scoped ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Geometry

/-- The covariant contraction of the first metric jet using the inverse metric. -/
def cauchyHarmonicSource (B : Tensor) (J : Index → Tensor) (i : Index) : ℝ :=
  ∑ a, ∑ b, B a b * (J a b i - J i a b / 2)

private def timeRow (v : Index → ℝ) : Tensor :=
  Matrix.of fun i j => Fin.cases (v j) (fun a : Axis => Fin.cases (v a.succ) (fun _ : Axis => 0) j) i

private def timeCorrection (v : Index → ℝ) : Index → Tensor :=
  Fin.cases (timeRow v) (fun _ : Axis => 0)

private theorem cauchyHarmonicSource_add (B : Tensor) (J K : Index → Tensor) (i : Index) :
    cauchyHarmonicSource B (J + K) i =
      cauchyHarmonicSource B J i + cauchyHarmonicSource B K i := by
  unfold cauchyHarmonicSource
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Pi.add_apply, Matrix.add_apply]
  ring

private theorem cauchyHarmonicSource_timeCorrection_spatial (B : Tensor) (v : Index → ℝ)
    (i : Axis) : cauchyHarmonicSource B (timeCorrection v) i.succ = B 0 0 * v i.succ := by
  unfold cauchyHarmonicSource
  rw [Fin.sum_univ_succ]
  simp only [timeCorrection, Fin.cases_zero, Fin.cases_succ, Matrix.zero_apply, sub_zero,
    zero_div, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Fin.sum_univ_succ]
  simp [timeRow]

private theorem cauchyHarmonicSource_timeCorrection_zero (B : Tensor) (hB : B.IsSymm)
    (v : Index → ℝ) : cauchyHarmonicSource B (timeCorrection v) 0 = B 0 0 * v 0 / 2 := by
  unfold cauchyHarmonicSource
  rw [Fin.sum_univ_succ]
  have hsp (a : Axis) : (∑ b, B a.succ b *
      (timeCorrection v a.succ b 0 - timeCorrection v 0 a.succ b / 2)) =
      -(B 0 a.succ * (v a.succ / 2)) := by
    rw [Fin.sum_univ_succ]
    simp [timeCorrection, timeRow, hB.apply a.succ 0, mul_neg]
  simp_rw [hsp]
  rw [Fin.sum_univ_succ, Finset.sum_neg_distrib]
  simp only [timeCorrection, timeRow, Fin.cases_zero, Fin.cases_succ, Matrix.of_apply]
  have hhalf (a : Axis) : v a.succ - v a.succ / 2 = v a.succ / 2 := by ring
  simp only [hhalf, add_neg_cancel_right]
  ring

private def correctedTimeRow (B : Tensor) (J : Index → Tensor) : Index → ℝ :=
  Fin.cases (-2 * cauchyHarmonicSource B J 0 / B 0 0)
    (fun i : Axis => -cauchyHarmonicSource B J i.succ / B 0 0)

/-- The time row of the time derivative is corrected by the harmonic equation.
All spatial derivatives and the prescribed spatial metric velocity are retained. -/
def harmonicCauchyJet (B : Tensor) (J : Index → Tensor) : Index → Tensor :=
  J + timeCorrection (correctedTimeRow B J)

theorem harmonicCauchyJet_source_zero (B : Tensor) (hB : B.IsSymm) (h₀ : B 0 0 ≠ 0)
    (J : Index → Tensor) (i : Index) : cauchyHarmonicSource B (harmonicCauchyJet B J) i = 0 := by
  rw [harmonicCauchyJet, cauchyHarmonicSource_add]
  refine Fin.cases ?_ (fun a => ?_) i
  · rw [cauchyHarmonicSource_timeCorrection_zero B hB]
    simp only [correctedTimeRow, Fin.cases_zero]
    field_simp
    ring
  · rw [cauchyHarmonicSource_timeCorrection_spatial]
    simp only [correctedTimeRow, Fin.cases_succ]
    field_simp
    ring

theorem harmonicCauchyJet_spatial (B : Tensor) (J : Index → Tensor) (i : Axis) :
    harmonicCauchyJet B J i.succ = J i.succ := by
  simp [harmonicCauchyJet, timeCorrection]

theorem harmonicCauchyJet_spatialVelocity (B : Tensor) (J : Index → Tensor) (i j : Axis) :
    harmonicCauchyJet B J 0 i.succ j.succ = J 0 i.succ j.succ := by
  simp [harmonicCauchyJet, timeCorrection, timeRow]

theorem harmonicCauchyJet_symm (B : Tensor) (J : Index → Tensor)
    (hJ : ∀ i, (J i).IsSymm) (i : Index) : (harmonicCauchyJet B J i).IsSymm := by
  have hrow (v : Index → ℝ) : (timeRow v).IsSymm := by
    ext a b
    refine Fin.cases (Fin.cases ?_ (fun i => ?_) b) (fun i => Fin.cases ?_ (fun j => ?_) b) a <;> rfl
  apply (hJ i).add
  refine Fin.cases (hrow _) (fun _ => Matrix.isSymm_zero) i

/-- The inverse temporal coefficient on a positive ADM slice never vanishes. -/
theorem inverse_assemble_time_time (h : Mat3) (N : ℝ) (V : Axis → ℝ)
    (hh : h.PosDef) (hN : 0 < N) : (assemble h N V)⁻¹ 0 0 = -1 / N ^ 2 := by
  have he := ADM.inv_assemble_mulVec h N V hh hN (Pi.single 0 1)
  have htime := congrFun he (0 : Index)
  have heq : (assemble h N V)⁻¹ 0 0 = -N⁻¹ / N := by
    simpa [mulVec_single_one, col_apply, Fin.sum_univ_succ, Fin.succ_ne_zero] using htime
  rw [heq]
  field_simp

theorem harmonicCauchyJet_matSmooth {n : ℕ} {B : Space3 → Tensor}
    {J : Space3 → Index → Tensor} (hB : MatSmooth n B)
    (hJ : ∀ k : Index, MatSmooth n (fun x => J x k)) (h₀ : ∀ x, B x 0 0 ≠ 0)
    (k : Index) : MatSmooth n (fun x => harmonicCauchyJet (B x) (J x) k) := by
  have hs (i : Index) : ContDiff ℝ n (fun x => cauchyHarmonicSource (B x) (J x) i) :=
    ContDiff.sum fun a _ => ContDiff.sum fun b _ =>
      (hB a b).mul ((hJ a b i).sub ((hJ i a b).div_const 2))
  have hv (i : Index) : ContDiff ℝ n (fun x => correctedTimeRow (B x) (J x) i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (contDiff_const.mul (hs 0)).div (hB 0 0) h₀
    · exact (hs j.succ).neg.div (hB 0 0) h₀
  intro i j
  apply (hJ k i j).add
  refine Fin.cases ?_ (fun _ => contDiff_const) k
  refine Fin.cases (hv j) (fun i => Fin.cases (hv i.succ) (fun _ => contDiff_const) j) i

end QG.Scalar.Geometry.AuxiliaryPrice
