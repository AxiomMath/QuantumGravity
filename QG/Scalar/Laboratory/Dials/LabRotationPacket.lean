import QG.Scalar.Laboratory.Dials.LabRotationLocal
import QG.Scalar.Laboratory.Controls.LabPositionPacket

/-! Rotation errors in the original forty-leg position packet. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace QG.Scalar.Laboratory.LabTriangle.RotationPlanes

open QG.ScalarModel QG.ScalarModel.Lab QG.Boson QG.Spectral PositionPacket
open private sectors boost_eq rotation_continuous from QG.Scalar.Laboratory.Dials.LabTriangleMoved
open private withMoment withMoment_product withMoment_integral withMoment_integrable
  from QG.Scalar.Laboratory.Controls.LabPositionPacket

private theorem position_secondMoment (E : Envelopes) (j : ℕ) :
    Integrable (fun X => ‖packet E j X‖ ^ 2 * ‖X - centres‖ ^ 2) ∧
      (∫ X, ‖packet E j X‖ ^ 2 * ‖X - centres‖ ^ 2) ≤ E.ξ ^ 2 * momentBound E 2 := by
  let D : Forty → ℝ := fun X => ‖packet E j X‖ ^ 2 * ‖X - centres‖ ^ 2
  let F (i : Fin 40) (X : Forty) : ℝ := ∏ k, withMoment E 2 i k (X k)
  let G : Forty → ℝ := fun X => E.ξ ^ 2 * ∑ i, F i X
  have hF (i : Fin 40) : Integrable (F i) :=
    Integrable.fintype_prod (withMoment_integrable E 2 i)
  have hG : Integrable G :=
    (integrable_finsetSum _ (fun i _ => hF i)).const_mul _
  have h0 (X : Forty) : 0 ≤ D X := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hB (X : Forty) : D X ≤ G X := by
    let q (i : Fin 40) := 1 + ‖E.ξ⁻¹ • (X i - centres i)‖
    have hq (i : Fin 40) : 0 ≤ q i := by dsimp [q]; positivity
    have hi (i : Fin 40) : ‖X i - centres i‖ ≤ E.ξ * q i := by
      have hh : E.ξ • (E.ξ⁻¹ • (X i - centres i)) = X i - centres i := by
        rw [smul_smul, mul_inv_cancel₀ E.scale.ne', one_smul]
      calc
        _ = ‖E.ξ • (E.ξ⁻¹ • (X i - centres i))‖ := congrArg norm hh.symm
        _ = E.ξ * ‖E.ξ⁻¹ • (X i - centres i)‖ := by
          rw [norm_smul, Real.norm_of_nonneg E.scale.le]
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) E.scale.le
    have hn : ‖X - centres‖ ≤ E.ξ * (∑ i, q i ^ 2).sqrt := by
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg E.scale.le (Real.sqrt_nonneg _))).mpr
      intro i
      have hsum : 0 ≤ ∑ k, q k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
      have hqi : q i ≤ (∑ k, q k ^ 2).sqrt := by
        apply (sq_le_sq₀ (hq i) (Real.sqrt_nonneg _)).mp
        rw [Real.sq_sqrt hsum]
        exact Finset.single_le_sum (fun k _ => sq_nonneg (q k)) (Finset.mem_univ i)
      exact (hi i).trans (mul_le_mul_of_nonneg_left hqi E.scale.le)
    have hsum : 0 ≤ ∑ i, q i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
    rw [mul_pow, Real.sq_sqrt hsum] at hsq
    calc
      _ ≤ ‖packet E j X‖ ^ 2 * (E.ξ ^ 2 * ∑ i, q i ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = G X := by
        unfold G
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [show F i X = q i ^ 2 * ‖packet E j X‖ ^ 2 from withMoment_product E j 2 i X,
          mul_comm]
  have hm : AEStronglyMeasurable D volume :=
    (density_integrable E j).aestronglyMeasurable.mul
      ((continuous_id.sub continuous_const).norm.pow 2).aestronglyMeasurable
  have hD : Integrable D := hG.mono' hm (Eventually.of_forall fun X => by
    rw [Real.norm_of_nonneg (h0 X)]
    exact hB X)
  refine ⟨hD, (integral_mono hD hG hB).trans_eq ?_⟩
  unfold G
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hF i)]
  simp only [F, withMoment_integral, momentBound]

variable {c : Constants} (x : Realized c)

/-- Squared norm of the original boost error on one reached column. -/
def rotationError (v : x.H.E) (X : Forty) : ℝ :=
  ‖x.F.boost (triangle.pose X) v - v‖ ^ 2

private theorem rotationError_measurable (v : x.H.E) : Measurable (rotationError x v) := by
  classical
  have hc : ContinuousOn (rotationError x v) good :=
    ((continuousOn_iff_continuous_domRestrict.mpr (rotation_continuous x v)).sub
      continuousOn_const).norm.pow 2
  have hm : Measurable (good.piecewise (rotationError x v) (fun _ => 0)) :=
    hc.measurable_piecewise continuousOn_const good_open.measurableSet
  convert hm using 1
  funext X
  by_cases hX : X ∈ good
  · simp [Set.piecewise, hX]
  · simp only [Set.piecewise, hX, ite_false]
    change ‖x.F.boost (pose X) v - v‖ ^ 2 = 0
    simp [pose, hX, boost_eq, Sectors.boost_identity]

private theorem rotationError_le (v : x.H.E) (X : Forty) :
    rotationError x v X ≤ (2 * ‖v‖) ^ 2 := by
  unfold rotationError
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  calc
    _ ≤ ‖x.F.boost (triangle.pose X) v‖ + ‖v‖ := norm_sub_le _ _
    _ = 2 * ‖v‖ := by rw [LinearIsometryEquiv.norm_map, two_mul]

theorem rotationError_integrable (E : Envelopes) (j : ℕ) (v : x.H.E) :
    Integrable (fun X => ‖packet E j X‖ ^ 2 * rotationError x v X) := by
  have hD := density_integrable E j
  apply (hD.mul_const ((2 * ‖v‖) ^ 2)).mono'
    (hD.aestronglyMeasurable.mul (rotationError_measurable x v).aestronglyMeasurable)
  refine Eventually.of_forall fun X => ?_
  change ‖‖packet E j X‖ ^ 2 * rotationError x v X‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (show 0 ≤ rotationError x v X from sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (rotationError_le x v X) (sq_nonneg _)

/-- The polynomial exterior error bound uses only unitarity and the exact packet tail. -/
theorem rotationError_tail_le (E : Envelopes) (j m : ℕ) (v : x.H.E) {r : ℝ} (hr : 0 < r) :
    (∫ X in (Metric.ball centres r)ᶜ, ‖packet E j X‖ ^ 2 * rotationError x v X) ≤
      (2 * ‖v‖) ^ 2 * ((E.ξ / r) ^ m * momentBound E m) := by
  calc
    _ ≤ ∫ X in (Metric.ball centres r)ᶜ, ‖packet E j X‖ ^ 2 * (2 * ‖v‖) ^ 2 :=
      integral_mono (rotationError_integrable x E j v).integrableOn
        ((density_integrable E j).mul_const _).integrableOn
        (fun X => mul_le_mul_of_nonneg_left (rotationError_le x v X) (sq_nonneg _))
    _ ≤ _ := by
      rw [integral_mul_const, mul_comm]
      exact mul_le_mul_of_nonneg_left (tail_le E j m hr) (sq_nonneg _)

/-- Combined local and exterior bounds under the three reached-column graph premises. -/
theorem rotationError_integral_le (B : LocalBound) (E : Envelopes) (j m : ℕ)
    {v : x.H.E} {w : Axis → x.H.E}
    (hw : ∀ i, Graph (rotationSpectrum x i).operator v (w i)) :
    (∫ X, ‖packet E j X‖ ^ 2 * rotationError x v X) ≤
      (E.ξ ^ 2 * momentBound E 2) * (B.constant * ∑ i, ‖w i‖) ^ 2 +
        (2 * ‖v‖) ^ 2 * ((E.ξ / B.radius) ^ m * momentBound E m) := by
  let K := B.constant * ∑ i, ‖w i‖
  let F : Forty → ℝ := fun X => ‖packet E j X‖ ^ 2 * rotationError x v X
  let D : Forty → ℝ := fun X => ‖packet E j X‖ ^ 2 * ‖X - centres‖ ^ 2
  let U := Metric.ball centres B.radius
  have hU : MeasurableSet U := Metric.isOpen_ball.measurableSet
  have hF : Integrable F := rotationError_integrable x E j v
  have hD : Integrable D := (position_secondMoment E j).1
  have hlocal : (∫ X in U, F X) ≤ ∫ X in U, D X * K ^ 2 := by
    apply setIntegral_mono_on hF.integrableOn (hD.mul_const _).integrableOn hU
    intro X hX
    have h := pow_le_pow_left₀ (norm_nonneg _) (localRotation_le x B hX hw) 2
    rw [mul_pow] at h
    change ‖packet E j X‖ ^ 2 * rotationError x v X ≤
      (‖packet E j X‖ ^ 2 * ‖X - centres‖ ^ 2) * K ^ 2
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have hDball : (∫ X in U, D X) ≤ ∫ X, D X := by
    rw [← integral_add_compl hU hD]
    exact le_add_of_nonneg_right (integral_nonneg fun X => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [integral_mul_const] at hlocal
  rw [← integral_add_compl hU hF]
  exact add_le_add (hlocal.trans (mul_le_mul_of_nonneg_right
    (hDball.trans (position_secondMoment E j).2) (sq_nonneg _)))
    (rotationError_tail_le x E j m v B.radius_pos)

/-- Width, envelope, carrier, and the reached column may vary along the same filter. -/
theorem rotationError_tendsto_zero {ι : Type*} {l : Filter ι} (B : LocalBound) (m : ℕ)
    (E : ι → Envelopes) (j : ι → ℕ) (v : ι → x.H.E) (w : ι → Axis → x.H.E)
    (hw : ∀ n i, Graph (rotationSpectrum x i).operator (v n) (w n i))
    (hlocal : Tendsto (fun n => ((E n).ξ ^ 2 * momentBound (E n) 2) *
      (B.constant * ∑ i, ‖w n i‖) ^ 2) l (𝓝 0))
    (htail : Tendsto (fun n => (2 * ‖v n‖) ^ 2 * (((E n).ξ / B.radius) ^ m *
      momentBound (E n) m)) l (𝓝 0)) :
    Tendsto (fun n => ∫ X, ‖packet (E n) (j n) X‖ ^ 2 * rotationError x (v n) X) l (𝓝 0) := by
  refine squeeze_zero (fun n => integral_nonneg (fun X => ?_))
    (fun n => rotationError_integral_le x B (E n) (j n) m (hw n)) ?_
  · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · simpa only [add_zero] using hlocal.add htail

end QG.Scalar.Laboratory.LabTriangle.RotationPlanes
