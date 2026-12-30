import QG.Geometry.Constraints.FrameRoot
import QG.Geometry.Constraints.Inversion
import QG.Scalar.Geometry.Dirichlet.Coefficients
import QG.Scalar.Geometry.Dirichlet.FieldInput
import QG.Scalar.Geometry.Dirichlet.ScalarCalculus

/-! Analytic square-root entries for the strong stationary metric near flat data. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open QG.ScalarModel QG.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

private abbrev FrameCorrection := Axis → Axis → ScalarCompletion 2

private def correctionSquare (B : FrameCorrection) : FrameCorrection :=
  fun i j => ∑ k : Axis, scalarMul (B i k) (B k j)

private def correctionEntry (i j : Axis) : FrameCorrection →L[ℝ] ScalarCompletion 2 :=
  ContinuousLinearMap.proj j ∘L ContinuousLinearMap.proj i

private theorem correctionSquareTerm (i j k : Axis) :
    AnalyticAt ℝ (fun B : FrameCorrection => scalarMul (B i k) (B k j)) 0 ∧
      HasFDerivAt (fun B : FrameCorrection => scalarMul (B i k) (B k j))
        (0 : FrameCorrection →L[ℝ] ScalarCompletion 2) 0 := by
  let D : FrameCorrection →L[ℝ] ScalarCompletion 2 × ScalarCompletion 2 :=
    (correctionEntry i k).prod (correctionEntry k j)
  have hd : HasFDerivAt (fun xy : ScalarCompletion 2 × ScalarCompletion 2 => scalarMul xy.1 xy.2)
      (0 : ScalarCompletion 2 × ScalarCompletion 2 →L[ℝ] ScalarCompletion 2) (D (0 : FrameCorrection)) := by
    rw [D.map_zero]
    exact bilinear_deriv_at_zero scalarMul
  refine ⟨(scalarMul.analyticAt_bilinear (D 0)).comp (D.analyticAt (0 : FrameCorrection)), ?_⟩
  have h := hd.comp (0 : FrameCorrection) D.hasFDerivAt
  rw [ContinuousLinearMap.zero_comp] at h
  exact h

private theorem correctionSquare_analytic : AnalyticAt ℝ correctionSquare 0 := by
  apply AnalyticAt.pi
  intro i
  apply AnalyticAt.pi
  intro j
  exact Finset.analyticAt_fun_sum _ fun k _ => (correctionSquareTerm i j k).1

private theorem correctionSquare_deriv :
    HasFDerivAt correctionSquare (0 : FrameCorrection →L[ℝ] FrameCorrection) 0 := by
  apply hasFDerivAt_pi'' (𝕜 := ℝ) (ι := Axis) (F' := fun _ => Axis → ScalarCompletion 2)
  intro i
  rw [ContinuousLinearMap.comp_zero]
  apply hasFDerivAt_pi'' (𝕜 := ℝ) (ι := Axis) (F' := fun _ => ScalarCompletion 2)
  intro j
  rw [ContinuousLinearMap.comp_zero]
  have h := HasFDerivAt.fun_sum (u := (Finset.univ : Finset Axis))
    (fun k _ => (correctionSquareTerm i j k).2)
  rw [Finset.sum_const_zero] at h
  exact h

private def correctionValue (B : FrameCorrection) (x : Space3) : Mat3 :=
  Matrix.of fun i j => scalarValue x (B i j)

/-- The pointwise matrix square root has analytic strong correction entries near zero. -/
theorem cone_frame (c : Constants) :
    ∃ F : FieldInput → Metric3, (∀ i j, Coefficient (fun p x => F p x i j)) ∧
      (∀ x, F 0 x = 1) ∧ ∀ᶠ p in 𝓝 (0 : FieldInput),
        ∀ x, F p x * F p x = (fieldValues c p x).metric := by
  let P : FrameCorrection → FrameCorrection := fun B => B + (1 / 2 : ℝ) • correctionSquare B
  have hSquare0 : correctionSquare 0 = 0 := by
    funext i j
    simp [correctionSquare]
  have hP0 : P 0 = 0 := by simp [P, hSquare0]
  have hP : AnalyticAt ℝ P 0 :=
    analyticAt_id.add (correctionSquare_analytic.const_smul (c := (1 / 2 : ℝ)))
  have hHalf : HasFDerivAt (fun B : FrameCorrection => (1 / 2 : ℝ) • correctionSquare B)
      (0 : FrameCorrection →L[ℝ] FrameCorrection) 0 := by
    let half : FrameCorrection →L[ℝ] FrameCorrection :=
      (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ FrameCorrection
    have h := half.hasFDerivAt.comp (0 : FrameCorrection) correctionSquare_deriv
    rw [ContinuousLinearMap.comp_zero] at h
    exact h
  have hd : HasFDerivAt P (ContinuousLinearMap.id ℝ FrameCorrection) 0 := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) (0 : FrameCorrection)).fun_add hHalf
    rw [add_zero] at h
    exact h
  obtain ⟨H, hH, hH0, _, _, hRight⟩ := analytic_inverse
    (U := FrameCorrection) (V := FrameCorrection) (A := ContinuousLinearEquiv.refl ℝ FrameCorrection)
    hP hd
  rw [hP0] at hH hH0 hRight
  let G : FieldInput →L[ℝ] FrameCorrection := .pi fun i => .pi fun j => metricInput c i j
  let L : FieldInput →L[ℝ] FrameCorrection := (1 / 2 : ℝ) • G
  let R (p : FieldInput) : FrameCorrection := H (L p)
  have hR0 : R 0 = 0 := by
    change H (L 0) = 0
    rw [L.map_zero, hH0]
  have hR : AnalyticAt ℝ R 0 := hH.comp_of_eq (L.analyticAt (0 : FieldInput)) L.map_zero
  refine ⟨fun p x => 1 + correctionValue (R p) x, ?_, ?_, ?_⟩
  · intro i j
    have hEntry : AnalyticAt ℝ (fun p => R p i j) 0 :=
      ((correctionEntry i j).analyticAt (R 0)).comp hR
    have hEntry0 : R 0 i j = 0 := by rw [hR0]; rfl
    exact (Coefficient.const ((1 : Mat3) i j)).add (Coefficient.potential hEntry hEntry0)
  · intro x
    have hValue0 : correctionValue 0 x = 0 := by
      ext i j
      simp [correctionValue]
    change 1 + correctionValue (R 0) x = 1
    rw [hR0, hValue0, add_zero]
  · have hL : Tendsto L (𝓝 (0 : FieldInput)) (𝓝 (0 : FrameCorrection)) := by
      simpa only [L.map_zero] using L.continuous.tendsto (0 : FieldInput)
    filter_upwards [hL.eventually hRight] with p hp x
    change R p + (1 / 2 : ℝ) • correctionSquare (R p) = (1 / 2 : ℝ) • G p at hp
    have hQuad : (2 : ℝ) • R p + correctionSquare (R p) = G p := by
      simpa only [smul_add, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] using
        congrArg (fun B : FrameCorrection => (2 : ℝ) • B) hp
    have hValue : (2 : ℝ) • correctionValue (R p) x +
        correctionValue (R p) x * correctionValue (R p) x = correctionValue (G p) x := by
      ext i j
      have hx := congrArg (fun B : FrameCorrection => scalarValue x (B i j)) hQuad
      change scalarValue x ((2 : ℝ) • R p i j + ∑ k : Axis, scalarMul (R p i k) (R p k j)) =
        scalarValue x (G p i j) at hx
      have hMul (u v : ScalarCompletion 2) : scalarValue x (scalarMul u v) =
          scalarValue x u * scalarValue x v := scalarMul_apply u v x
      rw [map_add, map_smul, map_sum] at hx
      simp only [hMul] at hx
      exact hx
    have hMetric : 1 + correctionValue (G p) x = (fieldValues c p x).metric := by
      ext i j
      change (1 : Mat3) i j + scalarValue x (metricInput c i j p) =
        kr i j + scalarValue x (metricInput c i j p)
      rw [Matrix.one_apply, kr]
    calc
      _ = 1 + ((2 : ℝ) • correctionValue (R p) x +
          correctionValue (R p) x * correctionValue (R p) x) := by
        simp only [add_mul, mul_add, one_mul, mul_one, two_smul]
        ac_rfl
      _ = _ := (congrArg (fun M : Mat3 => 1 + M) hValue).trans hMetric

end QG.Scalar.Dynamics.Radiation
