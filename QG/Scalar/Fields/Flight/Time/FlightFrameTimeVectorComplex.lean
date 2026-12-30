import QG.Scalar.Fields.Flight.Time.FlightFrameTimeVector

/-! Complexification of the pointwise temporal and radial metric terms. -/

noncomputable section

namespace QG.Scalar.Fields

open QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory

set_option autoImplicit false

theorem flight_frame_time_vector_complex (h g : Metric4) (p : QuotientPoint) (a b d : ℝ)
    (j : Axis) (x : Space3)
    (hh : ∀ i : Index, DifferentiableAt ℝ (fun z => h z i j.succ) (p.1,p.2 • x))
    (hg : ∀ i : Index, DifferentiableAt ℝ (fun z => g z i j.succ) (p.1,p.2 • x)) :
    let y := (p.1,p.2 • x)
    let H := fun (i : Index) z => (h z i j.succ : ℂ) + Complex.I * (g z i j.succ : ℂ)
    (flightFrameTimeVector h p a b d j x : ℂ) +
        Complex.I * (flightFrameTimeVector g p a b d j x : ℂ) =
      a * H 0 y - b * (∑ i : Axis, (x i : ℂ) * H i.succ y) +
        d * ((∑ i : Axis, (x i : ℂ) * fderiv ℝ (H i.succ) y (1,0)) -
          fderiv ℝ (fun r => H 0 (p.1,r)) y.2 x) := by
  intro y H
  have hH (i : Index) : HasFDerivAt (H i)
      ((Complex.ofRealCLM ∘L fderiv ℝ (fun z => h z i j.succ) y) +
        Complex.I • (Complex.ofRealCLM ∘L fderiv ℝ (fun z => g z i j.succ) y)) y :=
    (Complex.ofRealCLM.hasFDerivAt.comp y (hh i).hasFDerivAt).add
      ((Complex.ofRealCLM.hasFDerivAt.comp y (hg i).hasFDerivAt).const_mul Complex.I)
  have hDeriv (i : Index) (v : Four) :
      fderiv ℝ (H i) y v =
        (fderiv ℝ (fun z => h z i j.succ) y v : ℂ) +
          Complex.I * (fderiv ℝ (fun z => g z i j.succ) y v : ℂ) := by
    rw [(hH i).fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply,
      Complex.ofRealCLM_apply, smul_eq_mul]
  have hMixed : fderiv ℝ (fun r => H 0 (p.1,r)) y.2 x =
      (fderiv ℝ (fun z => h z 0 j.succ) y (0,x) : ℂ) +
        Complex.I * (fderiv ℝ (fun z => g z 0 j.succ) y (0,x) : ℂ) := by
    have hSlice : HasFDerivAt (fun r => H 0 (p.1,r))
        (fderiv ℝ (H 0) y ∘L ContinuousLinearMap.inr ℝ ℝ Space3) y.2 :=
      (hH 0).differentiableAt.hasFDerivAt.comp y.2
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 y.2)
    calc
      _ = fderiv ℝ (H 0) y (0,x) := by
        rw [hSlice.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
      _ = _ := hDeriv 0 (0,x)
  have hSum (f g : Axis → ℂ) :
      (∑ i : Axis, (x i : ℂ) * (f i + Complex.I * g i)) =
        (∑ i : Axis, f i * (x i : ℂ)) + Complex.I * ∑ i : Axis, g i * (x i : ℂ) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
  rw [hMixed]
  simp only [hDeriv]
  dsimp only [H]
  rw [hSum, hSum]
  simp only [flightFrameTimeVector, y]
  push_cast
  ring

end QG.Scalar.Fields
