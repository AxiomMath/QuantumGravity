import QG.Scalar.Fields.Peierls.WaitAffineCanonicalPotential
import QG.Scalar.Geometry.Spacetime.ADMScalarCurrent

/-! The shift contribution to the ADM metric variation on the initial slice. -/

noncomputable section

open Filter QG.ScalarModel
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open QG.Geometry (partialD_scale)
open QG.Scalar.Fields (hasDerivAt_d4_of_family)
open private parameter_slice_derivative from QG.Scalar.Fields.Peierls.WaitParameterDerivative
open private parameterRate_contDiffAt from QG.Scalar.Fields.Peierls.WaitAffineCanonicalPotential

set_option autoImplicit false

private theorem parameter_coordinate_rate {F : ℝ × Four → ℝ} {q : Four}
    (hF : ContDiffAt ℝ 2 F (0,q)) (i : Index) :
    HasDerivAt (fun s => d4 (fun p => F (s,p)) i q)
      (d4 (fun p => deriv (fun s => F (s,p)) 0) i q) 0 := by
  have hCut : Tendsto (fun p : Four => ((0 : ℝ), p)) (𝓝 q) (𝓝 ((0 : ℝ), q)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  apply hasDerivAt_d4_of_family hF _ i
  filter_upwards [hCut.eventually (hF.eventually (by simp))] with p hp
  exact (parameter_slice_derivative (hp.differentiableAt two_ne_zero)).differentiableAt.hasDerivAt

open QG.Scalar.Geometry.ADM in
theorem stationMomentum_advection {x : Space3}
    (H : ℝ → Four → Mat3) (V : ℝ → Axis → Function4)
    (hH : ∀ i j, ContDiffAt ℝ ∞ (fun z : ℝ × Four => H z.1 z.2 i j) (0,0,x))
    (hV : ∀ i, ContDiffAt ℝ ∞ (fun z : ℝ × Four => V z.1 i z.2) (0,0,x))
    (k : Function3) (W : Vector3)
    (hH₀ : ∀ y, H 0 (0,y) = k y • (1 : Mat3))
    (hV₀ : ∀ i y, V 0 i (0,y) = 0)
    (hW : ∀ i y, deriv (fun s => V s i (0,y)) 0 = W i y)
    (i j : Axis) :
    let q : Four := (0,x)
    HasDerivAt (fun s => (∑ l : Axis, V s l q * d4 (fun p => H s p i j) l.succ q) +
        shiftLower (H s) (V s) q j i + shiftLower (H s) (V s) q i j)
      ((∑ l : Axis, W l x * partialD k l x) * kr i j +
        k x * (partialD (W j) i x + partialD (W i) j x)) 0 := by
  intro q
  have hParam {F : ℝ × Four → ℝ} (hF : ContDiffAt ℝ ∞ F (0,q)) :
      DifferentiableAt ℝ (fun s => F (s,q)) 0 :=
    (parameter_slice_derivative (hF.differentiableAt (by simp))).differentiableAt
  have hSlice {F : ℝ × Four → ℝ} (hF : ContDiffAt ℝ ∞ F (0,q)) :
      DifferentiableAt ℝ (fun p => F (0,p)) q :=
    (hF.differentiableAt (by simp)).comp q
      ((differentiableAt_const (0 : ℝ)).prodMk differentiableAt_id)
  have hVDeriv (l : Axis) : HasDerivAt (fun s => V s l q) (W l x) 0 := by
    rw [← hW l x]
    exact (hParam (hV l)).hasDerivAt
  have hHSpace (a b l : Axis) :
      d4 (fun p => H 0 p a b) l.succ q = partialD k l x * kr a b := by
    rw [d4_space (hSlice (hH a b))]
    have hEntry : (fun y => H 0 (0,y) a b) = fun y => kr a b * k y := by
      funext y
      rw [hH₀ y]
      simp [Matrix.smul_apply, Matrix.one_apply, kr, mul_comm]
    rw [hEntry, partialD_scale, mul_comm]
  have hVSpace (a l : Axis) : d4 (V 0 l) a.succ q = 0 := by
    rw [d4_space (hSlice (hV l))]
    have hZero : (fun y => V 0 l (0,y)) = (0 : Function3) := funext (hV₀ l)
    rw [hZero]
    simp [partialD]
  have hVSpaceRate (a l : Axis) :
      HasDerivAt (fun s => d4 (V s l) a.succ q) (partialD (W l) a x) 0 := by
    have h := parameter_coordinate_rate ((hV l).of_le (by simp)) a.succ
    have hSmooth := (parameterRate_contDiffAt (hV l)).differentiableAt (by simp)
    rw [d4_space hSmooth, show (fun y => deriv (fun s => V s l (0,y)) 0) = W l from funext (hW l)] at h
    exact h
  have hTransport : HasDerivAt (fun s => ∑ l : Axis, V s l q * d4 (fun p => H s p i j) l.succ q)
      ((∑ l : Axis, W l x * partialD k l x) * kr i j) 0 := by
    rw [Finset.sum_mul]
    apply HasDerivAt.fun_sum
    intro l _
    have h := (hVDeriv l).fun_mul
      (parameter_coordinate_rate (q := q) ((hH i j).of_le (by simp)) l.succ)
    have hZero : V 0 l q = 0 := hV₀ l x
    simpa only [hZero, zero_mul, add_zero, hHSpace, mul_assoc] using h
  have hLower (a b : Axis) :
      HasDerivAt (fun s => shiftLower (H s) (V s) q a b) (k x * partialD (W a) b x) 0 := by
    have hEntry (l : Axis) :
        HasDerivAt (fun s => H s q a l * d4 (V s l) b.succ q)
          ((k x * (1 : Mat3) a l) * partialD (W l) b x) 0 := by
      have h := (hParam (hH a l)).hasDerivAt.fun_mul (hVSpaceRate b l)
      have hAt : H 0 q = k x • (1 : Mat3) := hH₀ x
      simpa only [hVSpace, mul_zero, zero_add, hAt, Matrix.smul_apply, smul_eq_mul] using h
    have hSum : (∑ l : Axis, (k x * (1 : Mat3) a l) * partialD (W l) b x) =
        k x * partialD (W a) b x := by
      simp [Matrix.one_apply, mul_ite, ite_mul]
    simpa only [shiftLower, hSum] using
      (HasDerivAt.fun_sum (u := (Finset.univ : Finset Axis)) fun l _ => hEntry l)
  simpa only [mul_add, add_assoc] using (hTransport.fun_add (hLower j i)).fun_add (hLower i j)

end QG.Scalar.Measurements.Stations
