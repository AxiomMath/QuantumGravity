import QG.Scalar.Geometry.Spacetime.ADMCodazzi

/-! The spatial Ricci tensor in the frame whose time vector is the lapse times
the unit normal. -/

noncomputable section
open Filter QG.ScalarModel Matrix
open scoped Classical Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.ADM

def sliceLapseHessian (h : Four → Mat3) (N : Function4) (x : Four) (i j : Axis) : ℝ :=
  d4 (d4 N i.succ) j.succ x - ∑ a, sliceConnection h x a j i * d4 N a.succ x

private theorem lapse_mul_quotient_germ {N : Function4} {f : Function4} {x : Four}
    (hN : ∀ᶠ p in 𝓝 x, N p ≠ 0) :
    (fun p => N p * (f p / N p)) =ᶠ[𝓝 x] f :=
  hN.mono fun p hp => by field_simp

namespace RegularADM

variable {h : Four → Mat3} {N : Function4} {V : Axis → Function4} {x : Four}
  (H : RegularADM h N V x)
include H

theorem frameCurvature_normal_spatial (i j : Axis) :
    N x * frameCurvature (admMetric h N V) (admFrame V) 0 j.succ x 0 i.succ =
      normalD V (fun p => secondForm h N V p j i) x - sliceLapseHessian h N x i j -
        ∑ a, (secondForm h N V x j a *
          (mixedLapseCurvature h V x a i + d4 (V a) i.succ x) +
          d4 (V a) j.succ x * secondForm h N V x a i) := by
  let K := secondForm h N V
  let L := mixedLapseCurvature h V
  have hNe : ∀ᶠ p in 𝓝 x, N p ≠ 0 := H.positive.mono fun _ hp => hp.2.ne'
  have hn : N x ≠ 0 := hNe.self_of_nhds
  have hN := H.lapse.differentiableAt two_ne_zero
  have hdiv (f : Function4) (hf : DifferentiableAt ℝ f x) (a : Index) :
      N x * d4 (fun p => f p / N p) a x =
        d4 f a x - d4 N a x * (f x / N x) := by
    have he : (fun p => N p * (f p / N p)) =ᶠ[𝓝 x] f :=
      lapse_mul_quotient_germ hNe
    have hd := congrArg (fun M : Four →L[ℝ] ℝ => M (unit4 a)) he.fderiv_eq
    change d4 (fun p => N p * (f p / N p)) a x = d4 f a x at hd
    have hfd : DifferentiableAt ℝ (fun p => f p / N p) x := by
      rw [show (fun p => _ / N p) = _ * N⁻¹ from funext fun _ => div_eq_mul_inv _ _]
      exact hf.mul (hN.inv hn)
    rw [Gauge.d4_mul hN hfd] at hd
    linarith only [hd]
  have hquot (a b : Axis) : (fun p => lapseCurvature h V p a b / (N p)^2) =ᶠ[𝓝 x]
      fun p => K p a b / N p :=
    EventuallyEq.of_eq (funext fun p => by simp only [K, secondForm, div_div, pow_two])
  have hnormal (a b : Axis) :
      N x * normalD V (fun p => lapseCurvature h V p a b / (N p)^2) x =
        normalD V (fun p => K p a b) x - normalD V N x * (K x a b / N x) := by
    have hf := (H.secondForm_smooth a b).differentiableAt one_ne_zero
    have he : (fun p => N p * (K p a b / N p)) =ᶠ[𝓝 x] fun p => K p a b :=
      lapse_mul_quotient_germ hNe
    have heD (u w : Function4) (he : u =ᶠ[𝓝 x] w) : normalD V u x = normalD V w x := by
      have hd : fderiv ℝ u x = fderiv ℝ w x := he.fderiv_eq
      unfold normalD d4
      rw [hd]
    have hP := heD _ _ he
    have hfd : DifferentiableAt ℝ (fun p => K p a b / N p) x := by
      rw [show (fun p => _ / N p) = _ * N⁻¹ from funext fun _ => div_eq_mul_inv _ _]
      exact hf.mul (hN.inv hn)
    rw [normalD_mul hN hfd] at hP
    rw [heD _ _ (hquot a b)]
    linarith only [hP]
  rw [frameCurvature_adm (x := x) H.connection_germ, admFrame_bracket_normal_spatial]
  simp only [frameD_zero, frameD_spatial, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_succ (n := 3)]
  simp only [admConnection, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
  change N x * (normalD V (fun p => lapseCurvature h V p j i / (N p)^2) x -
    d4 (fun p => d4 N i.succ p / N p) j.succ x +
    (normalD V N x / N x * (lapseCurvature h V x j i / (N x)^2) +
      ∑ a, (d4 N a.succ x / N x) * sliceConnection h x a j i -
      (d4 N j.succ x / N x * (d4 N i.succ x / N x) +
        ∑ a, (lapseCurvature h V x j a / (N x)^2) * (L x a i + d4 (V a) i.succ x))) -
    ∑ a, d4 (V a) j.succ x * (lapseCurvature h V x a i / (N x)^2)) = _
  simp only [mul_add, mul_sub, Finset.mul_sum]
  rw [hnormal, hdiv (d4 N i.succ) ((d4_smooth_at H.lapse _).differentiableAt one_ne_zero)]
  have hcancel (a b : Axis) :
      N x * (lapseCurvature h V x a b / (N x)^2) = K x a b := by
    change _ = lapseCurvature h V x a b / N x
    field_simp
  have hgrad (a : Axis) :
      N x * (d4 N a.succ x / N x * sliceConnection h x a j i) =
        sliceConnection h x a j i * d4 N a.succ x := by field_simp
  have hk (a : Axis) (u : ℝ) :
      N x * (lapseCurvature h V x j a / (N x)^2 * u) = K x j a * u := by
    rw [← mul_assoc, hcancel]
  have hs (a : Axis) :
      N x * (d4 (V a) j.succ x * (lapseCurvature h V x a i / (N x)^2)) =
        d4 (V a) j.succ x * K x a i := by rw [mul_left_comm, hcancel]
  simp only [sliceLapseHessian, hgrad, hk, hs, Finset.sum_add_distrib,
    (hquot j i).eq_of_nhds, K, L]
  field_simp
  ring

omit H in
theorem ricci_spatial {t : ℝ} {r : Space3} (H : RegularADM h N V (t, r)) (i j : Axis) :
    let p := (t, r)
    let K := secondForm h N V
    let L := mixedLapseCurvature h V
    N p * ScalarModel.ricci (admMetric h N V) p i.succ j.succ =
      N p * ricci3 (fun y => h (t, y)) r i j + normalD V (fun q => K q j i) p -
        sliceLapseHessian h N p i j +
        ∑ a, (L p a a * K p j i - (L p a j + d4 (V a) j.succ p) * K p a i -
          K p j a * (L p a i + d4 (V a) i.succ p)) := by
  dsimp only
  let p : Four := (t, r)
  let K := secondForm h N V
  let L := mixedLapseCurvature h V
  have hn : N p ≠ 0 := H.positive.self_of_nhds.2.ne'
  have hs (a : Axis) := frameCurvature_gauss (x := p) H.connection_germ a i a j
  have hg (a : Axis) :
      N p * ((L p a a * lapseCurvature h V p j i -
        L p a j * lapseCurvature h V p a i) / (N p)^2) =
          L p a a * K p j i - L p a j * K p a i := by
    unfold K secondForm
    field_simp
  have hcol (a : Index) (b : Axis) :
      admFrame V p a b.succ = (Pi.single b.succ 1 : Form4) a := by
    refine Fin.cases ?_ (fun k => ?_) a
    · simp [admFrame, shiftFrame, eq_comm (a := (0 : Index)),
        Fin.succ_ne_zero]
    · change (1 : Mat3) k b = (Pi.single b.succ 1 : Form4) k.succ
      simp [Matrix.one_apply, Pi.single_apply]
  have hproj (A : Tensor) :
      ((admFrame V p)ᵀ * A * admFrame V p) i.succ j.succ = A i.succ j.succ := by
    simp [Matrix.mul_apply, Matrix.transpose_apply, hcol, Pi.single_apply, ite_mul, mul_ite]
  have hsum :
      N p * (∑ a : Axis, frameCurvature (admMetric h N V) (admFrame V) a.succ j.succ p a.succ i.succ) =
        N p * ricci3 (fun y => h (t, y)) r i j +
          ∑ a : Axis, (L p a a * K p j i - L p a j * K p a i) := by
    rw [Finset.mul_sum]
    simp only [hs, mul_add, Finset.sum_add_distrib]
    rw [← Finset.mul_sum]
    rw [show (∑ a : Axis, sliceCurvature h p a i a j) = _ from H.sliceRicci i j]
    congr 1
    exact Finset.sum_congr rfl fun a _ => hg a
  change N p * _ = N p * ricci3 (fun y => h (t, y)) r i j +
    normalD V (fun q => K q j i) p - sliceLapseHessian h N p i j +
      ∑ a, (L p a a * K p j i - (L p a j + d4 (V a) j.succ p) * K p a i -
        K p j a * (L p a i + d4 (V a) i.succ p))
  rw [← hproj (ScalarModel.ricci (admMetric h N V) p), H.ricci, Fin.sum_univ_succ (n := 3), mul_add,
    hsum, H.frameCurvature_normal_spatial]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, add_mul, mul_add]
  ring

end RegularADM
end QG.Scalar.Geometry.ADM
