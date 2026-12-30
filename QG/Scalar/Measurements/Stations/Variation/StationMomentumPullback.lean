import QG.Scalar.Measurements.NullFaces.Flux.StationProbeCurl
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Pullback of the two-dimensional curl used in the stationary momentum calculation. -/

noncomputable section

open Filter
open QG.ScalarModel.Null (QuotientPoint)
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The curl of the pulled-back momentum coefficients scales by the chart Jacobian. -/
theorem stationMomentum_pullback {a : QuotientPoint}
    (q : QuotientPoint → QuotientPoint) (hq : ContDiffAt ℝ 2 q a)
    (T R : QuotientPoint → ℝ) (hT : DifferentiableAt ℝ T (q a))
    (hR : DifferentiableAt ℝ R (q a))
    (k : QuotientPoint → QuotientPoint → ℝ)
    (hk : ∀ᶠ b in 𝓝 a, ∀ v, k v b =
      (fderiv ℝ q b v).1 * T (q b) + (fderiv ℝ q b v).2 * R (q b)) :
    let A := fderiv ℝ q a (1,0)
    let B := fderiv ℝ q a (0,1)
    deriv (fun s => k (1,0) (a.1,s)) a.2 - deriv (fun t => k (0,1) (t,a.2)) a.1 =
      (A.1 * B.2 - A.2 * B.1) * (fderiv ℝ T (q a) (0,1) - fderiv ℝ R (q a) (1,0)) := by
  intro A B
  let D := fderiv ℝ (fderiv ℝ q) a
  have hD : HasFDerivAt (fderiv ℝ q) D a :=
    (hq.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  have hq' := (hq.differentiableAt two_ne_zero).hasFDerivAt
  have hLine {p : ℝ → QuotientPoint} {t : ℝ} {v : QuotientPoint}
      (hp : HasDerivAt p v t) (hpa : p t = a) (u : QuotientPoint) :
      HasDerivAt (fun s => k u (p s))
        ((D v u).1 * T (q a) + (fderiv ℝ q a u).1 * fderiv ℝ T (q a) (fderiv ℝ q a v) +
          ((D v u).2 * R (q a) + (fderiv ℝ q a u).2 * fderiv ℝ R (q a) (fderiv ℝ q a v))) t := by
    have hj := (ContinuousLinearMap.apply ℝ QuotientPoint u).hasFDerivAt.comp a hD
    have hj₁ : HasDerivAt (fun s => (fderiv ℝ q (p s) u).1) (D v u).1 t :=
      hj.fst.comp_hasDerivAt_of_eq t hp hpa.symm
    have hj₂ : HasDerivAt (fun s => (fderiv ℝ q (p s) u).2) (D v u).2 t :=
      hj.snd.comp_hasDerivAt_of_eq t hp hpa.symm
    have ht : HasDerivAt (fun s => T (q (p s))) (fderiv ℝ T (q a) (fderiv ℝ q a v)) t :=
      (hT.hasFDerivAt.comp a hq').comp_hasDerivAt_of_eq t hp hpa.symm
    have hr : HasDerivAt (fun s => R (q (p s))) (fderiv ℝ R (q a) (fderiv ℝ q a v)) t :=
      (hR.hasFDerivAt.comp a hq').comp_hasDerivAt_of_eq t hp hpa.symm
    have hpNear : Tendsto p (𝓝 t) (𝓝 a) := by
      rw [← hpa]
      exact hp.continuousAt
    have hPullback := ((hj₁.fun_mul ht).fun_add (hj₂.fun_mul hr)).congr_of_eventuallyEq
      (f₁ := fun s => k u (p s)) (by
        filter_upwards [hpNear.eventually hk] with s hs
        exact hs u)
    simpa only [hpa] using hPullback
  have hRadial := hLine ((hasDerivAt_const a.2 a.1).prodMk (hasDerivAt_id' a.2)) rfl (1,0)
  have hTime := hLine ((hasDerivAt_id' a.1).prodMk (hasDerivAt_const a.1 a.2)) rfl (0,1)
  have hSymm : D (0,1) (1,0) = D (1,0) (0,1) :=
    (hq.isSymmSndFDerivAt (by simp)).eq (0,1) (1,0)
  rw [hRadial.deriv, hTime.deriv, hSymm]
  change
    (D (1,0) (0,1)).1 * T (q a) + A.1 * fderiv ℝ T (q a) B +
        ((D (1,0) (0,1)).2 * R (q a) + A.2 * fderiv ℝ R (q a) B) -
      ((D (1,0) (0,1)).1 * T (q a) + B.1 * fderiv ℝ T (q a) A +
        ((D (1,0) (0,1)).2 * R (q a) + B.2 * fderiv ℝ R (q a) A)) = _
  have hCoords (L : QuotientPoint →L[ℝ] ℝ) (w : QuotientPoint) :
      L w = w.1 * L (1,0) + w.2 * L (0,1) := by
    calc
      L w = L (w.1 • ((1,0) : QuotientPoint) + w.2 • ((0,1) : QuotientPoint)) := by
        congr 1
        ext <;> simp
      _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hCoords (fderiv ℝ T (q a)) A, hCoords (fderiv ℝ T (q a)) B,
    hCoords (fderiv ℝ R (q a)) A, hCoords (fderiv ℝ R (q a)) B]
  ring

end QG.Scalar.Measurements.Stations
