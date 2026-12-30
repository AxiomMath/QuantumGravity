import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierLongitudinal

/-! Signed pointwise estimates for the two real longitudinal rows. -/

noncomputable section
open Set MeasureTheory
open scoped Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- A signed characteristic gives the initial row plus the time integral
of a common majorant for the source and the moving eigenrow. The input
derivatives are relative to the closed characteristic interval. -/
theorem abs_reducedLongitudinalRow_along_le (positive : Bool)
    (z : ℝ → ReducedComponent → ℝ) (v g dv dg R β' D : ℝ → ℝ) (t : ℝ)
    (hb : ∀ s ∈ uIcc 0 t, 0 ≤ reducedLongitudinalGradientCoeff (z s))
    (hβ : ∀ s ∈ uIcc 0 t, HasDerivWithinAt (fun τ =>
      reducedLongitudinalEigenvalue positive (z τ) - reducedLongitudinalVelocityCoeff (z τ))
      (β' s) (uIcc 0 t) s)
    (hv : ∀ s ∈ uIcc 0 t, HasDerivWithinAt v ((reducedLongitudinalVelocityCoeff (z s) -
      reducedLongitudinalEigenvalue positive (z s)) * dv s +
      reducedLongitudinalGradientCoeff (z s) * dg s + R s) (uIcc 0 t) s)
    (hg : ∀ s ∈ uIcc 0 t,
      HasDerivWithinAt g (dv s - reducedLongitudinalEigenvalue positive (z s) * dg s) (uIcc 0 t) s)
    (hs : IntervalIntegrable (fun s => R s + β' s * g s) volume 0 t)
    (hD : IntervalIntegrable D volume 0 t)
    (hbound : ∀ s ∈ uIcc 0 t, |R s + β' s * g s| ≤ D s) :
    |reducedLongitudinalRow positive (z t) (v t) (g t)| ≤
      |reducedLongitudinalRow positive (z 0) (v 0) (g 0)| + ∫ s in Ι 0 t, D s := by
  let F (s : ℝ) := reducedLongitudinalRow positive (z s) (v s) (g s)
  let A (s : ℝ) := R s + β' s * g s
  have hc : ContinuousOn F (uIcc 0 t) := by
    change ContinuousOn (fun s => v s + (reducedLongitudinalEigenvalue positive (z s) -
      reducedLongitudinalVelocityCoeff (z s)) * g s) (uIcc 0 t)
    intro s hs
    exact (hv s hs).continuousWithinAt.add ((hβ s hs).continuousWithinAt.mul
      (hg s hs).continuousWithinAt)
  have hderiv (s : ℝ) (h : s ∈ Ioo (min 0 t) (max 0 t)) : HasDerivAt F (A s) s := by
    have hi : s ∈ uIcc 0 t := ⟨h.1.le, h.2.le⟩
    have hn : uIcc 0 t ∈ 𝓝 s := Icc_mem_nhds h.1 h.2
    exact hasDerivAt_reducedLongitudinalRow_along positive z v g s _ _ _ _
      (hb s hi) ((hβ s hi).hasDerivAt hn) ((hv s hi).hasDerivAt hn) ((hg s hi).hasDerivAt hn)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right hc
    (fun s hs => (hderiv s hs).hasDerivWithinAt) hs
  have hstep : F t = F 0 + ∫ s in 0..t, A s := by linarith only [hFTC]
  have hmono : (∫ s in Ι 0 t, ‖A s‖) ≤ ∫ s in Ι 0 t, D s := by
    exact integral_mono_ae (intervalIntegrable_iff.mp hs.norm) (intervalIntegrable_iff.mp hD)
      ((ae_restrict_iff' measurableSet_uIoc).mpr (.of_forall fun s hs =>
        by simpa only [Real.norm_eq_abs] using hbound s (uIoc_subset_uIcc hs)))
  change |F t| ≤ |F 0| + ∫ s in Ι 0 t, D s
  rw [hstep]
  apply (abs_add_le _ _).trans
  refine add_le_add le_rfl ?_
  rw [← Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans hmono

/-- A common bound for the two transported rows controls both physical
columns with a constant determined by the local eigenrow bound. -/
theorem abs_reducedLongitudinal_columns_le (z : ReducedComponent → ℝ) (v g B K : ℝ)
    (hb : (1 / 2 : ℝ) ≤ reducedLongitudinalGradientCoeff z) (hK : 0 ≤ K)
    (hcoeff : |reducedLongitudinalEigenvalue true z - reducedLongitudinalVelocityCoeff z| ≤ K)
    (hrows : ∀ positive, |reducedLongitudinalRow positive z v g| ≤ B) :
    |v| ≤ (1+2*K)*B ∧ |g| ≤ 2*B := by
  have hg : |g| ≤ 2*B := (reducedLongitudinalGradient_le_rows z hb v g).trans
    ((add_le_add (hrows true) (hrows false)).trans_eq (by ring))
  refine ⟨?_, hg⟩
  let L := reducedLongitudinalEigenvalue true z - reducedLongitudinalVelocityCoeff z
  have hv : v = reducedLongitudinalRow true z v g - L*g := by simp [reducedLongitudinalRow, L]
  calc
    |v| = |reducedLongitudinalRow true z v g - L * g| := congrArg abs hv
    _ ≤ |reducedLongitudinalRow true z v g| + |L| * |g| := by
      rw [← abs_mul]
      exact abs_sub _ _
    _ ≤ B + K*(2*B) :=
      add_le_add (hrows true) (mul_le_mul hcoeff hg (abs_nonneg _) hK)
    _ = (1+2*K)*B := by ring

end QG.Scalar.Geometry.AuxiliaryPrice
