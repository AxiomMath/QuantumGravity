import QG.Geometry.Constraints.Boundary
import QG.Scalar.Fields.Peierls.WaitCanonicalBoundary
import QG.Scalar.Geometry.Spacetime.ShiftBracket

/-! The compact momentum row from canonical orthogonality at the conformal slice. -/

noncomputable section

open MeasureTheory QG.ScalarModel

namespace QG.Scalar.Measurements.Stations

open private generator_shift from QG.Scalar.Geometry.Spacetime.ShiftBracket

set_option autoImplicit false

open QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Fields in
theorem stationMomentum_generator {c : Constants} {z : QG.Geometry.Fields} {p : Potentials}
    (k : Function3) (hk : ContDiff ℝ 1 k)
    (hG : z.metric c p = fun x => k x • (1 : Mat3))
    (hP : z.momentum c p = 0) (hφ : z.phi = 0) (hπ : ContDiff ℝ 1 z.pi)
    (U : Space3 → Direction) (hU : ∀ x, (U x).momentum.IsSymm ∧ (U x).momentum.trace = 0)
    (hM : ∀ i j, Continuous (fun x => (U x).momentum i j))
    (hS : ContDiff ℝ 1 (fun x => (U x).phi))
    (hGauge : ∀ V : Vector3, (∀ j, ContDiff ℝ 2 (V j)) → (∀ j, HasCompactSupport (V j)) →
      fullCanonicalForm (generator c z p 0 V) U = 0)
    (i : Axis) (f : Test) (hf : HasCompactSupport ⇑f) :
    (∫ x : Space3, ∑ j, partialD f j x * (k x * (U x).momentum i j)) =
      -(∫ x : Space3, partialD (fun y => (U y).phi) i x * (z.pi x * f x)) / 2 := by
  let V (j : Axis) : Function3 := if j = i then f else 0
  let P (x : Space3) := (U x).momentum
  let S (x : Space3) := (U x).phi
  let F (x : Space3) := z.pi x * f x
  let A (x : Space3) := ∑ j, partialD f j x * (k x * P x i j)
  have hV (j : Axis) : ContDiff ℝ 2 (V j) := by
    by_cases h : j = i
    · simp only [V, h, ite_true]
      exact f.smooth 2
    · simp only [V, h, ite_false]
      exact contDiff_const
  have hVK (j : Axis) : HasCompactSupport (V j) := by
    by_cases h : j = i
    · simpa only [V, h, ite_true] using hf
    · simpa only [V, h, ite_false] using (HasCompactSupport.zero : HasCompactSupport (0 : Function3))
  have hVD (j l : Axis) (x : Space3) :
      partialD (V j) l x = if j = i then partialD f l x else 0 := by
    by_cases h : j = i <;> simp [V, h]
  have hSymm (x : Space3) : (z.metric c p x).IsSymm := by
    rw [hG]
    simp [Matrix.IsSymm, Matrix.transpose_smul]
  have hEntry (l a b : Axis) (x : Space3) :
      entryD (z.metric c p) l a b x = (1 : Mat3) a b * partialD k l x := by
    rw [hG, entryD, show (fun y => (k y • (1 : Mat3)) a b) =
      (fun y => (1 : Mat3) a b * k y) by simp [Matrix.smul_apply, mul_comm], partialD_scale]
  have hTrace (l : Axis) (x : Space3) :
      (∑ a, ∑ b, P x a b * entryD (z.metric c p) l a b x) = 0 := by
    have hDiag : (∑ a, ∑ b, P x a b * (1 : Mat3) a b) = (P x).trace := by
      simp [Matrix.one_apply, mul_ite, Matrix.trace]
    simp_rw [hEntry, ← mul_assoc, ← Finset.sum_mul]
    rw [hDiag, (hU x).2, zero_mul]
  have hVector (a b : Axis) (x : Space3) :
      momentumVector (z.metric c p) P a b x = k x * P x a b := by
    simp [momentumVector, hG, Matrix.smul_apply, Matrix.one_apply, ite_mul]
  have hStretch (x : Space3) : stretch (z.metric c p) P V x = A x := by
    calc
      _ = ∑ a : Axis, if a = i then A x else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : a = i
        · subst a
          simp [hVector, hVD, A, mul_comm]
        · simp [hVD, ha]
      _ = _ := by simp
  have hMetric (x : Space3) : dot3 (metricLie (z.metric c p) V x) (P x) = 2 * A x := by
    rw [metricLie_pair (hSymm x) (hU x).1, hStretch]
    simp [hTrace]
  have hTransport (j : Axis) :
      transport V z.pi j = if j = i then F else 0 := by
    by_cases h : j = i <;> ext x <;> simp [transport, V, h, F, mul_comm]
  have hDiv (x : Space3) : divergence (transport V z.pi) x = partialD F i x := by
    calc
      _ = ∑ j : Axis, if j = i then partialD F i x else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j = i
        · subst j
          simp [hTransport]
        · simp [hTransport, h]
      _ = _ := by simp
  have hPair (x : Space3) :
      pairing (generator c z p 0 V x) (U x) = 2 * A x - partialD F i x * S x := by
    have hZero : momentumLie (z.momentum c p) V x = 0 := by
      rw [hP]
      ext a b
      simp [momentumLie, entryD, partialD]
    rw [generator_shift, pairing]
    change dot3 (metricLie (z.metric c p) V x) (P x) -
        dot3 (momentumLie (z.momentum c p) V x) (U x).metric +
        shiftAct V z.phi x * (U x).pi - divergence (transport V z.pi) x * S x = _
    rw [hMetric, hZero, hDiv, hφ]
    simp [dot3, shiftAct]
  have hA : Integrable A :=
    integrable_finsetSum _ fun j _ => Continuous.integrable_of_hasCompactSupport
      ((partialD_continuous (f.smooth 1) j).mul (hk.continuous.mul (hM i j)))
      (hf.fderiv_apply ℝ (axis j)).mul_right
  have hF : ContDiff ℝ 1 F := hπ.mul (f.smooth 1)
  have hFK : HasCompactSupport F := hf.mul_left
  have hLeft : Integrable (fun x => partialD S i x * F x) :=
    ((partialD_continuous hS i).mul hF.continuous).integrable_of_hasCompactSupport hFK.mul_left
  have hRight : Integrable (fun x => partialD F i x * S x) :=
    ((partialD_continuous hF i).mul hS.continuous).integrable_of_hasCompactSupport
      (hFK.fderiv_apply ℝ (axis i)).mul_right
  have hIBP : (∫ x, partialD F i x * S x) = -(∫ x, partialD S i x * F x) := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := S) (g := F)
      (v := axis i) hLeft
      (by simpa only [partialD, mul_comm] using hRight)
      ((hS.continuous.mul hF.continuous).integrable_of_hasCompactSupport hFK.mul_left)
      (fun x _ => hS.differentiable one_ne_zero x)
      (fun x _ => hF.differentiable one_ne_zero x)
    simpa only [partialD, mul_comm] using h
  have hWeak := hGauge V hV hVK
  simp only [fullCanonicalForm, hPair, integral_sub (hA.const_mul 2) hRight,
    integral_const_mul, hIBP] at hWeak
  change (∫ x, A x) = -(∫ x, partialD S i x * F x) / 2
  linarith only [hWeak]

end QG.Scalar.Measurements.Stations
