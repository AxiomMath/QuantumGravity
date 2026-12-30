import QG.Scalar.Measurements.Area.Focusing.AreaFocusingAngularRecurrence
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingCoordinateRaise
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingParityPolynomialSpan

/-! Coordinate multiplication preserves the finite canonical tensor-harmonic span. -/

noncomputable section

open Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open private tensorMode from QG.Scalar.Measurements.Area.Focusing.AreaFocusingAngular
open private parityPolynomialSpan polarPolynomialField oddPolynomialField parityPolynomialIndex
  tensorModeNormalization tensorMode_polar_polynomial tensorMode_odd_polynomial
  polarPolynomialField_mem oddPolynomialField_mem parityCurl_double
  from QG.Scalar.Measurements.Area.Focusing.AreaFocusingParityPolynomialSpan

private theorem inner_coordinateAxis (i : Axis) (n : Space3) : ⟪axis i,n⟫_ℝ = n i := by
  simp [axis,PiLp.inner_apply]

private theorem directional_coordinateAxis (i : Axis) (f : Function3) :
    focusingDirectionalDerivative (axis i) f = partialD f i := by
  funext x
  simp [axis,focusingDirectionalDerivative,ite_mul]

/-- Exact polar recurrence with every field evaluated in the canonical Cartesian screen. -/
theorem focusingPolar_coordinate_recurrence (k : ℕ) (P : HarmonicPolynomial (k+2)) (i : Axis)
    (n : Angle) :
    let d : ℝ := (k : ℝ)+2
    let s := d*(d-1)/2
    let c := (2*d+1)⁻¹
    let h : 1 ≤ k+2 := by omega
    (s+d) • (n.val i • polarPolynomialField P n) =
      s • polarPolynomialField (harmonicCoordinateRaise h P i) n +
      oddPolynomialField (harmonicAngularDerivative h (axis i) P) n +
      (s*c+1) • polarPolynomialField (harmonicCoordinateDerivative P i) n := by
  dsimp only
  let h : 1 ≤ k+2 := by omega
  let f := harmonicFunction P
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hAngular := focusingAngularHessian_identity (k := k)
    (harmonicFunction_contDiff P 3) (harmonicFunction_harmonic P)
    (harmonicFunction_homogeneous P) (axis i) n.val hn
  rw [inner_coordinateAxis,directional_coordinateAxis,← focusingHarmonicCoordinateDerivative_eq P i,
    ← focusingHarmonicAngularDerivative_eq h (axis i) P] at hAngular
  have hRaise := focusingHarmonicCoordinateRaise_screen h P i n
  change _ = n.val i • sphereHess f n.val +
    TTproject n.val (focusingGradientTensor (axis i) f n.val) - _ at hRaise
  simp only [polarPolynomialField,oddPolynomialField]
  rw [hRaise,hAngular]
  module

private theorem coordinateRecurrenceDenom_ne_zero (d : ℝ) (hd : 1 < d) :
    d * (d-1) / 2 + d ≠ 0 := by
  have hp : 0 < d := zero_lt_one.trans hd
  have hs : 0 < d-1 := sub_pos.mpr hd
  positivity

private theorem polar_coordinate_mem (k : ℕ) (P : HarmonicPolynomial (k+2)) (i : Axis) :
    (fun n : Angle => n.val i • polarPolynomialField P n) ∈ parityPolynomialSpan := by
  let d : ℝ := (k : ℝ)+2
  let s := d*(d-1)/2
  let c := (2*d+1)⁻¹
  let h : 1 ≤ k+2 := by omega
  have hne : s+d ≠ 0 := coordinateRecurrenceDenom_ne_zero d (by
    dsimp [d]
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith)
  have he : (s+d) • (fun n : Angle => n.val i • polarPolynomialField P n) =
      s • polarPolynomialField (harmonicCoordinateRaise h P i) +
      oddPolynomialField (harmonicAngularDerivative h (axis i) P) +
      (s*c+1) • polarPolynomialField (harmonicCoordinateDerivative P i) :=
    funext (focusingPolar_coordinate_recurrence k P i)
  have hm := parityPolynomialSpan.add_mem
    (parityPolynomialSpan.add_mem
      (parityPolynomialSpan.smul_mem s (polarPolynomialField_mem (harmonicCoordinateRaise h P i)))
      (oddPolynomialField_mem (harmonicAngularDerivative h (axis i) P)))
    (parityPolynomialSpan.smul_mem (s*c+1) (polarPolynomialField_mem (harmonicCoordinateDerivative P i)))
  rw [← he] at hm
  have hi := parityPolynomialSpan.smul_mem (s+d)⁻¹ hm
  rwa [smul_smul,inv_mul_cancel₀ hne,one_smul] at hi

private theorem odd_coordinate_mem (k : ℕ) (P : HarmonicPolynomial (k+2)) (i : Axis) :
    (fun n : Angle => n.val i • oddPolynomialField P n) ∈ parityPolynomialSpan := by
  let d : ℝ := (k : ℝ)+2
  let s := d*(d-1)/2
  let c := (2*d+1)⁻¹
  let h : 1 ≤ k+2 := by omega
  have hne : s+d ≠ 0 := coordinateRecurrenceDenom_ne_zero d (by
    dsimp [d]
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith)
  have he : (s+d) • (fun n : Angle => n.val i • oddPolynomialField P n) =
      s • oddPolynomialField (harmonicCoordinateRaise h P i) -
      polarPolynomialField (harmonicAngularDerivative h (axis i) P) +
      (s*c+1) • oddPolynomialField (harmonicCoordinateDerivative P i) := by
    funext n
    have hp := congrArg (crossMatrix n.val * ·) (focusingPolar_coordinate_recurrence k P i n)
    change crossMatrix n.val * ((s+d) • (n.val i • polarPolynomialField P n)) =
      crossMatrix n.val * (s • polarPolynomialField (harmonicCoordinateRaise h P i) n +
        oddPolynomialField (harmonicAngularDerivative h (axis i) P) n +
        (s*c+1) • polarPolynomialField (harmonicCoordinateDerivative P i) n) at hp
    simp only [Matrix.mul_smul,Matrix.mul_add,oddPolynomialField] at hp
    have hr : crossMatrix n.val * (crossMatrix n.val *
        polarPolynomialField (harmonicAngularDerivative h (axis i) P) n) =
        -polarPolynomialField (harmonicAngularDerivative h (axis i) P) n :=
      parityCurl_double n _
    rw [hr,← sub_eq_add_neg] at hp
    exact hp
  have hm := parityPolynomialSpan.add_mem
    (parityPolynomialSpan.sub_mem
      (parityPolynomialSpan.smul_mem s (oddPolynomialField_mem (harmonicCoordinateRaise h P i)))
      (polarPolynomialField_mem (harmonicAngularDerivative h (axis i) P)))
    (parityPolynomialSpan.smul_mem (s*c+1) (oddPolynomialField_mem (harmonicCoordinateDerivative P i)))
  rw [← he] at hm
  have hi := parityPolynomialSpan.smul_mem (s+d)⁻¹ hm
  rwa [smul_smul,inv_mul_cancel₀ hne,one_smul] at hi

/-- Every Cartesian coordinate times a canonical tensor mode has a
single finite coefficient list valid at every unit direction. -/
theorem focusingTensorMode_coordinate_span (i : Axis) (j : ModeIndex) :
    ∃ (s : Finset ModeIndex) (q : ModeIndex → ℝ),
      ∀ n : Angle, n.val i • tensorMode modes j n = focusingTensorExpansion modes s q n := by
  have hmem : (fun n : Angle => n.val i • tensorMode modes j n) ∈ parityPolynomialSpan := by
    cases j with
    | mk t l j ht =>
      cases t
      · have hz : (fun n : Angle => n.val i • tensorMode modes ⟨.scalar,l,j,ht⟩ n) = 0 := by
          funext n
          simp [tensorMode]
        rw [hz]
        exact parityPolynomialSpan.zero_mem
      · have hl : 2 ≤ l := ht (by decide)
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hl
        change (fun n : Angle => n.val i • tensorMode modes (parityPolynomialIndex .odd hl j) n)
          ∈ parityPolynomialSpan
        rw [tensorMode_odd_polynomial hl j]
        have h := parityPolynomialSpan.smul_mem (tensorModeNormalization (k+2))
          (odd_coordinate_mem k (normalizedHarmonicPolynomial (k+2) j) i)
        convert h using 1
        funext n
        simp only [Pi.smul_apply]
        exact smul_comm (n.val i) (tensorModeNormalization (k+2)) _
      · have hl : 2 ≤ l := ht (by decide)
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hl
        change (fun n : Angle => n.val i • tensorMode modes (parityPolynomialIndex .polar hl j) n)
          ∈ parityPolynomialSpan
        rw [tensorMode_polar_polynomial hl j]
        have h := parityPolynomialSpan.smul_mem (tensorModeNormalization (k+2))
          (polar_coordinate_mem k (normalizedHarmonicPolynomial (k+2) j) i)
        convert h using 1
        funext n
        simp only [Pi.smul_apply]
        exact smul_comm (n.val i) (tensorModeNormalization (k+2)) _
  rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hmem with ⟨q,hq⟩
  refine ⟨q.support,q,fun n => ?_⟩
  simpa only [Finsupp.sum,Finset.sum_apply,Pi.smul_apply,focusingTensorExpansion] using
    (congrFun hq n).symm

end QG.Scalar.Laboratory
