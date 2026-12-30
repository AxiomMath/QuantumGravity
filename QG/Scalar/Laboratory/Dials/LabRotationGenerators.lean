import QG.Scalar.Laboratory.Dials.LabRotationPlanes
import QG.Scalar.Laboratory.Dials.LabTriangleMoved
import QG.Boson.Characteristics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Stone generators of the physical fixed-plane rotations and the product estimate. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace QG.Scalar.Laboratory.LabTriangle.RotationPlanes

open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open private sectors boost_eq from QG.Scalar.Laboratory.Dials.LabTriangleMoved

variable {c : Constants} (x : Realized c)

/-- The actual physical rotation, using the unmodified Fock boost. -/
def planeRotation (i : Axis) (t : ℝ) : Unitary x.H x.H := x.F.boost (planePose i t)

theorem planeRotation_group (i : Axis) (s t : ℝ) (v : x.H.E) :
    planeRotation x i s (planeRotation x i t v) = planeRotation x i (s + t) v := by
  simp only [planeRotation, boost_eq, planePose_add]
  exact (sectors x.F).boost_compose _ _ v

theorem planeRotation_continuous (i : Axis) (v : x.H.E) :
    Continuous (fun t => planeRotation x i t v) := by
  simp only [planeRotation, boost_eq]
  exact (sectors x.F).boost_continuous (planePose_continuous i) v

/-- The three exact Stone spectra for the fixed physical rotations. -/
def rotationSpectrum (i : Axis) : Spectrum x.H :=
  (stone_exists (planeRotation x i) (planeRotation_group x i) (planeRotation_continuous x i)).choose

theorem rotationSpectrum_stone (i : Axis) :
    Stone (rotationSpectrum x i) (planeRotation x i) :=
  (stone_exists (planeRotation x i) (planeRotation_group x i) (planeRotation_continuous x i)).choose_spec

theorem rotationGraph_iff_derivative (i : Axis) (v w : x.H.E) :
    Graph (rotationSpectrum x i).operator v w ↔
      HasDerivAt (fun t => planeRotation x i t v) (Complex.I • w) 0 :=
  ((rotationSpectrum_stone x i).2 v w).symm

theorem planeRotation_le (i : Axis) (t : ℝ) {v w : x.H.E}
    (hw : Graph (rotationSpectrum x i).operator v w) :
    ‖planeRotation x i t v - v‖ ≤ |t| * ‖w‖ := by
  let A := rotationSpectrum x i
  let f : ℝ → ℂ := fun e => wave t e - 1
  have hf : Measurable f := (waveBB _).1.sub measurable_const
  have hw' : Graph (A.mult freq) v w := hw
  have hg : Graph (A.mult f) v (planeRotation x i t v - v) := by
    have h := graphAdd (waveBB t).1 (measurable_const (a := (-1 : ℂ)))
      (graphBounded A (waveBB t) v) (graphConst A v (-1))
    have he : f = wave t + (fun _ => -1) := by funext e; simp [f, sub_eq_add_neg]
    have hu : A.bounded (wave t) v = planeRotation x i t v :=
      ((rotationSpectrum_stone x i).1 t v).symm
    rw [he]
    simpa only [sub_eq_add_neg, neg_one_smul, hu] using h
  have hIntf := (A.domain f hf v).mp hg.choose
  have hIntg := (A.domain freq freqMeas v).mp hw'.choose
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, graphNorm A hf hg, graphNorm A freqMeas hw', ← integral_const_mul]
  apply integral_mono hIntf (hIntg.const_mul _)
  intro e
  have hb : ‖f e‖ ≤ |t| * ‖freq e‖ := by
    simpa only [f, wave, freq, Real.norm_eq_abs, abs_mul, Complex.norm_real] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * e))
  change ‖f e‖ ^ 2 ≤ |t| ^ 2 * ‖freq e‖ ^ 2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hb 2

private theorem two_units_le (U V : Unitary x.H x.H) (v : x.H.E) :
    ‖U (V v) - v‖ ≤ ‖U v - v‖ + ‖V v - v‖ := by
  calc
    _ ≤ ‖U (V v) - U v‖ + ‖U v - v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = _ := by rw [← map_sub, LinearIsometryEquiv.norm_map, add_comm]

set_option maxHeartbeats 1000000 in
/-- The telescoping takes each of the three generator graphs on the same
reached column. The error from each plane passes through the preceding rotations
with its norm unchanged. -/
theorem factored_rotation_le {X : Lab.Forty} {a : Axis → ℝ}
    (h : triangle.pose X = composeBoost (planePose 0 (a 0))
      (composeBoost (planePose 1 (a 1)) (planePose 2 (a 2))))
    {v : x.H.E} {w : Axis → x.H.E} (hw : ∀ i, Graph (rotationSpectrum x i).operator v (w i)) :
    ‖x.F.boost (triangle.pose X) v - v‖ ≤ ∑ i, |a i| * ‖w i‖ := by
  let U := planeRotation x 0 (a 0)
  let V := planeRotation x 1 (a 1)
  let W := planeRotation x 2 (a 2)
  have he : x.F.boost (triangle.pose X) v = U (V (W v)) := by
    rw [h]
    simp only [U, V, W, planeRotation, boost_eq, Sectors.boost_compose]
  rw [he, Fin.sum_univ_three]
  calc
    _ ≤ ‖U v - v‖ + ‖V (W v) - v‖ := two_units_le x U (W.trans V) v
    _ ≤ ‖U v - v‖ + (‖V v - v‖ + ‖W v - v‖) :=
      add_le_add_right (two_units_le x V W v) _
    _ ≤ _ := by
      rw [add_assoc]
      exact add_le_add (planeRotation_le x 0 _ (hw 0))
        (add_le_add (planeRotation_le x 1 _ (hw 1)) (planeRotation_le x 2 _ (hw 2)))

end QG.Scalar.Laboratory.LabTriangle.RotationPlanes
