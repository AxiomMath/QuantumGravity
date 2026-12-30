import QG.Scalar.Fields.Slices.SliceCovariantAuxiliary
import QG.Scalar.Geometry.Dirichlet.CandidateRay
import QG.Scalar.Geometry.Dirichlet.CompactHamiltonian

/-! The actual compact auxiliary action and its strong mixed derivative. -/

noncomputable section

open Filter MeasureTheory Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow
open QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048

/-- The first auxiliary derivative of the actual canonical action along a
compact spatial test. The slice data, including momenta, are held fixed. -/
def compactAuxiliaryActionDerivative (c : Constants) (y : Amp) (a : Aux)
    (b : TestAux) : ℝ :=
  deriv (fun ε : ℝ => Energy.action c y 0 (a + ε • testAux b)) 0

/-- Recover the derivative of the actual canonical action from the
differential of the strong action on a smooth slice inside its ball. -/
theorem compactAuxiliaryActionDerivative_eq_strong {c : Constants} (B : StationaryEnergy c)
    {y : Amp} {a : Auxiliary 2} (hy : SmoothEnergy y) (hsize : xNorm 2 y + ‖a‖ < 2 * B.radius)
    (ha : ∀ f ∈ auxFields (realizeAux a), ∀ n : ℕ, ContDiff ℝ n f)
    {b : TestAux} (hb : compactAux b) :
    compactAuxiliaryActionDerivative c y (realizeAux a) b =
      fderiv ℝ B.A (coordinates 2 y,a) (0,includeAux 2 b) := by
  let P : FieldInput := (coordinates 2 y,a)
  let Z : FieldInput := (0,includeAux 2 b)
  have hball : P ∈ Metric.ball (0 : FieldInput) (2 * B.radius) := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    exact (max_le ((coordinates_norm_le_xNorm (hy 2)).trans (le_add_of_nonneg_right (norm_nonneg _)))
      (le_add_of_nonneg_left (xNorm_nonneg 2 y))).trans_lt hsize
  have hline : HasDerivAt (fun ε : ℝ => P + ε • Z) Z 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const Z).const_add P
  have hder := (B.action_analytic P hball).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hline (by simp)
  have hnear : ∀ᶠ ε : ℝ in 𝓝 0, xNorm 2 y + ‖a + ε • includeAux 2 b‖ < 2 * B.radius := by
    have hcont : Continuous (fun ε : ℝ => xNorm 2 y + ‖a + ε • includeAux 2 b‖) :=
      continuous_const.add (continuous_const.add (continuous_id.smul continuous_const)).norm
    exact hcont.continuousAt.eventually_lt continuousAt_const (by simpa using hsize)
  have heq : (fun ε : ℝ => Energy.action c y 0 (realizeAux a + ε • testAux b)) =ᶠ[𝓝 0]
      fun ε => B.A (P + ε • Z) := by
    filter_upwards [hnear] with ε hε
    have hsmooth (f : Function3) (hf : f ∈ auxFields (realizeAux (a + ε • includeAux 2 b)))
        (n : ℕ) : ContDiff ℝ n f := by
      obtain ⟨j, rfl⟩ := mem_auxFields_iff.mp hf
      rw [realizeAux_affine, realizeAux_test]
      have hslot : auxiliarySlot (realizeAux a + ε • testAux b) j =
          auxiliarySlot (realizeAux a) j + ε • auxiliarySlot (testAux b) j := by
        rcases j with ⟨(_ | _), (_ | _)⟩ <;> rfl
      rw [hslot]
      exact (ha _ (auxiliarySlot_mem _ j) n).add
        (((hb _ (auxiliarySlot_mem _ j)).2 n).const_smul ε)
    have H := B.action_recovery y (a + ε • includeAux 2 b) hy hε hsmooth
    rw [realizeAux_affine, realizeAux_test] at H
    simpa only [P, Z, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero] using H.symm
  exact (hder.congr_of_eventuallyEq heq).deriv

/-- The mixed directional derivative of the actual compactly tested
canonical action is the strong Hessian on the two corresponding chart
directions. Smoothness of the off-shell slice ray is required only near
parameter zero. -/
theorem compactAuxiliaryActionDerivative_hasDerivAt {c : Constants}
    (B : StationaryEnergy c) {y v : Amp} {a w : Auxiliary 2}
    (hy : SmoothEnergy y) (hv : SmoothEnergy v)
    (hsize : xNorm 2 y + ‖a‖ < 2 * B.radius)
    (ha : ∀ f ∈ auxFields (realizeAux a), ∀ n : ℕ, ContDiff ℝ n f)
    (hw : ∀ f ∈ auxFields (realizeAux w), ∀ n : ℕ, ContDiff ℝ n f)
    {b : TestAux} (hb : compactAux b) :
    HasDerivAt (fun s : ℝ => compactAuxiliaryActionDerivative c
      (y + s • v) (realizeAux (a + s • w)) b)
      (fderiv ℝ (fderiv ℝ B.A) (coordinates 2 y,a) (coordinates 2 v,w) (0,includeAux 2 b)) 0 := by
  let P : FieldInput := (coordinates 2 y,a)
  let Z : FieldInput := (0,includeAux 2 b)
  let E := ContinuousLinearMap.apply ℝ ℝ Z
  have hball : P ∈ Metric.ball (0 : FieldInput) (2 * B.radius) := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    exact (max_le ((coordinates_norm_le_xNorm (hy 2)).trans (le_add_of_nonneg_right (norm_nonneg _)))
      (le_add_of_nonneg_left (xNorm_nonneg 2 y))).trans_lt hsize
  have hD := (B.action_analytic P hball).fderiv.differentiableAt.hasFDerivAt
  have hPath := candidateRay_coordinate_deriv (hy 2) (hv 2) a w
  have hDer := hD.comp_hasDerivAt_of_eq (0 : ℝ) hPath (by simp [P])
  have hScalar := E.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hDer
  apply hScalar.congr_of_eventuallyEq
  filter_upwards [candidateRay_eventually_small (b := w) (hy 2) (hv 2) hsize] with s hs
  have hSmooth (f : Function3) (hf : f ∈ auxFields (realizeAux (a + s • w))) (n : ℕ) :
      ContDiff ℝ n f := by
    obtain ⟨j, rfl⟩ := mem_auxFields_iff.mp hf
    have hslot : auxiliarySlot (realizeAux (a + s • w)) j =
        auxiliarySlot (realizeAux a) j + s • auxiliarySlot (realizeAux w) j := by
      rw [realizeAux_affine]
      rcases j with ⟨(_ | _), (_ | _)⟩ <;> rfl
    rw [hslot]
    exact (ha _ (auxiliarySlot_mem _ j) n).add ((hw _ (auxiliarySlot_mem _ j) n).const_smul s)
  exact compactAuxiliaryActionDerivative_eq_strong B
    (fun n => x_add (hy n) (x_smul s (hv n))) hs hSmooth hb

end QG.Scalar.Fields
