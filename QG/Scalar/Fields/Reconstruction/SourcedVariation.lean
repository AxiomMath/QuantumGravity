import QG.Scalar.Geometry.Dirichlet.FieldResidual
import QG.Scalar.Geometry.Dirichlet.WeakCritical
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Translation of the sourced auxiliary equation on the physical fields. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Canonical Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

/-- Order-two metric source coordinates, before choosing a time slice or
scaling its amplitude. -/
abbrev MetricSourceCoordinates := Index → Index → ScalarCompletion 2

/-- The completed source pulled back to the physical spatial slice. -/
def metricSourceValue (s : MetricSourceCoordinates) (r : Space3) : Tensor :=
  Matrix.of fun i j => scalarValue r (s i j)

/-- Translation of all the source slots by the same spatial vector. -/
def metricSourceShift (x : Space3) (s : MetricSourceCoordinates) : MetricSourceCoordinates :=
  fun i j => scalarShift x (s i j)

theorem metricSourceShift_norm (x : Space3) (s : MetricSourceCoordinates) :
    ‖metricSourceShift x s‖ = ‖s‖ := by
  simp [Pi.norm_def, Pi.nnnorm_def, metricSourceShift]

@[simp] theorem metricSourceValue_shift (x r : Space3) (s : MetricSourceCoordinates) :
    metricSourceValue (metricSourceShift x s) r = metricSourceValue s (r + x) := by
  ext i j
  exact scalarValue_shift x r (s i j)

@[simp] theorem metricSourceValue_zero :
    metricSourceValue (0 : MetricSourceCoordinates) = 0 := by
  funext r
  ext i j
  change scalarValue r 0 = 0
  exact map_zero _

theorem metricSourceValue_smul (a : ℝ) (s : MetricSourceCoordinates) (r : Space3) :
    metricSourceValue (a • s) r = a • metricSourceValue s r := by
  ext i j
  exact map_smul (scalarValue r) a (s i j)

theorem metricSourceShift_smul (x : Space3) (a : ℝ) (s : MetricSourceCoordinates) :
    metricSourceShift x (a • s) = a • metricSourceShift x s := by
  funext i j
  exact map_smul (scalarShift x) a (s i j)

theorem liftMetric_shift (c : Constants) (y : Amp) (a : Aux) (x r : Space3) :
    liftMetric c (DS.translate (-x) y) (shiftAuxFields x a) r =
      liftMetric c y a (r + x) := by
  have hsp : spatialMetric c (DS.translate (-x) y) (shiftAuxFields x a) r =
      spatialMetric c y a (r + x) := by
    ext i j
    simp only [spatialMetric, Matrix.of_apply, shiftAuxFields, position_translate_neg]
  unfold liftMetric
  rw [hsp]
  rfl

private theorem scalarHamiltonian_shift (y : Amp) (g : Tensor) (x r : Space3) :
    scalarHamiltonian (DS.translate (-x) y) g r = scalarHamiltonian y g (r + x) := by
  have hq : position (DS.translate (-x) y) sc = fun u => position y sc (u + x) :=
    funext (position_translate_neg y sc x)
  have hgrad (i : Axis) :
      partialD (position (DS.translate (-x) y) sc) i r = partialD (position y sc) i (r + x) := by
    rw [hq, partialD, fderiv_comp_add_right]
    rfl
  simp only [scalarHamiltonian, hgrad, velocity_translate_neg]

theorem energySource_shift (c : Constants) (y : Amp) (m : Space3 → Tensor)
    (a : Aux) (x r : Space3) :
    Energy.source c (DS.translate (-x) y) (fun r => m (r + x)) (shiftAuxFields x a) r =
      Energy.source c y m a (r + x) := by
  simp only [Energy.source, liftMetric_shift, scalarHamiltonian_shift]

/-- The source term in the stationary residual, obtained by taking the
actual scalar density derivative on the auxiliary line before integration. -/
def metricSourceVariation (c : Constants) (y : Amp) (m : Space3 → Tensor) (a v : Aux) : ℝ :=
  ∫ r, deriv (fun τ : ℝ => Energy.source c y m (a + τ • v) r) 0

theorem metricSourceVariation_shift (c : Constants) (y : Amp) (m : Space3 → Tensor)
    (a v : Aux) (x : Space3) :
    metricSourceVariation c (DS.translate (-x) y) (fun r => m (r + x))
      (shiftAuxFields x a) (shiftAuxFields x v) = metricSourceVariation c y m a v := by
  unfold metricSourceVariation
  have he (τ : ℝ) : shiftAuxFields x a + τ • shiftAuxFields x v =
      shiftAuxFields x (a + τ • v) := rfl
  simp_rw [he, energySource_shift]
  exact integral_add_right_eq_self (μ := volume)
    (fun r : Space3 => deriv (fun τ : ℝ => Energy.source c y m (a + τ • v) r) 0) x

@[simp] theorem metricSourceVariation_zero (c : Constants) (y : Amp) (a v : Aux) :
    metricSourceVariation c y 0 a v = 0 := by
  simp [metricSourceVariation, Energy.source]

/-- Strong chart input for the sourced critical equation. -/
abbrev SourcedFieldInput := (Phase × MetricSourceCoordinates) × Auxiliary 2

/-- Recovery of a strong sourced residual on the original elliptic
Schwartz tests, on one norm ball. -/
def RepresentsSourcedResidual (c : Constants) (F : SourcedFieldInput → Load) (R : ℝ) : Prop :=
  ∀ y s p, SmoothEnergy y → xNorm 2 y + ‖s‖ + ‖p‖ < R → ∀ b : TestAux,
    F ((coordinates 2 y, s), p) (includeAux 2 b) =
      weakVariation c y (realizeAux p) (testAux (ellipticAux b)) +
        metricSourceVariation c y (metricSourceValue s) (realizeAux p) (testAux (ellipticAux b))

/-- A zero of the represented sourced equation remains a zero under
simultaneous translation of phase, source and auxiliary fields. -/
theorem representedSourced_zero_shift {c : Constants} {F : SourcedFieldInput → Load}
    {R : ℝ} (hF : RepresentsSourcedResidual c F R)
    {y : Amp} {s : MetricSourceCoordinates} {p : Auxiliary 2} (hy : SmoothEnergy y)
    (hsmall : xNorm 2 y + ‖s‖ + ‖p‖ < R) (hp : F ((coordinates 2 y, s), p) = 0)
    (x : Space3) :
    F ((coordinates 2 (DS.translate (-x) y), metricSourceShift x s), auxShift x p) = 0 := by
  have htest (b : TestAux) : weakVariation c y (realizeAux p) (testAux b) +
      metricSourceVariation c y (metricSourceValue s) (realizeAux p) (testAux b) = 0 := by
    obtain ⟨b, rfl⟩ := ellipticAux_surjective b
    rw [← hF y s p hy hsmall b, hp, _root_.zero_apply]
  let z := DS.translate (-x) y
  let q := auxShift x p
  let S := metricSourceShift x s
  have hb : xNorm 2 z + ‖S‖ + ‖q‖ < R := by
    simpa only [z, S, q, xNorm_translate, metricSourceShift_norm, LinearIsometry.norm_map] using hsmall
  let G := F ((coordinates 2 z, S), q)
  apply ContinuousLinearMap.ext
  intro v
  have he : (fun b => G b) = (fun _ : Auxiliary 2 => 0) := by
    apply (dense_aux 2).equalizer G.continuous continuous_const
    funext b
    change F ((coordinates 2 z, S), q) (includeAux 2 b) = 0
    rw [hF z S q (smoothEnergy_translate hy (-x)) hb b]
    let u := shiftTestAux (-x) (ellipticAux b)
    have hu : testAux (ellipticAux b) = shiftAuxFields x (testAux u) := by
      rw [← testAux_shiftTestAux, show shiftTestAux x u = ellipticAux b from shiftTestAux_cancel_neg x _]
    rw [hu, show realizeAux q = shiftAuxFields x (realizeAux p) from realizeAux_shift x p,
      show metricSourceValue S = fun r => metricSourceValue s (r + x) from funext
        (metricSourceValue_shift x · s)]
    exact congrArg₂ (· + ·) (weakVariation_shift c y (realizeAux p) (testAux u) x)
      (metricSourceVariation_shift c y (metricSourceValue s) (realizeAux p) (testAux u) x) |>.trans
      (htest u)
  exact congrFun he v

end QG.Scalar.Fields
