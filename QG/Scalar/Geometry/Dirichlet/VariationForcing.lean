import QG.Scalar.Geometry.Dirichlet.VariationTaylor
import QG.Scalar.Geometry.Dirichlet.VariationEstimate
import QG.Scalar.Geometry.Flow.LinearizedAxis

/-! The linearized equation satisfied by a difference quotient of solved paths. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Boson QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2000000

def variationQuotient (a : ℝ) (u y : Amp) : Amp := a⁻¹ • (u - y)

theorem variationQuotient_X {m : ℕ} (a : ℝ) {u y : Amp} (hu : X m u) (hy : X m y) :
    X m (variationQuotient a u y) := x_smul _ (x_sub hu hy)

theorem solves_eventually_X {s T : ℝ} {grad : Amp → Amp} {z : Amp} {f : ℝ → Amp}
    (hf : solves s grad z f T) (m : ℕ) {t : ℝ} (ht : t ∈ Icc (-T) T) :
    ∀ᶠ q in 𝓝 t, X m (f q) := by
  have h := ((hf.2 t ht).2.2 m).2.1
  rw [eventually_nhdsWithin_iff] at h
  have hz : ∀ᶠ d in 𝓝 (0 : ℝ), X m (f (t + d)) := by
    filter_upwards [h] with d hd
    by_cases hzero : d = 0
    · simpa only [hzero, add_zero] using (hf.2 t ht).2.1 m
    · have hx := x_smul d (hd hzero)
      change X m (d • (d⁻¹ • (f (t + d) - f t))) at hx
      rw [smul_smul, mul_inv_cancel₀ hzero, one_smul] at hx
      simpa only [sub_add_cancel] using x_add hx ((hf.2 t ht).2.1 m)
  have hsub : Tendsto (fun q : ℝ => q - t) (𝓝 t) (𝓝 0) := by
    have hcont : ContinuousAt (fun q : ℝ => q - t) t :=
      continuousAt_id.sub (continuousAt_const : ContinuousAt (fun _ : ℝ => t) t)
    simpa only [sub_self] using hcont.tendsto
  filter_upwards [hsub.eventually hz] with q hq
  have he : t + (q - t) = q := by ring
  simpa only [he] using hq

theorem variationQuotient_hasDerivAt {s T : ℝ} {grad : Amp → Amp} {x z : Amp}
    {u y : ℝ → Amp} (hu : solves s grad z u T) (hy : solves s grad x y T)
    (a : ℝ) {t : ℝ} (ht : t ∈ Icc (-T) T) :
    HasDerivAt (fun q => coordinates 2 (variationQuotient a (u q) (y q)))
      (coordinates 2 (variationQuotient a (vectorField (grad (u t))) (vectorField (grad (y t))))) t := by
  have hdu := solves_coordinates_hasDerivAt hu 2 t ht
  have hdy := solves_coordinates_hasDerivAt hy 2 t ht
  have hXu := ((hu.2 t ht).2.2 2).1
  have hXy := ((hy.2 t ht).2.2 2).1
  rw [variationQuotient, coordinates_smul _ (x_sub hXu hXy), coordinates_sub hXu hXy]
  apply ((hdu.sub hdy).const_smul a⁻¹).congr_of_eventuallyEq
  filter_upwards [solves_eventually_X hu 2 ht, solves_eventually_X hy 2 ht] with q huq hyq
  rw [variationQuotient, coordinates_smul _ (x_sub huq hyq), coordinates_sub huq hyq]
  rfl

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)

theorem variation_generator_X {y v : Amp} (hy : inBall G.radius y) (hyS : SmoothEnergy y)
    (hvS : SmoothEnergy v) : X 2 (vectorField (G.linearization y v)) :=
  (vectorField_bound_of_spatial 2 (fun j => (G.linearization_spatialAxis hy hyS hvS j).1)).1

theorem variation_residual_generator_X {u y : Amp} (hy : inBall G.radius y)
    (huS : SmoothEnergy u) (hyS : SmoothEnergy y) (huJ : X 2 (vectorField (G.grad u)))
    (hyJ : X 2 (vectorField (G.grad y))) : X 2 (vectorField (G.variationResidual u y)) := by
  have he : vectorField (G.variationResidual u y) =
      vectorField (G.grad u) - vectorField (G.grad y) - vectorField (G.linearization y (u - y)) := by
    funext k i
    simp only [variationResidual, vectorField, Pi.sub_apply, mul_sub]
  rw [he]
  exact x_sub (x_sub huJ hyJ) (G.variation_generator_X hy hyS (fun m => x_sub (huS m) (hyS m)))

private theorem linearization_smul_ae {y v : Amp} (hy : inBall G.radius y) (hv : X 2 v) (a : ℝ) :
    G.linearization y (a • v) =ᵐ[volume] a • G.linearization y v := by
  apply SmallBranch.ae_eq_of_coordinates_eq (G.linearization_X _ _) (x_smul _ (G.linearization_X _ _))
  rw [coordinates_smul _ (G.linearization_X _ _), G.coordinates_linearization hy,
    G.coordinates_linearization hy, coordinates_smul _ hv, map_smul]

/-- The quotient of two Hamiltonian velocities equals the linearized
velocity plus the corresponding scaled nonlinear remainder. -/
theorem variation_quotient_velocity_ae {u y : Amp} (hy : inBall G.radius y) (hu : X 2 u) (a : ℝ) :
    variationQuotient a (vectorField (G.grad u)) (vectorField (G.grad y)) =ᵐ[volume]
      vectorField (G.linearization y (variationQuotient a u y)) +
        a⁻¹ • vectorField (G.variationResidual u y) := by
  filter_upwards [G.linearization_smul_ae hy (x_sub hu hy.1) a⁻¹] with k hk
  funext i
  have he := congrFun hk i
  change a⁻¹ • (vectorField (G.grad u) k i - vectorField (G.grad y) k i) =
    -Complex.I * ‖k‖ * G.linearization y (a⁻¹ • (u - y)) k i +
      a⁻¹ • vectorField (G.variationResidual u y) k i
  rw [he]
  simp only [variationResidual, vectorField, Pi.sub_apply, Pi.smul_apply, Complex.real_smul]
  ring

end PhaseGradient
end QG.Scalar.Geometry.Dirichlet
