import QG.Scalar.Scattering.Collision.Occupation.PhysicalExitRestLogEntry
import QG.Scalar.Scattering.PhaseSpace.RestColumnLogDerivative

/-! Measured derivatives of the original ordinary and added marked bare exits. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private measurable_ordinaryMixedRestEntry_fixed
  from QG.Scalar.Scattering.Collision.Generators.OrdinaryMixedRestColumn
open private measurable_markedRestKernel_fixed from QG.Scalar.Scattering.Collision.Occupation.MarkedRestColumn

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private local instance : IsFiniteMeasure angularPhase := by unfold angularPhase; infer_instance

/-- The derivative kernel is realized as a column on the same two measures. -/
def boundedRestKernelColumn {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y] {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {K : X × Y → ℂ}
    (hK : Measurable K) {M : ℝ} (hM : ∀ z, ‖K z‖ ≤ M) : Lp (Lp ℂ 2 ν) 2 μ :=
  (memLp_boundedKernelColumn hK hM).toLp (boundedKernelColumn hK hM)

private theorem boundedRestKernelColumn_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y] {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {K : X × Y → ℂ}
    (hK : Measurable K) {M : ℝ} (hM : ∀ z, ‖K z‖ ≤ M) :
    ∀ᵐ u ∂μ, ∀ᵐ v ∂ν, boundedRestKernelColumn (μ := μ) (ν := ν) hK hM u v = K (u,v) := by
  filter_upwards [(memLp_boundedKernelColumn (μ := μ) (ν := ν) hK hM).coeFn_toLp] with u hu
  exact (boundedKernelColumn_ae_eq (ν := ν) hK hM u).mono fun _ hv => by
    change (boundedRestKernelColumn (μ := μ) (ν := ν) hK hM) u = _ at hu
    rw [hu, hv]

private def restLogTotal (c : Constants) (y : ℝ) : Four :=
  (Real.exp (logMassOfLogCollision c y),0)

private theorem restLogTotal_future (c : Constants) (y : ℝ) : restLogTotal c y ∈ futureCone := by
  change ‖(0 : Space3)‖ < Real.exp (logMassOfLogCollision c y)
  simpa using Real.exp_pos (logMassOfLogCollision c y)

/-- On each ordinary occupation the actual measured column differentiates
to the column of the pointwise derivative under a local square-integrable
secant bound. No identification of quotient representatives at nearby masses
is required. -/
theorem hasDerivAt_ordinaryMixedRestColumnLp_of_measuredSecant
    (A : CollisionData) (c : Constants) (n : ℕ) (x : ℝ)
    (J : AngularIndex × OrdinaryRestIndex n → ℂ) (hJ : Measurable J)
    {M : ℝ} (hM : ∀ z, ‖J z‖ ≤ M) {B : AngularIndex × OrdinaryRestIndex n → ℝ}
    (hB : Integrable (fun z => B z ^ 2) (angularPhase.prod (ordinaryRestPhase n)))
    (hSec : ∀ᶠ y in 𝓝[≠] x, ∀ᵐ z ∂(angularPhase.prod (ordinaryRestPhase n)),
      ‖slope (fun t => ordinaryMixedRestEntry A c n (restLogTotal c t) z.1 z.2) x y - J z‖ ≤ B z)
    (hDeriv : ∀ᵐ z ∂(angularPhase.prod (ordinaryRestPhase n)),
      HasDerivAt (fun y => ordinaryMixedRestEntry A c n (restLogTotal c y) z.1 z.2) (J z) x) :
    HasDerivAt (fun y => ordinaryMixedRestColumnLp A c n (restLogTotal c y))
      (boundedRestKernelColumn hJ hM) x := by
  apply hasDerivAt_restColumn_of_entry
    (K := fun y z => ordinaryMixedRestEntry A c n (restLogTotal c y) z.1 z.2) (J := J)
    (fun y => measurable_ordinaryMixedRestEntry_fixed A c n (restLogTotal c y)) hJ
    _ (boundedRestKernelColumn_ae hJ hM) hB hSec hDeriv
  apply Eventually.of_forall
  intro y
  filter_upwards [coe_ordinaryMixedRestColumnLp A c n (restLogTotal_future c y)] with u hu
  exact (ordinaryMixedRestColumn_ae_eq A c n (restLogTotal_future c y) u).mono fun _ hv => by
    rw [hu, hv]

/-- The marked bare exit differentiates on its original two phase measures
using the mass-weighted marked derivative and a local square-integrable
secant bound. The open mass window is imposed on all nearby bare values. -/
theorem hasDerivAt_markedPhysicalRestColumnLp_of_measuredSecant
    (A : CollisionData) (c : Constants) (x : ℝ) (hA : A.Rs ≤ 1/2)
    (hx : ∀ᶠ y in 𝓝 x, c.vertex * invariantMass (restLogTotal c y) < 1)
    (J : AngularIndex × MarkedRestIndex → ℂ) (hJ : Measurable J)
    {M : ℝ} (hM : ∀ z, ‖J z‖ ≤ M) {B : AngularIndex × MarkedRestIndex → ℝ}
    (hB : Integrable (fun z => B z ^ 2) (angularPhase.prod markedRestPhase))
    (hSec : ∀ᶠ y in 𝓝[≠] x, ∀ᵐ z ∂(angularPhase.prod markedRestPhase),
      ‖slope (fun t => invariantMass (restLogTotal c t) •
        markedRestKernel A c (restLogTotal c t) z.1 z.2) x y - J z‖ ≤ B z)
    (hDeriv : ∀ᵐ z ∂(angularPhase.prod markedRestPhase),
      HasDerivAt (fun y => invariantMass (restLogTotal c y) •
        markedRestKernel A c (restLogTotal c y) z.1 z.2) (J z) x) :
    HasDerivAt (fun y => markedPhysicalRestColumnLp A c (restLogTotal c y))
      (boundedRestKernelColumn hJ hM) x := by
  apply hasDerivAt_restColumn_of_entry
    (K := fun y z => invariantMass (restLogTotal c y) •
      markedRestKernel A c (restLogTotal c y) z.1 z.2) (J := J)
    (fun y => (measurable_markedRestKernel_fixed A c (restLogTotal c y)).const_smul (invariantMass (restLogTotal c y)))
    hJ _ (boundedRestKernelColumn_ae hJ hM) hB hSec hDeriv
  filter_upwards [hx] with y hy
  filter_upwards [coe_markedPhysicalRestColumnLp A c hA (restLogTotal_future c y) hy] with u hu
  exact (markedPhysicalRestColumn_ae_eq A c hA (restLogTotal_future c y) hy u).mono
    fun _ hv => by rw [hu, hv]

end QG.Scalar.Scattering
