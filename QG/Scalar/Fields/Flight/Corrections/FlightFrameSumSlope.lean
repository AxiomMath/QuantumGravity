import QG.Scalar.Fields.Flight.Screen.FlightFrameShiftSum

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000


open scoped ContDiff

set_option backward.isDefEq.respectTransparency false

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

local instance : NormedSpace ℝ (FrameOp) := inferInstance
local instance : NormedSpace ℝ (Factor) := inferInstance
local instance : Module ℝ (FrameOp) := inferInstance
local instance : Module ℝ (Factor) := inferInstance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem hasDerivAt_timeSlice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I : Set (E × ℝ)} (hI : IsOpen I) {θ : E} {t : ℝ} (ht : (θ,t) ∈ I)
    {q : E × ℝ → F} (hq : ContDiffOn ℝ ∞ q I) :
    HasDerivAt (fun s => q (θ,s)) (fderiv ℝ q (θ,t) (0,1)) t := by
  have hqAt := hq.contDiffAt (hI.mem_nhds ht)
  exact (hqAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t θ).prodMk (hasDerivAt_id' t))

private theorem timeSlice_sumProjections {ι : Type*} [Fintype ι]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I : Set (E × ℝ)} (hI : IsOpen I) {θ : E} {t : ℝ} (ht : (θ,t) ∈ I)
    {q : ι → E × ℝ → F × F} (hq : ∀ i, ContDiffOn ℝ ∞ (q i) I) :
    let g := fun s => ∑ i, q i (θ,s)
    let u := fun s => (g s).1
    let v := fun s => (g s).2
    DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ v t ∧
      (deriv u t, deriv v t) = ∑ i, fderiv ℝ (q i) (θ,t) (0,1) := by
  intro g u v
  let d : F × F := ∑ i, fderiv ℝ (q i) (θ,t) (0,1)
  have hSum : HasDerivAt g d t := HasDerivAt.fun_sum (u := Finset.univ)
    fun i _ => hasDerivAt_timeSlice hI ht (hq i)
  have hLeft : HasDerivAt u d.1 t :=
    (ContinuousLinearMap.fst ℝ F F).hasFDerivAt.comp_hasDerivAt t hSum
  have hRight : HasDerivAt v d.2 t :=
    (ContinuousLinearMap.snd ℝ F F).hasFDerivAt.comp_hasDerivAt t hSum
  exact ⟨hLeft.differentiableAt, hRight.differentiableAt, Prod.ext hLeft.deriv hRight.deriv⟩

theorem flight_frame_sum_slope {ι : Type*} [Fintype ι] {I : Set (E × ℝ)}
    (hI : IsOpen I) {θ : E} {t : ℝ} (ht : (θ,t) ∈ I) {b : ℝ} {W : ι → ℝ}
    {q : ι → E × ℝ → Factor}
    (hQ : ∀ i, ContDiffOn ℝ ∞ (q i) I)
    (h : ∀ i, FlightFrameShift b (W i) (q i (θ,t)) ∧
      FlightFrameShift b (W i) (fderiv ℝ (q i) (θ,t) (0,1))) :
    let g := fun s => ∑ i, q i (θ,s)
    let u := fun s => (g s).1
    let v := fun s => (g s).2
    FlightFrameShift b (∑ i, W i) (g t) ∧
    DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ v t ∧
    ‖deriv u t‖ ≤ ∑ i, W i ∧ ‖deriv v t‖ ≤ ∑ i, W i ∧
    (deriv u t,deriv v t) = ∑ i, fderiv ℝ (q i) (θ,t) (0,1) := by
  intro g u v
  have hValue : FlightFrameShift b (∑ i, W i) (g t) :=
    FlightFrameShift.sum Finset.univ fun i _ => (h i).1
  have hSumDerivative : FlightFrameShift b (∑ i, W i) (∑ i, fderiv ℝ (q i) (θ,t) (0,1)) :=
    FlightFrameShift.sum Finset.univ fun i _ => (h i).2
  obtain ⟨hu, hv, hd⟩ := timeSlice_sumProjections (F := FrameOp) hI ht hQ
  change (deriv u t, deriv v t) = ∑ i, fderiv ℝ (q i) (θ,t) (0,1) at hd
  have hDerivative : FlightFrameShift b (∑ i, W i) (deriv u t, deriv v t) :=
    hd.symm ▸ hSumDerivative
  exact ⟨hValue, hu, hv, hDerivative.1.2.1, hDerivative.1.2.2.1, hd⟩

end QG.Scalar.Fields
