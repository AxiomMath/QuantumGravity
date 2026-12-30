import QG.Scalar.Fields.Flight.Screen.FlightFrameSeparatedEntry
import QG.Scalar.Fields.Flight.Corrections.FlightFrameLeading

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open Boson QG.Scalar.Geometry
open scoped BoundedContinuousFunction

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

open scoped ComplexConjugate

attribute [local instance] flightFrameTopology

theorem flight_frame_diagonal_map :
    ∃ P : (Space3 →ᵇ ℝ) →L[ℝ] (FrameOp), ∀ p : Space3 →ᵇ ℝ, ∀ d : Component → Space3 → ℂ,
      (∀ a, Measurable (d a) ∧ Integrable (d a)) →
      (∀ a z, z ≠ 0 → radialAngularInverse (d a) z = ((flightFrameScale a * p z : ℝ) : ℂ)) →
      FlightFrameKernel d (P p) := by
  classical
  have hEntry (a : Component) :=
    flight_frame_separated_entry a a (b := 0) (M := 1) le_rfl zero_le_one
      (a := fun _ => (1 : ℂ)) measurable_const (by simp)
  choose L hL using hEntry
  let scale (a : Component) : (Space3 →ᵇ ℝ) →L[ℝ] (Space3 →ᵇ ℝ) :=
    ContinuousLinearMap.lsmul ℝ ℝ (flightFrameScale a)
  let first := ContinuousLinearMap.fst ℝ FrameOp FrameOp
  let P (a : Component) := first.comp ((L a).comp (scale a))
  let : ContinuousAdd FrameOp :=
    flightFrameTopology.toIsTopologicalSemiring.toContinuousAdd
  let : AddCommMonoid ((Space3 →ᵇ ℝ) →L[ℝ] FrameOp) :=
    ContinuousLinearMap.addCommMonoid (σ₁₂ := RingHom.id ℝ)
      (M₁ := Space3 →ᵇ ℝ) (M₂ := FrameOp)
  refine ⟨∑ a, P a, ?_⟩
  intro p d hd he u
  let q (a : Component) : amplitudeSpace := P a p u
  let f (a : Component) (k : Space3) :=
    radialAngularProductSpectrum (d a) (fun r => conj (frameRep u.val (-r) a)) k
  have hScale (a : Component) (z : Space3) (hz : z ≠ 0) :
      radialAngularInverse (d a) z = ((scale a p) z : ℂ) := by
    rw [he a z hz]
    change _ = ((flightFrameScale a • p) z : ℂ)
    rw [BoundedContinuousFunction.smul_apply, smul_eq_mul]
  have hEach (a : Component) : ∀ᵐ k ∂volume,
      frameRep (q a).val k = radialMeshFibreProjection k (Pi.single a (f a k)) := by
    change ∀ᵐ k ∂volume, frameRep (((L a) (scale a p)).1 u).val k = _
    simpa only [one_mul, f] using
      ((hL a (scale a p) (d := d a) (hd a).1 (hd a).2 (hScale a)).1).1 u
  have hRepSum (s : Finset Component) :
      frameRep (∑ a ∈ s, q a : amplitudeSpace).val =ᵐ[volume] ∑ a ∈ s, frameRep (q a).val := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, Submodule.coe_zero] using realFrame_rep_zero
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (frameRep_add _ _).trans (EventuallyEq.rfl.add ih)
  have hSumApply : (∑ a, P a) p u = ∑ a, q a := by
    simp only [q, sum_apply]
  change ∀ᵐ k ∂volume, frameRep ((∑ a, P a) p u).val k =
    radialMeshFibreProjection k (fun a => f a k)
  rw [hSumApply]
  filter_upwards [hRepSum Finset.univ, ae_all_iff.mpr hEach] with k hk hEntry
  have hProject (w : Component → Fibre) :
      (∑ a, radialMeshFibreProjection k (w a)) = radialMeshFibreProjection k (∑ a, w a) := by
    funext b
    simp only [radialMeshFibreProjection, Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have hSingle : (∑ a, Pi.single a (f a k)) = fun a => f a k := by
    funext a
    rw [Finset.sum_apply]
    exact Fintype.sum_pi_single a (fun b => f b k)
  calc
    _ = ∑ a, frameRep (q a).val k := by simpa only [Finset.sum_apply] using hk
    _ = ∑ a, radialMeshFibreProjection k (Pi.single a (f a k)) :=
      Finset.sum_congr rfl fun a _ => hEntry a
    _ = _ := by rw [hProject, hSingle]

end QG.Scalar.Fields
