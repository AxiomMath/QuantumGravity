import QG.Scalar.Fields.Flight.Corrections.FlightFrameChange
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingLogOp

/-! The direct and reflected spectral rows of the positive logarithm exponential. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Boson.TensorTests QG.Scalar.Geometry QG.Scalar.Measurements.Stations
open scoped ComplexConjugate

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Time" => Param × ℝ
local notation "Op" => FourierLp →L[ℂ] FourierLp
local notation "Slots" => Component → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Doubled" => Bool × Component → FourierLp
local notation "JointOp" => (Doubled) →L[ℂ] (Doubled)

attribute [local instance] flightFrameTopology frameTangentTopology

theorem flight_frame_time_relog {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u)
    {I : Set (Time)} (hI : IsOpen I) {p : Time → Function3} (hp : FlightFrameCoefficient I p) :
    ∃ A : Bool → Component → Component → Time → Op,
      (∀ s i j, ∃ F a, FlightFrameExpansion I 0 (fun t _ => A s i j t) F a) ∧
      ∀ t ∈ I, ∀ u : Slots,
        NormedSpace.exp (pilotGrazingLogOp (p t)) (V u) =
          V (fun i => (∑ j, A false i j t (u j)) + ∑ j, A true i j t (flightFrameJ (u j))) := by
  let R (s : Bool) (i j : Component) (t : Time) : Op :=
    flightFrameBlock (flightFrameLogColumn (p t) (p t) s) (false,i) (false,j)
  let A (s : Bool) (i j : Component) (t : Time) : Op :=
    if s then (-1 : ℂ) • R s i j t else R s i j t
  refine ⟨A, ?_, ?_⟩
  · intro s i j
    obtain ⟨F, hF, _⟩ := flight_frame_log_column hI hp hp s (false,i) (false,j)
    cases s with
    | false => exact ⟨F, _, hF⟩
    | true =>
      refine ⟨fun n t x k => (-1 : ℂ) * F n t x k, fun _ => 0, ?_⟩
      simpa only [A, R, ite_true, mul_zero] using hF.scale hI (-1 : ℂ)
  · intro t ht u
    let Y := pilotGrazingLogOp (p t)
    have hY : FlightFrameLogKernel (p t) Y := (pilotGrazingLogOp_kernel hI hp ht).1
    have hAnti := ((flight_frame_log_symmetry hI hp ht).2 Y hY).2
    let L := flightFrameLogColumn (p t) (p t)
    let lift (q : Slots) : Doubled := fun j => if j.1 then 0 else q j.2
    have hProject (q : Slots) : flightFrameProjectPair V (lift q) = (V q,0) := by
      change (V q,V (0 : Slots)) = (V q,0)
      rw [map_zero]
    have hLiftJ (q : Slots) : (fun j => flightFrameJ (lift q j)) =
        lift (fun j => flightFrameJ (q j)) := by
      funext j
      rcases j with ⟨s, j⟩
      cases s <;> simp [lift]
    have hRow (s : Bool) (q : Slots) (i : Component) :
        L s (lift q) (false,i) = ∑ j, R s i j t (q j) := by
      have h := congrArg (fun (F : JointOp) => F (lift q) (false,i)) (flight_frame_blocks_eta (L s))
      change flightFrameBlocks (flightFrameBlock (L s)) (lift q) (false,i) =
        L s (lift q) (false,i) at h
      simpa only [flight_frame_blocks_apply, Fintype.sum_prod_type, Fintype.sum_bool, lift,
        Bool.false_eq_true, ite_false, ite_true, map_zero, Finset.sum_const_zero, zero_add, R, L]
        using h.symm
    have hApply (q : Slots) : NormedSpace.exp (-Y) (V q) =
        V (fun i => (∑ j, R false i j t (q j)) + ∑ j, R true i j t (flightFrameJ (q j))) := by
      have hPair := flight_frame_log_columns hU hV hVU hI hp hp ht hY hY (lift q)
      change NormedSpace.exp (flightFrameTangentOp (-Y) (-Y)) (flightFrameProjectPair V (lift q)) =
        flightFrameProjectPair V (L false (lift q) + L true (fun j => flightFrameJ (lift q j))) at hPair
      rw [hProject, hLiftJ, flight_frame_project_pair] at hPair
      have hTop := congrArg Prod.fst (flight_frame_tangent_rotate Y Y hAnti (V q) 0).1
      change (NormedSpace.exp (flightFrameTangentOp (-Y) (-Y)) (V q,0)).1 =
        NormedSpace.exp (-Y) (V q) at hTop
      have hFirst := congrArg Prod.fst hPair
      change (NormedSpace.exp (flightFrameTangentOp (-Y) (-Y)) (V q,0)).1 =
        V (fun i => (L false (lift q) + L true (lift (fun j => flightFrameJ (q j)))) (false,i))
        at hFirst
      simpa only [hTop, Pi.add_apply, hRow] using hFirst
    have hRotate : NormedSpace.exp Y (V u) =
        -Complex.I • NormedSpace.exp (-Y) (Complex.I • V u) :=
      (flight_frame_tangent_rotate Y Y hAnti (V u) 0).2.2.2
    change NormedSpace.exp Y (V u) = _
    rw [hRotate, ← V.map_smul, hApply, ← V.map_smul]
    apply congrArg V
    funext i
    change -Complex.I • ((∑ j, R false i j t (Complex.I • u j)) +
      ∑ j, R true i j t (flightFrameJ (Complex.I • u j))) = _
    have hDirect (j : Component) :
        -Complex.I • R false i j t (Complex.I • u j) = A false i j t (u j) := by
      change -Complex.I • R false i j t (Complex.I • u j) = R false i j t (u j)
      rw [map_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    have hReflected (j : Component) :
        -Complex.I • R true i j t (flightFrameJ (Complex.I • u j)) =
          A true i j t (flightFrameJ (u j)) := by
      change -Complex.I • R true i j t (flightFrameJ (Complex.I • u j)) =
        ((-1 : ℂ) • R true i j t) (flightFrameJ (u j))
      rw [flight_frame_J.2, Complex.conj_I, map_smul, smul_smul, neg_mul_neg, Complex.I_mul_I,
        smul_apply]
    rw [smul_add, Finset.smul_sum, Finset.smul_sum]
    simp only [hDirect, hReflected]

end QG.Scalar.Fields
