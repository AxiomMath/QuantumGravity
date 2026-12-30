import QG.Scalar.Fields.Flight.Screen.FlightFrameCompression

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate Convolution

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false

attribute [local instance] flightFrameTopology
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

open Boson.TensorTests (screenCoordinate)

set_option maxHeartbeats 900000 in
theorem flight_frame_tensor_block {d : Component → Space3 → ℂ} {A : FrameOp}
    (h : FlightFrameKernel d A) {u v : amplitudeSpace}
    (he : ∀ᵐ k ∂volume, ∀ i j, frameRep u.val k (tt i j) = frameRep v.val k (tt i j)) :
    ∀ᵐ k ∂volume, ∀ i j, frameRep (NormedSpace.exp (-A) u).val k (tt i j) =
      frameRep (NormedSpace.exp (-A) v).val k (tt i j) := by
  obtain ⟨U, _, hU, _, _⟩ := flight_frame_slots
  let P (i j : Axis) : amplitudeSpace →L[ℝ] FourierLp :=
    ((ContinuousLinearMap.proj (tt i j)).comp U).restrictScalars ℝ
  have hP (x : amplitudeSpace) (i j : Axis) :
      ⇑(P i j x) =ᵐ[volume] fun k => frameRep x.val k (tt i j) := hU x (tt i j)
  have hSlots (x y : amplitudeSpace) :
      (∀ i j, P i j x = P i j y) ↔
        ∀ᵐ k ∂volume, ∀ i j, frameRep x.val k (tt i j) = frameRep y.val k (tt i j) := by
    constructor
    · intro hxy
      apply ae_all_iff.mpr
      intro i
      apply ae_all_iff.mpr
      intro j
      exact (hP x i j).symm.trans ((hxy i j) ▸ hP y i j)
    · intro hxy i j
      apply Lp.ext
      filter_upwards [hP x i j, hP y i j, hxy] with k hx hy hk
      exact hx.trans ((hk i j).trans hy.symm)
  have hStep {x y : amplitudeSpace}
      (hxy : ∀ᵐ k ∂volume, ∀ i j, frameRep x.val k (tt i j) = frameRep y.val k (tt i j)) :
      ∀ᵐ k ∂volume, ∀ i j, frameRep (A x).val k (tt i j) = frameRep (A y).val k (tt i j) := by
    have hConv (i j : Axis) :
        radialAngularProductSpectrum (d (tt i j)) (fun p => conj (frameRep x.val (-p) (tt i j))) =
        radialAngularProductSpectrum (d (tt i j)) (fun p => conj (frameRep y.val (-p) (tt i j))) := by
      have hReflect : (fun p => conj (frameRep x.val (-p) (tt i j))) =ᵐ[volume]
          fun p => conj (frameRep y.val (-p) (tt i j)) := by
        filter_upwards [(Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae
          hxy] with p hp
        exact congrArg conj (hp i j)
      unfold radialAngularProductSpectrum
      rw [convolution_congr _ EventuallyEq.rfl hReflect]
    filter_upwards [h x, h y] with k hx hy
    intro i j
    rw [hx, hy]
    unfold radialMeshFibreProjection
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases b with ⟨a,b⟩ | b
    · change radialAngularProductSpectrum (d (tt a b)) (fun p => conj (frameRep x.val (-p) (tt a b))) k *
          screenCoordinate (tt a b) k (tt i j) =
        radialAngularProductSpectrum (d (tt a b)) (fun p => conj (frameRep y.val (-p) (tt a b))) k *
          screenCoordinate (tt a b) k (tt i j)
      rw [hConv a b]
    · simp [screenCoordinate, tt]
  have hPowers (n : ℕ) : ∀ i j, P i j (((-A)^n) u) = P i j (((-A)^n) v) := by
    induction n with
    | zero => simpa only [pow_zero, one_apply_eq_self] using (hSlots u v).mpr he
    | succ n ih =>
      let x := ((-A)^n) u
      let y := ((-A)^n) v
      have hxy := (hSlots (A x) (A y)).mpr (hStep ((hSlots x y).mp ih))
      intro i j
      rw [pow_succ' (-A), mul_apply_eq_comp]
      change P i j ((-A) x) = P i j ((-A) y)
      simp only [neg_apply, map_neg, hxy i j]
  let a (n : ℕ) := (n.factorial : ℝ)⁻¹
  have hOperator : HasSum (fun n => a n • (-A)^n) (NormedSpace.exp (-A)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (-A)
  have hSeries (x : amplitudeSpace) (i j : Axis) :
      HasSum (fun n => a n • P i j (((-A)^n) x)) (P i j (NormedSpace.exp (-A) x)) := by
    have hEval : HasSum (fun n => a n • ((-A)^n) x) (NormedSpace.exp (-A) x) := by
      simpa only [ContinuousLinearMap.apply_apply, smul_apply] using
        (ContinuousLinearMap.apply ℝ amplitudeSpace x).hasSum hOperator
    simpa only [map_smul] using (P i j).hasSum hEval
  apply (hSlots _ _).mp
  intro i j
  apply (hSeries u i j).unique
  exact (hSeries v i j).congr_fun fun n => by rw [hPowers n i j]

end QG.Scalar.Fields
