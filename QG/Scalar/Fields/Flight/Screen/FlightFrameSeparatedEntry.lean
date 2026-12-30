import QG.Scalar.Fields.Flight.Screen.FlightFrameScalarOperator
import QG.Scalar.Fields.Flight.Screen.FlightFrameCoordinate

/-! A projected real operator and its transpose for a single
separated term of the inverse-frequency adjustment. The maps
depend linearly and continuously on the spatial coefficient. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 6000000

open scoped BoundedContinuousFunction InnerProductSpace ComplexConjugate Convolution

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Op" => FourierLp →L[ℝ] FourierLp

/-- Left quantization with spatial conjugation. The input
momentum multiplier a is conjugated and reflected by this operation.
The transpose multiplies on the output side. -/
def FlightFrameSeparatedEntry (i j : Component) (a d : Space3 → ℂ) (q : Factor) : Prop :=
  (∀ u, ∀ᵐ k ∂volume, frameRep (q.1 u).val k = radialMeshFibreProjection k
    (Pi.single i (radialAngularProductSpectrum d
      (fun r => conj (a (-r) * frameRep u.val (-r) j)) k))) ∧
  (∀ u, ∀ᵐ k ∂volume, frameRep (q.2 u).val k = radialMeshFibreProjection k
    (Pi.single j (conj (a k) * radialAngularProductSpectrum d
      (fun r => conj (frameRep u.val (-r) i)) k)))

theorem flight_frame_separated_entry (i j : Component) {b M : ℝ} (hb : 0 ≤ b) (hM : 0 ≤ M)
    {a : Space3 → ℂ} (ha : Measurable a) (h : ∀ k, (1+b*‖k‖) * ‖a k‖ ≤ M) :
    ∃ L : (Space3 →ᵇ ℝ) →L[ℝ] (Factor), ∀ p : Space3 →ᵇ ℝ, ∀ {d : Space3 → ℂ},
      Measurable d → Integrable d → (∀ x, x ≠ 0 → radialAngularInverse d x = (p x : ℂ)) →
      FlightFrameSeparatedEntry i j a d (L p) ∧
      ∀ D ≥ (0:ℝ), (∀ n : ℕ, n ≤ 8 →
        let f := fun k : Space3 => (1+b*‖k‖)^n * ‖d k‖
        Integrable f ∧ lpNorm f 1 volume ≤ D) →
      FlightFrameShift b (‖radialAngularFactor‖ * D * M) (L p) := by
  obtain ⟨P,K,hP,hK,hKP⟩ := flight_frame_coordinate j
  obtain ⟨Q,J,hQ,hJ,hJQ⟩ := flight_frame_coordinate i
  obtain ⟨X,Y,hXY⟩ := flight_frame_scalar_operator hb hM ha h
  let left := ContinuousLinearMap.compL ℝ amplitudeSpace FourierLp amplitudeSpace
  let right := ContinuousLinearMap.compL ℝ amplitudeSpace FourierLp FourierLp
  let A : (Space3 →ᵇ ℝ) →L[ℝ] (FrameOp) := (left J).comp ((right.flip P).comp X)
  let B : (Space3 →ᵇ ℝ) →L[ℝ] (FrameOp) := (left K).comp ((right.flip Q).comp Y)
  refine ⟨A.prod B,?_⟩
  intro p d hd hi he
  obtain ⟨hX,hY,hAdj,hGraph⟩ := hXY p hd hi he
  have hdirect : (A.prod B) p = (J.comp ((X p).comp P), K.comp ((Y p).comp Q)) := rfl
  rw [hdirect]
  have hNeg := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro u
    change ∀ᵐ k ∂volume, frameRep (J (X p (P u))).val k = _
    have hu := hNeg.ae (hP u)
    have hr : (fun k => conj (a (-k) * P u (-k))) =ᵐ[volume]
        fun k => conj (a (-k) * frameRep u.val (-k) j) :=
      hu.mono fun k hk => congrArg (fun z => conj (a (-k) * z)) hk
    filter_upwards [hJ (X p (P u)),hX (P u)] with k hk hx
    refine hk.trans ?_
    rw [hx]
    unfold radialAngularProductSpectrum
    rw [convolution_congr _ EventuallyEq.rfl hr]
  · intro u
    change ∀ᵐ k ∂volume, frameRep (K (Y p (Q u))).val k = _
    have hr : (fun k => conj (Q u (-k))) =ᵐ[volume] fun k => conj (frameRep u.val (-k) i) :=
      (hNeg.ae (hQ u)).mono fun _ hk => congrArg conj hk
    filter_upwards [hK (Y p (Q u)),hY (Q u)] with k hk hy
    refine hk.trans ?_
    rw [hy]
    unfold radialAngularProductSpectrum
    rw [convolution_congr _ EventuallyEq.rfl hr]
  intro D hD hW
  refine flight_frame_coordinate_shift hP hJ hQ hK (X := X p) (Y := Y p)
    (mul_nonneg (mul_nonneg (norm_nonneg _) hD) hM) ?_ (hGraph D hD hW)
  intro u v
  rw [hJQ,hKP]
  exact hAdj (P u) (Q v)

end QG.Scalar.Fields
