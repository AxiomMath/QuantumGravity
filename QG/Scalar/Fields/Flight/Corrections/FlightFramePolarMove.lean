import QG.Scalar.Fields.Flight.Corrections.FlightFrameNormalizedPlane
import QG.Scalar.Fields.Flight.Corrections.FlightFramePlaneReflect
import QG.Scalar.Fields.Flight.Corrections.FlightFramePlaneAnti

/-! The inverse logarithmic map acts by a real-linear pullback.
Conjugating the second term also reverses the factor −i/2. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

open scoped Matrix
local notation "Op" => FourierLp →L[ℂ] FourierLp
local notation "Slots" => Component → FourierLp
local notation "Block" => Matrix Component Component (Op)
local notation "Mat" => Matrix Component Component ℂ
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace

local notation "Split" => Bool → Block
local notation "Plane" => Bool → Mat
local notation "S" => flightFrameScreenOp

open Boson.TensorTests

local notation "run" => flightFrameRealAct
local notation "mix" => flightFrameRealMul


local notation "Mask" => flightFrameProjector
local notation "Model" => Space3 → Plane
open QG.Geometry.Hamiltonian QG.Scalar.Geometry.Dirichlet QG.Geometry Canonical.BH.RegularFlow
local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}
  {c : Constants} {z : E → Space3 → Jet} {H : E → Space3 → DensityValues}

private theorem polar_product (ψ : ℝ) (D : Model) {k : Space3} (hk : k ≠ 0)
    (R : Bool → Bool → Mat)
    (hD : ∀ b, D k b = (-Complex.I / 2) • (Mask k * R false b * Mask k))
    (hD' : ∀ b, (D (-k) b).map conj =
      -((-Complex.I / 2) • (Mask k * R true (!b) * Mask k))) (b : Bool) :
    let U := fun p => flightFramePolar ψ p false
    flightFramePlaneMove U D k b = (-Complex.I / 2) •
      ∑ u, ∑ v, flightFramePolar ψ k false u * R u v * flightFramePolar ψ k v b := by
  intro U
  let A := flightFramePlaneMul D U
  let T := flightFramePolar ψ k
  let P := Mask k
  let c : ℂ := -Complex.I / 2
  let W := fun a d => c • (P * R a d * P)
  have hU (s) : (U (-k) (!s)).map conj = T true s := by
    dsimp only [U,T]
    rw [flight_frame_polar_reflect,Bool.not_not,Bool.not_false]
  have hMap (M N : Mat) : (M+N).map conj = M.map conj + N.map conj := by
    apply Matrix.ext
    intro i j
    exact map_add (starRingEnd ℂ) (M i j) (N i j)
  have hFlip (M : Mat) : (M.map conj).map conj = M := by
    apply Matrix.ext
    intro i j
    exact starRingEnd_self_apply _
  have hA : A k b = W false false * T false b + W false true * T true b := by
    dsimp only [A,flightFramePlaneMul]
    rw [hD,hD,hU]
  have hA' : (A (-k) (!b)).map conj =
      -(W true true * T true b + W true false * T false b) := by
    dsimp only [A,flightFramePlaneMul]
    rw [neg_neg,Bool.not_not,hMap,Matrix.map_mul,Matrix.map_mul,hD',hD',hU,hFlip,
      Matrix.neg_mul,Matrix.neg_mul,← neg_add]
    rfl
  have hTerm (a d : Bool) :
      T false a * (W a d * T d b) = c • (T false a * R a d * T d b) := by
    have hL : T false a * P = T false a := (flight_frame_polar_mul ψ hk false a).2.1
    have hR : P * T d b = T d b := (flight_frame_polar_mul ψ hk d b).1
    dsimp only [W]
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc (P * R a d),hR,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,hL]
  change T false false * A k b + -T false true * (A (-k) (!b)).map conj =
    c • ∑ u, ∑ v, T false u * R u v * T v b
  rw [hA,hA',Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  simp only [Matrix.mul_add,hTerm,Fintype.sum_bool,smul_add]
  abel

theorem flight_frame_polar_move (c : Constants) (z : Space3 → Jet) (H : Space3 → DensityValues)
    (x : Space3) (hψ : 0 < flightFrameRoot (H x))
    (hH : (H x).metric = (flightFrameRoot (H x))^4 • (1:Mat3)) (A : DensityRates)
    (hz : z x = ((H x).coords,A.entry)) {k : Space3} (hk : k ≠ 0) :
    flightFramePlaneMove (fun p => flightFramePolar (flightFrameRoot (H x)) p false)
      (flightFrameNormalizedPlane c z H x) k = flightFramePlaneDirect (flightFrameCone (H x)) k := by
  let ψ := flightFrameRoot (H x)
  let R := fun a b => flightFramePlaneReduced c z H a b x k
  let D := flightFrameNormalizedPlane c z H x
  have hD (b) : (D (-k) b).map conj =
      -((-Complex.I / 2) • (Mask k * R true (!b) * Mask k)) := by
    let c₀ : ℂ := -Complex.I / 2
    have hc : conj c₀ = -c₀ := by simp [c₀,Complex.conj_ofNat,neg_div]
    have hmap (M : Mat) : (c₀ • M).map conj = -(c₀ • M.map conj) := by
      apply Matrix.ext
      intro i j
      change conj (c₀ * M i j) = -(c₀ * conj (M i j))
      rw [map_mul,hc,neg_mul]
    unfold D flightFrameNormalizedPlane
    rw [hmap,Matrix.map_mul,Matrix.map_mul,flight_frame_projector_reflect,
      flight_frame_plane_reflect c z H x k]
    rfl
  funext b
  have h := polar_product ψ D hk R (fun _ => rfl) hD b
  have hSchur :
      (∑ u, ∑ v, flightFramePolar ψ k false u * R u v * flightFramePolar ψ k v b) =
      if false = b then
        (2 * flightFrameCone (H x) (flightFramePolarity b • k)) • Mask k else 0 :=
    flight_frame_polar_schur c z x (H x) hψ hH A hz hk false b
  rw [hSchur] at h
  refine h.trans ?_
  cases b
  · simp only [ite_true,flightFramePolarity,Bool.false_eq_true,ite_false,one_smul,
      smul_smul,flightFramePlaneDirect]
    congr 1
    ring
  simp [flightFramePlaneDirect]

end QG.Scalar.Fields
