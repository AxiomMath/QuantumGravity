import QG.Scalar.Fields.Flight.Corrections.FlightFrameHighMatrix
import QG.Scalar.Fields.Flight.Corrections.FlightFrameInverseSpeed

/-! The homogeneous anticommuting correction of `sp:III:frame-antiadjust` in amplitude
coordinates. Conjugation reflects the input momentum, so the commutator contains the sum of
the two cone frequencies. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000


open scoped ContDiff ComplexConjugate

open Metric QG.Scalar.Binding.PressureFillingGateCovariance

local notation "Rot" => Space3 ≃ₗᵢ[ℝ] Space3
local notation "Mat" => Matrix Component Component ℂ

open ScalarModel.Null QG.Scalar.Measurements.Stations
open scoped Matrix

def flightFrameAntiSymbol (r : ℝ) (C : Mat) : Mat :=
  (Complex.I * (r : ℂ) / 2) • C

theorem flight_frame_anti_separable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set E} {r : E → Function3} (hr : FlightFrameAtInfinity I r 1)
    {C : E → Space3 → Space3 → Mat}
    (hC : ∀ i j, FlightFrameSeparable I (fun t x k => C t x k i j) 0) (i j : Component) :
    FlightFrameSeparable I (fun t x k => flightFrameAntiSymbol (r t x) (C t x k) i j) 0 := by
  have hhalf : FlightFrameSeparable I (fun _ _ _ => Complex.I / 2)
      (fun _ => Complex.I / 2) := .momentum contDiffOn_const
  apply ((hhalf.mul (.spatial hr)).mul (hC i j)).congr
  · intro t _ x k _
    simp only [flightFrameAntiSymbol,Matrix.smul_apply,smul_eq_mul]
    ring
  · intro k _
    simp

theorem flight_frame_anti_rotation {r : Function3} {C : Space3 → Space3 → Mat}
    (U : Rot) (hr : ∀ x, r (U x) = r x)
    (hC : ∀ x, ∀ k ∈ sphere (0:Space3) 1, ∀ w : Fibre,
      (C (U x) (U k)).mulVec ((componentRotation U).mulVec w) =
        (componentRotation U).mulVec ((C x k).mulVec w)) :
    let F := fun x k => flightFrameAntiSymbol (r x) (C x k)
    ∀ x, ∀ k ∈ sphere (0:Space3) 1, ∀ w : Fibre,
      (F (U x) (U k)).mulVec ((componentRotation U).mulVec w) =
        (componentRotation U).mulVec ((F x k).mulVec w) := by
  intro F x k hk w
  simp only [F,flightFrameAntiSymbol,hr x,Matrix.smul_mulVec,hC x k hk,Matrix.mulVec_smul]

theorem flight_frame_anti_transpose {C : Space3 → Mat}
    (hC : ∀ k ∈ sphere (0:Space3) 1, (C (-k))ᵀ = C k) (n : ℕ) (r : ℝ) :
    let B := flightFrameHighMatrix (n+1) (fun k => flightFrameAntiSymbol r (C k))
    ∀ k, (B (-k))ᵀ = B k := by
  intro B k
  simp only [B,flightFrameHighMatrix,norm_neg,smul_neg]
  by_cases hk : 1 ≤ ‖k‖
  · have hnorm : ‖k‖⁻¹ • k ∈ sphere (0:Space3) 1 := by
      rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm,
        inv_mul_cancel₀ (zero_lt_one.trans_le hk).ne']
    simp only [ite_eq_left hk,flightFrameAntiSymbol,Matrix.transpose_smul,hC _ hnorm]
  simp [hk]

private theorem anti_scalar {α β r s : ℝ} (hs : 0 < s) (h : (α+β)*r = 2*s) (n : ℕ) :
    let G := fun (u : ℝ) => -Complex.I * (u : ℂ)
    (conj (G β) - G α) * (((s:ℂ)^(n+1))⁻¹ * (Complex.I * (r:ℂ) / 2)) =
      -((s:ℂ)^n)⁻¹ := by
  intro G
  have h' := congrArg Complex.ofReal h
  simp only [Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_ofNat] at h'
  have hs' := Complex.ofReal_ne_zero.mpr hs.ne'
  simp only [G,map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,neg_neg]
  rw [show Complex.I * (β:ℂ) - -Complex.I * (α:ℂ) =
    Complex.I * ((α:ℂ) + (β:ℂ)) by ring]
  calc
    _ = Complex.I * Complex.I * (((α:ℂ)+(β:ℂ)) * (r:ℂ)) * ((s:ℂ)^(n+1))⁻¹ / 2 := by ring
    _ = _ := by rw [h',Complex.I_mul_I,pow_succ]; field_simp

theorem flight_frame_anti_commutator {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    (D : SeedBox e hχ b τ center) (θ : Param) {t : ℝ} (ht : t ∈ Ioo (-τ) τ)
    {z : Space3} (hz : z ≠ 0) (n : ℕ) (C : Space3 → Mat) :
    let y := e.flow (energyData c (D.z θ)) t
    let r := flightFrameInverseSpeed (baseDensityValues c y (e.lift y) z)
    let G := fun k => -Complex.I * (ScalarModel.Stations.coneFrequency (D.D θ).g t z k : ℂ)
    let B := flightFrameHighMatrix (n+1) (fun k => flightFrameAntiSymbol r (C k))
    ∀ k : Space3, ∀ w : Fibre, (B k).mulVec (conj (G (-k)) • w) - G k • (B k).mulVec w =
      - (flightFrameHighMatrix n C k).mulVec w := by
  intro y r G B k w
  by_cases hk : 1 ≤ ‖k‖
  · have h := anti_scalar (zero_lt_one.trans_le hk)
      ((flight_frame_inverse_speed D θ ht).2.2 z hz k) n
    change (conj (G (-k)) - G k) * (((‖k‖:ℂ)^(n+1))⁻¹ * (Complex.I * (r:ℂ) / 2)) =
      -((‖k‖:ℂ)^n)⁻¹ at h
    rw [Matrix.mulVec_smul,← sub_smul]
    simp only [B,flightFrameHighMatrix,ite_eq_left hk,flightFrameAntiSymbol,Matrix.smul_mulVec]
    rw [smul_smul (((‖k‖:ℂ)^(n+1))⁻¹),smul_smul,h,neg_smul]
  simp [B,flightFrameHighMatrix,hk]

end QG.Scalar.Fields
