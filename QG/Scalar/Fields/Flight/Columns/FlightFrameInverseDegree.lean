import QG.Scalar.Fields.Flight.Columns.FlightFrameDegree
import QG.Scalar.Fields.Flight.Corrections.FlightFramePlaneInverse

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open Matrix QG.Geometry.Hamiltonian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}

theorem flight_frame_inverse_degree (c : Constants) {H : E → Space3 → DensityValues}
    (hH : ∀ t ∈ I, ∀ x, ∃ ψ > (0:ℝ), (H t x).metric = ψ^4 • (1:Mat3))
    (i j : AuxiliarySlot)
    (hs : FlightFrameSeparable I
      (fun t x k => ((flightFramePlaneMatrix c (H t x) (fun r => k r))⁻¹ i j : ℂ))
      (fun k => ((flightFramePlaneMatrix c flatValues (fun r => k r))⁻¹ i j : ℂ))) :
    let M := fun (P : DensityValues) (k : Space3) => flightFramePlaneMatrix c P (fun i => k i)
    FlightFrameDegree I (-2) (fun t x k => ((M (H t x) k)⁻¹ i j : ℂ))
      (fun k => ((M flatValues k)⁻¹ i j : ℂ)) ∧
    ∀ t ∈ I, ∀ x k, k ≠ 0 →
      (M (H t x) (-k))⁻¹ i j = (M (H t x) k)⁻¹ i j ∧
      (M (H t x) k)⁻¹ j i = (M (H t x) k)⁻¹ i j ∧
      ∑ b, (M (H t x) k i b : ℂ) * ((M (H t x) k)⁻¹ b j : ℂ) =
        if i = j then 1 else 0 := by
  intro M
  have hCoord (k : Space3) (hk : k ≠ 0) : (fun r : Axis => k r) ≠ 0 :=
    fun h => hk (WithLp.ofLp_injective 2 h)
  have hScale (P : DensityValues) {ψ : ℝ} (hψ : 0 < ψ)
      (hP : P.metric = ψ^4 • (1 : Mat3)) (r : ℝ) (hr : r ≠ 0)
      (k : Space3) (hk : k ≠ 0) :
      (M P (r • k))⁻¹ = (r^2)⁻¹ • (M P k)⁻¹ :=
    (flight_frame_plane_inverse c P hψ hP (fun b => k b) (hCoord k hk)).2.1 r hr
  have hHom (P : DensityValues) {ψ : ℝ} (hψ : 0 < ψ)
      (hP : P.metric = ψ^4 • (1 : Mat3)) :
      FlightFrameHomogeneous (-2) (fun k => ((M P k)⁻¹ i j : ℂ)) := by
    intro r hr k hk
    change ((M P (r • k))⁻¹ i j : ℂ) = (r ^ (-2 : ℝ)) • ((M P k)⁻¹ i j : ℂ)
    rw [hScale P hψ hP r hr.ne' k hk, Real.rpow_neg hr.le, Real.rpow_two]
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]
  refine ⟨⟨hs, ?_, ?_⟩, ?_⟩
  · intro t ht x
    obtain ⟨ψ, hψ, hP⟩ := hH t ht x
    exact hHom (H t x) hψ hP
  · exact hHom flatValues (ψ := 1) zero_lt_one (by simp [flatValues])
  intro t ht x k hk
  obtain ⟨ψ, hψ, hP⟩ := hH t ht x
  have hInv := flight_frame_plane_inverse c (H t x) hψ hP (fun b => k b) (hCoord k hk)
  have hDet : IsUnit (M (H t x) k).det :=
    flight_frame_plane_nonsingular c (H t x) hψ hP (fun b => k b) (hCoord k hk)
  refine ⟨?_, hInv.1.apply i j, ?_⟩
  · rw [← neg_one_smul ℝ k, hScale (H t x) hψ hP (-1) (by norm_num) k hk]
    norm_num
  have hProd := Matrix.mul_nonsing_inv (M (H t x) k) hDet
  simpa only [Matrix.mul_apply, Matrix.one_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    apply_ite, Complex.ofReal_one, Complex.ofReal_zero] using
    congrArg (fun Q : Matrix AuxiliarySlot AuxiliarySlot ℝ => (Q i j : ℂ)) hProd

end QG.Scalar.Fields
