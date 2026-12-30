import QG.Scalar.Fields.Flight.Corrections.FlightFramePolarSchur

noncomputable section

open scoped ComplexConjugate Matrix

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet Matrix QG.Geometry.Hamiltonian Boson.TensorTests

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)

open private screenCoordinate_conj screenCoordinate_symmetric from QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection

theorem flight_frame_aux_annihilate (c : Constants) (z : Space3 → Jet) (x : Space3)
    (H : DensityValues) (hψ : 0 < flightFrameRoot H)
    (hH : H.metric = (flightFrameRoot H)^4 • (1:Mat3))
    (A : DensityRates) (hz : z x = (H.coords,A.entry))
    {k : Space3} (hk : k ≠ 0) (s : Bool) :
    let D := flightFrameAuxPlane k
    let M := flightFrameJetPrincipal c z x
    let F := flightFrameFreePlane s k
    let S := flightFrameProjector k
    Dᴴ * (M * F) * S = 0 ∧ S * (Fᴴ * (M * D)) = 0 := by
  intro D M F S
  let ψ := flightFrameRoot H
  let C (b : Bool) := Dᴴ * (M * flightFrameFreePlane b k) * S
  have hPolar (a b : Bool) :
      flightFramePolar ψ k a b = S * Matrix.diagonal (flightFramePolarWeight ψ a b) :=
    (flight_frame_polar_projector ψ k a b).2.1
  have hSum (b : Bool) : (∑ a, C a * Matrix.diagonal (flightFramePolarWeight ψ a b)) = 0 := by
    have hMode := (flight_frame_mode_equation c z x H hψ hH A hz hk).1 b
    change Dᴴ * (M * flightFrameModes ψ k b) = 0 at hMode
    simpa only [flightFrameModes, hPolar, Matrix.mul_sum, C, Matrix.mul_assoc] using hMode
  have hEntry (i : AuxiliarySlot) (j : Component) (b : Bool) :
      C false i j * flightFramePolarWeight ψ false b j +
        C true i j * flightFramePolarWeight ψ true b j = 0 := by
    rw [add_comm]
    simpa only [Fintype.sum_bool, Matrix.add_apply, Matrix.mul_diagonal, Matrix.zero_apply] using
      congrArg (fun N : Matrix AuxiliarySlot Component ℂ => N i j) (hSum b)
  have hC (b : Bool) : C b = 0 := by
    apply Matrix.ext
    intro i j
    let q : ℂ := flightFrameQScale ψ j
    have hq : q ≠ 0 := by
      apply Complex.ofReal_ne_zero.mpr
      cases j with
      | inl j => exact pow_ne_zero _ hψ.ne'
      | inr j => exact inv_ne_zero (pow_ne_zero _ hψ.ne')
    have hFalse : C false i j * ((2:ℂ)⁻¹ * (q + q⁻¹)) +
        C true i j * ((2:ℂ)⁻¹ * (q - q⁻¹)) = 0 := by
      simpa [flightFramePolarWeight, q, sub_eq_add_neg] using hEntry i j false
    have hTrue : C false i j * ((2:ℂ)⁻¹ * (q - q⁻¹)) +
        C true i j * ((2:ℂ)⁻¹ * (q + q⁻¹)) = 0 := by
      simpa [flightFramePolarWeight, q, sub_eq_add_neg] using hEntry i j true
    have hAdd : (C false i j + C true i j) * q = 0 := by
      linear_combination hFalse + hTrue
    have hSub : (C false i j - C true i j) * q⁻¹ = 0 := by
      linear_combination hFalse - hTrue
    have hAddZero := (mul_eq_zero.mp hAdd).resolve_right hq
    have hSubZero := (mul_eq_zero.mp hSub).resolve_right (inv_ne_zero hq)
    change C b i j = 0
    cases b
    · linear_combination (1/2 : ℂ) * hAddZero + (1/2 : ℂ) * hSubZero
    · linear_combination (1/2 : ℂ) * hAddZero - (1/2 : ℂ) * hSubZero
  refine ⟨hC s, ?_⟩
  have hDet : 0 < (DensityValues.ofCoords (z x).1).metric.det := by
    have hCoords : DensityValues.ofCoords H.coords = H := by cases H; rfl
    rw [hz, hCoords, hH, Matrix.det_smul, Matrix.det_one, mul_one]
    positivity
  have hM : Mᴴ = M := by
    apply Matrix.ext
    intro i j
    have hEntry := flight_frame_jet_symmetry c hDet j i
    simp only [M, flightFrameJetPrincipal, Matrix.conjTranspose_apply, Matrix.of_apply,
      Complex.star_def, apply_ite, map_zero, Complex.conj_ofReal,
      add_comm (flightFrameJetWeight j) (flightFrameJetWeight i), hEntry]
    split <;> simp_all
  have hS : Sᴴ = S := by
    apply Matrix.ext
    intro i j
    simp only [S, flightFrameProjector, Matrix.conjTranspose_apply, Matrix.of_apply,
      Complex.star_def, screenCoordinate_conj, screenCoordinate_symmetric i j k]
  simpa [C, hM, hS, Matrix.mul_assoc] using congrArg Matrix.conjTranspose (hC s)

end QG.Scalar.Fields
