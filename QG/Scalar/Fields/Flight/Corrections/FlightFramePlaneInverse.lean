import QG.Scalar.Fields.Flight.Corrections.FlightFramePlaneMatrix

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open Matrix QG.Geometry.Hamiltonian

theorem flight_frame_plane_inverse (c : Constants) (H : DensityValues) {ψ : ℝ}
    (hψ : 0 < ψ) (hH : H.metric = ψ^4 • (1 : Mat3)) (n : Axis → ℝ) (hn : n ≠ 0) :
    let M := flightFramePlaneMatrix c H n
    (M⁻¹).IsSymm ∧
      (∀ r : ℝ, r ≠ 0 → (flightFramePlaneMatrix c H (r • n))⁻¹ = (r^2)⁻¹ • M⁻¹) ∧
      ∀ g : AuxiliarySlot → ℝ,
        ∃! a : AuxiliarySlot → ℝ, ∀ b : AuxiliarySlot → ℝ,
          densityRatePair c H (flightFramePlaneAux n a) (flightFramePlaneAux n b) +
          densityRatePair c H (flightFramePlaneAux n b) (flightFramePlaneAux n a) = ∑ i, g i * b i := by
  intro M
  have hDet : IsUnit M.det := flight_frame_plane_nonsingular c H hψ hH n hn
  have hSymm : M.IsSymm := by
    show Mᵀ = M
    ext i j
    simp only [M, Matrix.transpose_apply, flightFramePlaneMatrix, Matrix.of_apply]
    exact add_comm _ _
  refine ⟨?_, ?_, ?_⟩
  · show M⁻¹ᵀ = M⁻¹
    rw [Matrix.transpose_nonsing_inv, hSymm.eq]
  · intro r hr
    let jet (ν : Axis → ℝ) (a : AuxiliarySlot → ℝ) : AuxiliaryJetSpace :=
      Sum.elim (fun _ => 0) (fun p => ν p.2 * a p.1)
    have hJet (a : AuxiliarySlot → ℝ) : jet (r • n) a = r • jet n a := by
      funext p
      rcases p with p | p
      · simp [jet]
      · simp [jet, Pi.smul_apply, smul_eq_mul, mul_assoc]
    have hOne (D : DensityRates) : zeroRates.shiftBy D 1 = D := by
      cases D
      simp [zeroRates, DensityRates.shiftBy]
    have hZero : ratesOfJet (0 : AuxiliaryJetSpace) = zeroRates := by
      simp [ratesOfJet, zeroRates]
      exact ⟨rfl, rfl, rfl, rfl⟩
    have hScale (a : AuxiliarySlot → ℝ) :
        flightFramePlaneAux (r • n) a = scaleRates r (flightFramePlaneAux n a) := by
      change ratesOfJet (jet (r • n) a) = scaleRates r (ratesOfJet (jet n a))
      rw [hJet]
      simpa only [one_smul, zero_add, hOne, hZero, scaleRates] using
        ratesOfJet_shiftBy (D := zeroRates) 0 (jet n a) 1 r
    have hMatrix : flightFramePlaneMatrix c H (r • n) = r ^ 2 • M := by
      ext i j
      simp only [M, flightFramePlaneMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        hScale, pair_scale_left, pair_scale_right]
      ring
    rw [hMatrix]
    apply Matrix.inv_eq_left_inv
    rw [smul_mul_smul_comm, Matrix.nonsing_inv_mul _ hDet, inv_mul_cancel₀ (pow_ne_zero 2 hr),
      one_smul]
  · intro g
    let a := M⁻¹.mulVec g
    have hA : M.mulVec a = g := by
      change M.mulVec (M⁻¹.mulVec g) = g
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hDet, Matrix.one_mulVec]
    refine ⟨a, fun b => ?_, ?_⟩
    · have he := flight_frame_plane_matrix c H n a b
      change (∑ i, (M.mulVec a) i * b i) = _ at he
      rw [← he, hA]
    · intro b hb
      have hEq : M.mulVec b = g := by
        funext i
        let e : AuxiliarySlot → ℝ := Pi.single i 1
        have he := (flight_frame_plane_matrix c H n b e).trans (hb e)
        change (∑ j, (M.mulVec b) j * e j) = ∑ j, g j * e j at he
        simpa [e, Pi.single_apply, mul_ite] using he
      exact (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr hDet))
        (hEq.trans hA.symm)

end QG.Scalar.Fields
