import QG.Scalar.Laboratory.Paths.PathPacket
import QG.Scalar.Laboratory.Resets.ResetCoordinateRotation
import QG.Oscillator.Basis

/-! Orthogonal coordinate changes preserve the radial reference vacuum.
The fresh compact packet is invariant under simultaneous inversion. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Oscillator Approximation

/-- Orthogonal pullbacks preserve the normalized zero-occupation vector. -/
theorem coordinateUnitary_preserves_vacuum {n : ℕ} (e : Coord n ≃ₗᵢ[ℝ] Coord n) :
    let U : (oscillatorSpace n).E ≃ₗᵢ[ℂ] Osc n := LinearIsometryEquiv.refl ℂ _
    let g := occupationBasis one_pos U 0
    coordinateUnitary e g = g := by
  let U : (oscillatorSpace n).E ≃ₗᵢ[ℂ] Osc n := LinearIsometryEquiv.refl ℂ _
  let g : Osc n := occupationBasis one_pos U 0
  let a : ℂ := (‖core one_pos U (packet 1 (0 : Occupation n))‖ : ℂ)⁻¹
  have hg : ∀ᵐ x ∂volume, g x = a * gaussian 1 x := by
    rw [show g = core one_pos U (unitPoly one_pos U 0) from occupationBasis_apply _ _ _]
    have h := core_rep one_pos U (unitPoly one_pos U 0)
    change ∀ᵐ x ∂volume, (show Osc n from core one_pos U (unitPoly one_pos U 0)) x =
      realize 1 (unitPoly one_pos U 0) x at h
    filter_upwards [h] with x hx
    rw [hx]
    change realize (n := n) 1 (a • packet 1 0) x = _
    rw [map_smul, packet_zero, realize_one, Pi.smul_apply, smul_eq_mul]
  change coordinateUnitary e g = g
  apply Lp.ext
  have he := Filter.EventuallyEq.comp_tendsto hg e.measurePreserving.quasiMeasurePreserving.tendsto_ae
  filter_upwards [coordinateUnitary_ae e g, he, hg] with x heq hcon hbase
  simp only [Function.comp_apply] at heq hcon
  rw [heq, hcon, hbase, gaussian, gaussian, e.norm_map]

open private pathPacketProfile pathPacketProfile_memLp pathSlotIndex from QG.Scalar.Laboratory.Paths.PathPacket

/-- The supplied fresh packet is unchanged under reversal of all four
Schrödinger coordinates, by the individual exact reset symmetries. -/
theorem pathPacketVector_parity {c : Constants} {l : Layout} {r : ℝ}
    (R : Reset l r c) : coordinateUnitary (LinearIsometryEquiv.neg ℝ (E := Coord 4))
      (pathPacketVector R) = pathPacketVector R := by
  let e : Coord 4 ≃ₗᵢ[ℝ] Coord 4 := LinearIsometryEquiv.neg ℝ (E := Coord 4)
  let p : Osc 4 := pathPacketVector R
  have hp : ∀ᵐ x ∂volume, p x = pathPacketProfile R x := (pathPacketProfile_memLp R).coeFn_toLp
  have hpe := Filter.EventuallyEq.comp_tendsto hp e.measurePreserving.quasiMeasurePreserving.tendsto_ae
  change coordinateUnitary e p = p
  apply Lp.ext
  filter_upwards [coordinateUnitary_ae e p, hpe, hp] with x h1 h2 h3
  simp only [Function.comp_apply] at h1 h2
  rw [h1, h2, h3]
  unfold pathPacketProfile
  apply Finset.prod_congr rfl
  intro i _
  change (R.packet (pathSlotIndex i) (-x i) : ℂ) = R.packet (pathSlotIndex i) (x i)
  exact congrArg Complex.ofReal ((R.fresh (pathSlotIndex i)).2.2.1 (x i))

end QG.Scalar.Laboratory
