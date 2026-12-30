import QG.Scalar.Scattering.Collision.Angular.FullMixedDiagonalAction
import QG.Scalar.Scattering.Collision.Angular.MixedChartIntertwine

/-! The actual adjusted diagonal acts fibrewise on the physical mixed chart. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

/-- The mixed diagonal of the full collision generator intertwines
with the adjusted angular integral on screened bounded sections. -/
theorem FullCollisionCoreBounds.mixedBandDiagonal_chartAction
    (h : FullCollisionCoreBounds p A) {D : ℝ} {f : Four → Angular}
    (hm : ∀ i, Measurable (fun z : Four × Angle => f z.1 z.2 i))
    {B : ℝ} (hb : ∀ P a i, ‖f P a i‖ ≤ B)
    (hD : ∀ P, D < P.1 → f P = 0)
    (hf : Ordered (cartesian c (mixedChartLabel f)))
    (hT : Ordered (cartesian c (mixedChartLabel (mixedChartAction_of_prescription c A true f)))) :
    h.mixedBandDiagonal D (p.inject 2 (mixedChartLabel f)) =
      p.inject 2 (mixedChartLabel (mixedChartAction_of_prescription c A true f)) := by
  let U := p.inject 2 (mixedChartLabel f)
  let T := mixedChartAction_of_prescription c A true f
  let Y := h.mixedBandDiagonal D U
  let Z := p.inject 2 (mixedChartLabel T)
  let P := fullMixedBandProjection x D
  have hcut : ∀ Q, D < Q.1 → T Q = 0 := by
    intro Q hQ
    funext b j
    exact mixedChartAction_eq_zero_of_prescription c A true
      (fun a i => congrFun (congrFun (hD Q hQ) a) i) b j
  obtain ⟨hzP, hzD⟩ := mixedChartLabel_inject_support p hT hcut
  have hz : P Z = Z := fullMixedBandProjection_fixed hzD hzP
  have hy : P Y = Y := by
    change P (P (h.fullBandCompression D 3 (P U))) = P (h.fullBandCompression D 3 (P U))
    rw [← mul_apply_eq_comp, fullMixedBandProjection_idempotent]
  apply (dense_collisionCore x).denseRange_val.eq_of_inner_right ℂ
  intro w
  let v := P w
  have hvE : boundedEnergy x D v := fullMixedBandProjection_energy x D w
  obtain ⟨k, hkm, hk, he⟩ := exists_mixedChartLabel_inject p (fullMixedBandProjection_mixed x D w)
  have hmT := measurable_mixedChartAction_of_prescription c A true hm
  have hV : ⟪v, Y⟫_ℂ = ⟪v, Z⟫_ℂ := by
    have hEq : p.inject 2 (mixedChartLabel k) = v := he
    rw [← hEq]
    have hvE' := hEq.symm ▸ hvE
    have hi := integrable_mixedChart_inner c hkm hmT hk hT
    change ⟪p.inject 2 (mixedChartLabel k), h.mixedBandDiagonal D
      (p.inject 2 (mixedChartLabel f))⟫_ℂ = ⟪p.inject 2 (mixedChartLabel k),
        p.inject 2 (mixedChartLabel (mixedChartAction_of_prescription c A true f))⟫_ℂ
    rw [h.mixedBandDiagonal_mixedChart_inner hf hk hD hvE',
      inject_mixedChartLabel_inner p hkm hmT hk hT, mixedChartMeasure, integral_smul_measure]
    have hπ : 0 < (((2 * Real.pi)^4)⁻¹ : ℝ) := by positivity
    have hi' := (integrable_smul_measure (ENNReal.ofReal_pos.mpr hπ).ne'
      ENNReal.ofReal_ne_top).mp hi
    rw [ENNReal.toReal_ofReal hπ.le, integral_prod _ hi']
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem isOpen_futureCone.measurableSet] with Q hQ
    exact angularPair_eq_action_integral_of_prescription c A true hm hQ (hb Q)
  change ⟪(w : x.H.E), Y⟫_ℂ = ⟪(w : x.H.E), Z⟫_ℂ
  have hid : P.adjoint = P := (fullMixedBandProjection_selfAdjoint x D).adjoint_eq
  calc
    ⟪(w : x.H.E), Y⟫_ℂ = ⟪(w : x.H.E), P.adjoint Y⟫_ℂ := by rw [hid, hy]
    _ = ⟪v, Y⟫_ℂ := P.adjoint_inner_right _ _
    _ = ⟪v, Z⟫_ℂ := hV
    _ = ⟪(w : x.H.E), P.adjoint Z⟫_ℂ := (P.adjoint_inner_right _ _).symm
    _ = ⟪(w : x.H.E), Z⟫_ℂ := by rw [hid, hz]

end QG.Scalar.Scattering
