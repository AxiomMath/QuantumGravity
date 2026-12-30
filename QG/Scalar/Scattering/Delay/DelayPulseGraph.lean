import QG.Scalar.Scattering.Delay.DelayCanonicalPulseBelow
import QG.Scalar.Scattering.Radial.RadialTranslateComposition

/-! Uniform shifted energy graph bounds for the cancelling physical pulses. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical.RadialDelay Canonical.LogMass Canonical.RadialGroup

open private Piece P from QG.Scalar.Scattering.Delay.DelayMeshUnitary
open private ratioBound ratioBound_nonneg graphCorrection graphCorrection_support
  graphCorrection_summable graphCorrection_norm_le from QG.Scalar.Scattering.Delay.DelayMeshGraph
open private meshProjection_hasSum meshProjection_norm_le from QG.Scalar.Scattering.Delay.DelayMeshFlowGraph
open private delayPulsePiece delayPulsePiece_unitary delayPulsePiece_support
  from QG.Scalar.Scattering.Delay.DelayPulseAssembly
open private activeMeshGenerator activeMeshGenerator_skew activeMeshGenerator_support
  from QG.Scalar.Scattering.Delay.DelayPhysicalPulse
open private shiftedPower_le from QG.Scalar.Scattering.Delay.DelayPhysicalPulseEnds
open private fockEnergy_nonnegative from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits

variable {c : Constants} {x : Realized c} {M : UpperMesh}

private theorem delayMeshGraphCorrection_norm (d : Design c M) (U : Piece → Op x.H)
    (hU : ∀ i, U i ∈ unitary (Op x.H))
    (hP : ∀ i, P (x := x) d i * U i = U i * P d i ∧ (1 - P d i) * U i = 1 - P d i)
    (q : ℝ) (w : x.H.E) :
    ‖∑' i, graphCorrection d U q w i‖ ≤ (ratioBound d q * (2 * ratioBound d (-q))) * ‖w‖ := by
  let C := ratioBound d q * (2 * ratioBound d (-q))
  have hC : 0 ≤ C := mul_nonneg (ratioBound_nonneg d q)
    (mul_nonneg (by norm_num) (ratioBound_nonneg d (-q)))
  have hterm (i : Piece) : ‖graphCorrection d U q w i‖ ^ 2 ≤ C ^ 2 * ‖P d i w‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (graphCorrection_norm_le d U hU q w i) _
  have hs := (delayPiece_norm_sq_summable x d w).mul_left (C ^ 2)
  have hs' := Summable.of_nonneg_of_le (fun i => sq_nonneg ‖graphCorrection d U q w i‖) hterm hs
  apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hC (norm_nonneg w))
  rw [(delayPiece_hasSum_normSq x d (graphCorrection_support d U hP q w) hs').2, mul_pow]
  refine (hs'.tsum_le_tsum hterm hs).trans ?_
  rw [tsum_mul_left, ← (meshProjection_hasSum d w).2]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (meshProjection_norm_le d w) _) (sq_nonneg C)

private theorem delayPhysicalPulse_graphBound (p : Packets x) (A : CollisionData)
    (d : Design c M) (ϑ : Cutoff) (inverse : Bool) (q : ℝ) (hq : 0 < q)
    {v w : x.H.E} (hw : Graph (x.F.energy.power q) v w) :
    let U := if inverse then (delayPhysicalPulse p A d ϑ).symm else delayPhysicalPulse p A d ϑ
    x.F.energy.graphBound q (U v)
      ((2 : ℝ)^q * (2 + ratioBound d q * (2 * ratioBound d (-q))) * ‖w‖) := by
  let X := activeMeshGenerator p A d ϑ
  let hX := activeMeshGenerator_skew p A d ϑ
  let hP := activeMeshGenerator_support p A d ϑ
  let U := delayPulseMesh p A d ϑ X hX hP inverse
  have he : (if inverse then (delayPhysicalPulse p A d ϑ).symm else delayPhysicalPulse p A d ϑ) = U := by
    cases inverse
    · rfl
    · simp only [ite_true, U, delayPhysicalPulse, X, delayPulseMesh_inverse, Bool.not_false]
  dsimp only
  rw [he]
  let g := radialFockEnergySymbol 0 q
  let f := QG.Spectral.powerSymbol q
  have hg := radialFockEnergySymbol_measurable 0 q
  have hf := QG.Spectral.powerMeas q
  have hp := fockEnergy_nonnegative x.F
  have hv : ‖v‖ ≤ ‖w‖ := by
    obtain ⟨z, hz, hn⟩ := QG.Spectral.powerMono hp hq.le hw
    change Graph (x.F.energy.mult (QG.Spectral.powerSymbol 0)) v z at hz
    have h0 : QG.Spectral.powerSymbol 0 = (1 : ℝ → ℂ) := by
      funext e
      simp [QG.Spectral.powerSymbol]
    rw [h0] at hz
    rwa [QG.Spectral.graphUnique hz (QG.Spectral.graphOne x.F.energy v)] at hn
  have hdom : ∀ᵐ e ∂x.F.energy.law v, ‖g e‖ ≤ 1 * ‖f e‖ := by
    filter_upwards [positiveAE hp v] with e he
    simp only [g, f, radialFockEnergySymbol, QG.Spectral.powerSymbol, zero_add, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg he _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + e) _)]
    exact Real.rpow_le_rpow he (by linarith) hq.le
  obtain ⟨z, hz, hzn⟩ := QG.Spectral.graphOfDomination hg hf hw zero_le_one hdom
  rw [one_mul] at hzn
  let C := ratioBound d q * (2 * ratioBound d (-q))
  have hC : 0 ≤ C := mul_nonneg (ratioBound_nonneg d q)
    (mul_nonneg (by norm_num) (ratioBound_nonneg d (-q)))
  let V := delayPulsePiece p A d ϑ X inverse
  let y := z + ∑' i, graphCorrection d V q z i
  have hy : Graph (x.F.energy.mult g) (U v) y :=
    delayMeshIsometry_homogeneousGraph d V (delayPulsePiece_unitary p A d ϑ X hX inverse)
      (delayPulsePiece_support p A d ϑ X hP inverse) q hz
  have hyn : ‖y‖ ≤ (1 + C) * ‖w‖ := by
    calc
      _ ≤ ‖z‖ + ‖∑' i, graphCorrection d V q z i‖ := norm_add_le _ _
      _ ≤ ‖z‖ + C * ‖z‖ := add_le_add le_rfl (delayMeshGraphCorrection_norm d V
        (delayPulsePiece_unitary p A d ϑ X hX inverse)
        (delayPulsePiece_support p A d ϑ X hP inverse) q z)
      _ ≤ ‖w‖ + C * ‖w‖ := add_le_add hzn (mul_le_mul_of_nonneg_left hzn hC)
      _ = _ := by ring
  have hsum := QG.Spectral.graphAdd bbOne.1 hg (QG.Spectral.graphOne x.F.energy (U v)) hy
  have hcomp : ∀ᵐ e ∂x.F.energy.law (U v), ‖f e‖ ≤ (2 : ℝ)^q * ‖((1 : ℝ → ℂ) + g) e‖ :=
    (positiveAE hp (U v)).mono fun e he => shiftedPower_le q e hq.le he
  obtain ⟨j, hj, hjn⟩ := QG.Spectral.graphOfDomination hf (bbOne.1.add hg) hsum
    (by positivity) hcomp
  refine ⟨j, hj, hjn.trans ?_⟩
  have hs := (norm_add_le (U v) y).trans (add_le_add (by simpa only [U.norm_map] using hv) hyn)
  exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (2 : ℝ)^q)).trans_eq (by ring)

/-- Both directions of the actual canonical pulse preserve each positive
energy power graph uniformly under either free translation. -/
theorem delayCanonicalPulse_uniformTranslateGraphBound (p : Packets x) (A : CollisionData)
    (d : Design c M) (ϑ : Cutoff) (out : Bool) :
    UniformTranslateGraphBound x (delayCanonicalPulse p A d ϑ).apply out ∧
      UniformTranslateGraphBound x (delayCanonicalPulse p A d ϑ).apply.symm out := by
  rw [delayCanonicalPulse_apply]
  have h (inverse : Bool) : UniformTranslateGraphBound x
      (if inverse then (delayPhysicalPulse p A d ϑ).symm else delayPhysicalPulse p A d ϑ) out := by
    apply uniformTranslateGraphBound_of_graphBound _ _ out
    intro q hq
    refine ⟨(2 : ℝ)^q * (2 + ratioBound d q * (2 * ratioBound d (-q))),
      by positivity [ratioBound_nonneg d q, ratioBound_nonneg d (-q)], ?_⟩
    intro v w hw
    exact delayPhysicalPulse_graphBound p A d ϑ inverse q hq hw
  exact ⟨h false,h true⟩

end QG.Scalar.Scattering
