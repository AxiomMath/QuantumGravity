import QG.Scalar.Scattering.Delay.DelayMeshGraph

/-! Signed free limits of the exact delayed circle evolution on the full mesh. -/

noncomputable section

open Filter NormedSpace ContinuousLinearMap
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical.RadialDelay Canonical.LogMass

variable {c : Constants} {x : Realized c} {M : UpperMesh}

local instance : NormedAlgebra ℚ (Op x.H) := NormedAlgebra.restrictScalars ℚ ℂ (Op x.H)

open private Piece P correction correction_summable circleMeshPiece from QG.Scalar.Scattering.Delay.DelayMeshUnitary

private theorem delayFree_mem_unitary (t : ℝ) : x.F.free t ∈ unitary (Op x.H) := by
  have h : star (x.F.free t) = x.F.free (-t) := by
    change (x.F.free t).adjoint = x.F.free (-t)
    rw [Fock.free, Fock.free, boundedAdj x.F.energy (forwardBB _ _)]
    simpa only [neg_neg] using congrArg x.F.energy.bounded (forward_star c.hbar (-t))
  rw [Unitary.mem_iff, h]
  constructor <;> ext v
  · simpa only [mul_apply_eq_comp, one_apply_eq_self, neg_neg] using delay_free_cancel x (-t) v
  · simpa only [mul_apply_eq_comp, one_apply_eq_self] using delay_free_cancel x t v

private theorem delayFreeConjugate_mem_unitary (t : ℝ) (U : Op x.H) (hU : U ∈ unitary (Op x.H)) :
    delayFreeConjugate x U t ∈ unitary (Op x.H) :=
  (unitary (Op x.H)).mul_mem ((unitary (Op x.H)).mul_mem (delayFree_mem_unitary (-t)) hU)
    (delayFree_mem_unitary t)

private theorem delayFreeConjugate_piece (d : Design c M) (i : Piece) (t : ℝ) (U : Op x.H)
    (hP : P d i * U = U * P d i ∧ (1 - P d i) * U = 1 - P d i) :
    P (x := x) d i * delayFreeConjugate x U t = delayFreeConjugate x U t * P d i ∧
      (1 - P d i) * delayFreeConjugate x U t = 1 - P d i := by
  have h₁ (v : x.H.E) : P d i (U v) = U (P d i v) := DFunLike.congr_fun hP.1 v
  have h₂ (v : x.H.E) : U v - P d i (U v) = v - P d i v := DFunLike.congr_fun hP.2 v
  have hf (r : ℝ) (w : x.H.E) : P d i (x.F.free r w) = x.F.free r (P d i w) :=
    delayPna_free_commute x d i.1 i.2 r w
  have hinv (w : x.H.E) : x.F.free (-t) (x.F.free t w) = w := by
    simpa only [neg_neg] using delay_free_cancel x (-t) w
  constructor
  · ext v
    simp only [mul_apply_eq_comp, delayFreeConjugate_apply, hf, h₁]
  · ext v
    simp only [mul_apply_eq_comp, delayFreeConjugate_apply, sub_apply, one_apply_eq_self,
      hf, ← map_sub, h₂, hinv]

private theorem delayMeshIsometry_free_conjugate (d : Design c M) (U : Piece → Op x.H)
    (hU : ∀ i, U i ∈ unitary (Op x.H))
    (hP : ∀ i, P (x := x) d i * U i = U i * P d i ∧ (1 - P d i) * U i = 1 - P d i)
    (t : ℝ) (v : x.H.E) :
    x.F.free (-t) (delayMeshIsometry d U hU hP (x.F.free t v)) =
      delayMeshIsometry d (fun i => delayFreeConjugate x (U i) t)
        (fun i => delayFreeConjugate_mem_unitary t (U i) (hU i))
        (fun i => delayFreeConjugate_piece d i t (U i) (hP i)) v := by
  have hcan : x.F.free (-t) (x.F.free t v) = v := by
    simpa only [neg_neg] using delay_free_cancel x (-t) v
  rw [delayMeshIsometry_apply, delayMeshIsometry_apply, map_add, hcan,
    (x.F.free (-t)).map_tsum (correction_summable d U hU hP (x.F.free t v))]
  congr 1
  apply tsum_congr
  intro i
  simp only [correction, sub_apply, one_apply_eq_self, map_sub, hcan, delayFreeConjugate_apply]

private def circleEndGenerator (p : Packets x) (A : CollisionData) (d : Design c M)
    (out : Bool) (i : Piece) : Op x.H :=
  (-(if out then Complex.I else -Complex.I) / 2) •
    (P d i * delayPieceQuartic p A d i.1 i.2 * P d i)

private theorem circleEndGenerator_skew (p : Packets x) (A : CollisionData) (d : Design c M)
    (out : Bool) (i : Piece) : circleEndGenerator p A d out i ∈ skewAdjoint (Op x.H) := by
  let K := delayPieceQuartic p A d i.1 i.2
  have hK : star K = K := (delayMaskedQuartic_selfAdjoint p A d.windows i.1 _).star_eq
  have hP : star (P (x := x) d i) = P d i := (delayPna_selfAdjoint x d i.1 i.2).star_eq
  rw [skewAdjoint.mem_iff]
  change star ((-(if out then Complex.I else -Complex.I) / 2) • (P d i * K * P d i)) = _
  cases out <;> simp [circleEndGenerator, star_smul, star_mul, hP, hK, mul_assoc, neg_div, neg_smul, K]

private def circleEndPiece (p : Packets x) (A : CollisionData) (d : Design c M)
    (out : Bool) (s : ℝ) (i : Piece) : Op x.H := exp (s • circleEndGenerator p A d out i)

private theorem circleEndPiece_unitary (p : Packets x) (A : CollisionData) (d : Design c M)
    (out : Bool) (s : ℝ) (i : Piece) : circleEndPiece p A d out s i ∈ unitary (Op x.H) := by
  apply exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff, star_smul, star_trivial,
    skewAdjoint.mem_iff.mp (circleEndGenerator_skew p A d out i), smul_neg]

private theorem circleEndPiece_support (p : Packets x) (A : CollisionData) (d : Design c M)
    (out : Bool) (s : ℝ) (i : Piece) :
    P d i * circleEndPiece p A d out s i = circleEndPiece p A d out s i * P d i ∧
      (1 - P d i) * circleEndPiece p A d out s i = 1 - P d i := by
  let Y := s • circleEndGenerator p A d out i
  have hP : P (x := x) d i * P d i = P d i := ContinuousLinearMap.ext
    (delayPna_idempotent x d i.1 i.2)
  have h₁ : P d i * Y = Y := by
    simp only [Y, circleEndGenerator, mul_smul_comm, ← mul_assoc, hP]
  have h₂ : Y * P d i = Y := by
    simp only [Y, circleEndGenerator, smul_mul_assoc, mul_assoc, hP]
  have hc : Commute (P d i) Y := h₁.trans h₂.symm
  have hz : SemiconjBy (1 - P d i) Y 0 := by
    rw [SemiconjBy, sub_mul, one_mul, h₁, sub_self, zero_mul]
  change P d i * exp Y = exp Y * P d i ∧ (1 - P d i) * exp Y = 1 - P d i
  exact ⟨hc.exp_right.eq, by simpa only [exp_zero, one_mul] using hz.exp_right.eq⟩

/-- Signed half-quartic comparison for the full delayed circle mesh. -/
def delayCircleEndMesh (p : Packets x) (A : CollisionData) (d : Design c M)
    (out : Bool) (s : ℝ) : Unitary x.H x.H :=
  delayMeshUnitary d (circleEndPiece p A d out s) (circleEndPiece p A d out (-s))
    (circleEndPiece_unitary p A d out s) (circleEndPiece_unitary p A d out (-s))
    (circleEndPiece_support p A d out s) (circleEndPiece_support p A d out (-s))
    (fun i => by
      change exp (s • circleEndGenerator p A d out i) * exp ((-s) • circleEndGenerator p A d out i) = 1
      rw [neg_smul, ← exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel, exp_zero])

private theorem circleMeshPiece_free_tendsto (p : Packets x) (A : CollisionData) (d : Design c M)
    (ϑ : Cutoff) (out : Bool) (s : ℝ) (i : Piece) (v : x.H.E) :
    Tendsto (fun t => delayFreeConjugate x (circleMeshPiece p A d ϑ s i) t v) (times out)
      (𝓝 (circleEndPiece p A d out s i v)) := by
  obtain ⟨y, hy, ht⟩ := delayCircleEvolution_graph_tendsto p A d ϑ i.1 i.2 s 0 out v
  have hpow : x.F.energy.power 0 = x.F.energy.mult 1 := by
    unfold Spectrum.power
    congr 1
    funext e
    simp
  rw [hpow] at hy
  have he (t : ℝ) :
      y t = delayFreeConjugate x (circleMeshPiece p A d ϑ s i) t v -
        circleEndPiece p A d out s i v :=
    Spectral.graphUnique (hy t) (Spectral.graphOne x.F.energy _)
  have hh := ht.congr he
  simpa only [sub_add_cancel, zero_add] using hh.add
    (tendsto_const_nhds (x := circleEndPiece p A d out s i v))

/-- The full circle evolution has its signed comparison in every homogeneous energy graph.
The piece ratio is uniform over the mesh. -/
theorem delayCircleMesh_homogeneous_tendsto (p : Packets x) (A : CollisionData) (d : Design c M)
    (ϑ : Cutoff) (out : Bool) (s q : ℝ) {v w : x.H.E}
    (hw : Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) v w) :
    ∃ y : ℝ → x.H.E,
      (∀ t, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q))
        (x.F.free (-t) (delayCircleMesh p A d ϑ s (x.F.free t v)) -
          delayCircleEndMesh p A d out s v) (y t)) ∧
      Tendsto y (times out) (𝓝 0) := by
  let U := circleMeshPiece p A d ϑ s
  have hU (i : Piece) : U i ∈ unitary (Op x.H) :=
    delayCircleEvolution_unitary p A d ϑ i.1 i.2 s
  have hP (i : Piece) : P d i * U i = U i * P d i ∧ (1 - P d i) * U i = 1 - P d i :=
    delayCircleEvolution_piece p A d ϑ i.1 i.2 s
  obtain ⟨y, hy, ht⟩ := delayMeshIsometry_homogeneous_tendsto d
    (fun t i => delayFreeConjugate x (U i) t) (circleEndPiece p A d out s)
    (fun t i => delayFreeConjugate_mem_unitary t (U i) (hU i)) (circleEndPiece_unitary p A d out s)
    (fun t i => delayFreeConjugate_piece d i t (U i) (hP i)) (circleEndPiece_support p A d out s)
    q hw (circleMeshPiece_free_tendsto p A d ϑ out s)
  refine ⟨y, fun t => ?_, ht⟩
  change Graph _ (x.F.free (-t) (delayMeshIsometry d U hU hP (x.F.free t v)) - _) (y t)
  rw [delayMeshIsometry_free_conjugate d U hU hP]
  exact hy t

end QG.Scalar.Scattering
