import QG.Scalar.Scattering.Delay.DelayCircleMeshLimit

/-! Cancellation against a supported skew active generator with the signed comparison. The
active generator and its limit are explicit inputs. -/

noncomputable section

open Filter NormedSpace ContinuousLinearMap
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical.RadialDelay Canonical.LogMass

variable {c : Constants} {x : Realized c} {M : UpperMesh}

open private Piece P circleMeshPiece delayMeshIsometry_inverse correction from QG.Scalar.Scattering.Delay.DelayMeshUnitary
open private delayFreeConjugate_mem_unitary delayFreeConjugate_piece
  delayMeshIsometry_free_conjugate circleEndGenerator circleEndPiece circleMeshPiece_free_tendsto
  from QG.Scalar.Scattering.Delay.DelayCircleMeshLimit
open private delayStrongExp delayConjugateExp from QG.Scalar.Scattering.Delay.DelayStrongExponential
open private delayFreeConjugate_bound tendsto_apply_uniformly_bounded
  from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich

local instance : NormedAlgebra ℚ (Op x.H) := NormedAlgebra.restrictScalars ℚ ℂ (Op x.H)

private theorem delaySupported_exp (P X : Op x.H) (h : P * X = X ∧ X * P = X) :
    P * exp X = exp X * P ∧ (1 - P) * exp X = 1 - P := by
  have hc : Commute P X := h.1.trans h.2.symm
  have hz : SemiconjBy (1 - P) X 0 := by
    rw [SemiconjBy, sub_mul, one_mul, h.1, sub_self, zero_mul]
  exact ⟨hc.exp_right.eq, by simpa only [exp_zero, one_mul] using hz.exp_right.eq⟩

private theorem delaySupported_product (P U V : Op x.H)
    (hU : P * U = U * P ∧ (1 - P) * U = 1 - P)
    (hV : P * V = V * P ∧ (1 - P) * V = 1 - P) :
    P * (U * V) = U * V * P ∧ (1 - P) * (U * V) = 1 - P := by
  constructor
  · exact (show Commute P U from hU.1).mul_right (show Commute P V from hV.1)
  · rw [← mul_assoc, hU.2, hV.2]

private def delayPulsePiece (p : Packets x) (A : CollisionData) (d : Design c M) (ϑ : Cutoff)
    (X : Piece → Op x.H) (inverse : Bool) (i : Piece) : Op x.H :=
  if inverse then exp (-X i) * circleMeshPiece p A d ϑ 1 i
  else circleMeshPiece p A d ϑ (-1) i * exp (X i)

private theorem delayPulsePiece_unitary (p : Packets x) (A : CollisionData) (d : Design c M)
    (ϑ : Cutoff) (X : Piece → Op x.H) (hX : ∀ i, X i ∈ skewAdjoint (Op x.H))
    (inverse : Bool) (i : Piece) :
    delayPulsePiece p A d ϑ X inverse i ∈ unitary (Op x.H) := by
  have hneg : -X i ∈ skewAdjoint (Op x.H) := by
    rw [skewAdjoint.mem_iff, star_neg, skewAdjoint.mem_iff.mp (hX i)]
  cases inverse
  · exact (unitary (Op x.H)).mul_mem
      (delayCircleEvolution_unitary p A d ϑ i.1 i.2 (-1))
      (exp_mem_unitary_of_mem_skewAdjoint (hX i))
  · exact (unitary (Op x.H)).mul_mem
      (exp_mem_unitary_of_mem_skewAdjoint hneg)
      (delayCircleEvolution_unitary p A d ϑ i.1 i.2 1)

private theorem delayPulsePiece_support (p : Packets x) (A : CollisionData) (d : Design c M)
    (ϑ : Cutoff) (X : Piece → Op x.H) (hX : ∀ i, P d i * X i = X i ∧ X i * P d i = X i)
    (inverse : Bool) (i : Piece) :
    let U := delayPulsePiece p A d ϑ X inverse i
    P d i * U = U * P d i ∧ (1 - P d i) * U = 1 - P d i := by
  cases inverse
  · exact delaySupported_product _ _ _ (delayCircleEvolution_piece p A d ϑ i.1 i.2 (-1))
      (delaySupported_exp _ _ (hX i))
  · have hneg : P d i * -X i = -X i ∧ -X i * P d i = -X i := by
      simpa only [mul_neg, neg_mul, neg_inj] using hX i
    exact delaySupported_product _ _ _ (delaySupported_exp _ _ hneg)
      (delayCircleEvolution_piece p A d ϑ i.1 i.2 1)

private theorem delayExp_cancel (X : Op x.H) : exp X * exp (-X) = 1 := by
  rw [← exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel, exp_zero]

private theorem delayCircleMeshPiece_opp (p : Packets x) (A : CollisionData) (d : Design c M)
    (ϑ : Cutoff) (s : ℝ) (i : Piece) :
    circleMeshPiece p A d ϑ s i * circleMeshPiece p A d ϑ (-s) i = 1 := by
  simpa only [circleMeshPiece, neg_smul] using
    delayExp_cancel (s • delayCircleGenerator p A d ϑ i.1 i.2)

private theorem delayPulsePiece_inverse (p : Packets x) (A : CollisionData) (d : Design c M)
    (ϑ : Cutoff) (X : Piece → Op x.H) (inverse : Bool) (i : Piece) :
    delayPulsePiece p A d ϑ X inverse i * delayPulsePiece p A d ϑ X (!inverse) i = 1 := by
  cases inverse
  · change (circleMeshPiece p A d ϑ (-1) i * exp (X i)) *
      (exp (-X i) * circleMeshPiece p A d ϑ 1 i) = 1
    rw [mul_assoc, ← mul_assoc (exp (X i)), delayExp_cancel, one_mul]
    simpa only [neg_neg] using delayCircleMeshPiece_opp p A d ϑ (-1) i
  · change (exp (-X i) * circleMeshPiece p A d ϑ 1 i) *
      (circleMeshPiece p A d ϑ (-1) i * exp (X i)) = 1
    rw [mul_assoc, ← mul_assoc (circleMeshPiece p A d ϑ 1 i),
      delayCircleMeshPiece_opp, one_mul]
    simpa only [neg_neg] using delayExp_cancel (-X i)

/-- The ordered product of the two piece exponentials, or its inverse,
assembled on the logarithmic mesh. -/
def delayPulseMesh (p : Packets x) (A : CollisionData) (d : Design c M) (ϑ : Cutoff)
    (X : ℕ × ℤ → Op x.H) (hX : ∀ i, X i ∈ skewAdjoint (Op x.H))
    (hP : ∀ i, P d i * X i = X i ∧ X i * P d i = X i) (inverse : Bool) :
    Unitary x.H x.H :=
  delayMeshUnitary d (delayPulsePiece p A d ϑ X inverse) (delayPulsePiece p A d ϑ X (!inverse))
    (delayPulsePiece_unitary p A d ϑ X hX inverse)
    (delayPulsePiece_unitary p A d ϑ X hX (!inverse))
    (delayPulsePiece_support p A d ϑ X hP inverse)
    (delayPulsePiece_support p A d ϑ X hP (!inverse))
    (delayPulsePiece_inverse p A d ϑ X inverse)

theorem delayPulseMesh_inverse (p : Packets x) (A : CollisionData) (d : Design c M) (ϑ : Cutoff)
    (X : ℕ × ℤ → Op x.H) (hX : ∀ i, X i ∈ skewAdjoint (Op x.H))
    (hP : ∀ i, P d i * X i = X i ∧ X i * P d i = X i) (inverse : Bool) :
    (delayPulseMesh p A d ϑ X hX hP inverse).symm = delayPulseMesh p A d ϑ X hX hP (!inverse) := by
  ext v
  apply (delayPulseMesh p A d ϑ X hX hP inverse).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (delayMeshIsometry_inverse d (delayPulsePiece p A d ϑ X (!inverse))
    (delayPulsePiece p A d ϑ X inverse)
    (delayPulsePiece_unitary p A d ϑ X hX (!inverse))
    (delayPulsePiece_unitary p A d ϑ X hX inverse)
    (delayPulsePiece_support p A d ϑ X hP (!inverse))
    (delayPulsePiece_support p A d ϑ X hP inverse)
    (delayPulsePiece_inverse p A d ϑ X inverse) v).symm

theorem delayPulseMesh_homogeneousGraph (p : Packets x) (A : CollisionData) (d : Design c M)
    (ϑ : Cutoff) (X : ℕ × ℤ → Op x.H) (hX : ∀ i, X i ∈ skewAdjoint (Op x.H))
    (hP : ∀ i, P d i * X i = X i ∧ X i * P d i = X i)
    (inverse : Bool) (q : ℝ) {v w : x.H.E}
    (hw : Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) v w) :
    ∃ y, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q))
      (delayPulseMesh p A d ϑ X hX hP inverse v) y :=
  ⟨_, delayMeshIsometry_homogeneousGraph d (delayPulsePiece p A d ϑ X inverse)
    (delayPulsePiece_unitary p A d ϑ X hX inverse)
    (delayPulsePiece_support p A d ϑ X hP inverse) q hw⟩

private theorem delayFreeConjugate_product (U V : Op x.H) (t : ℝ) (v : x.H.E) :
    delayFreeConjugate x (U * V) t v =
      delayFreeConjugate x U t (delayFreeConjugate x V t v) := by
  simp only [delayFreeConjugate_apply, mul_apply_eq_comp, delay_free_cancel]

private theorem delayFreeConjugate_neg (X : Op x.H) (t : ℝ) :
    delayFreeConjugate x (-X) t = -delayFreeConjugate x X t := by
  simp only [delayFreeConjugate, mul_neg, neg_mul]

private theorem delayExp_free_tendsto (X Y : Op x.H) {l : Filter ℝ}
    (h : ∀ v, Tendsto (fun t => delayFreeConjugate x X t v) l (𝓝 (Y v))) (v : x.H.E) :
    Tendsto (fun t => delayFreeConjugate x (exp X) t v) l (𝓝 (exp Y v)) := by
  simp only [delayConjugateExp]
  exact delayStrongExp (fun t => opNorm_le_bound _ (norm_nonneg _) (delayFreeConjugate_bound x X t)) h v

private theorem delayPulsePiece_free_tendsto (p : Packets x) (A : CollisionData)
    (d : Design c M) (ϑ : Cutoff) (X : Piece → Op x.H) (out inverse : Bool) (i : Piece)
    (h : ∀ v, Tendsto (fun t => delayFreeConjugate x (X i) t v) (times out)
      (𝓝 (circleEndGenerator p A d out i v))) (v : x.H.E) :
    Tendsto (fun t => delayFreeConjugate x (delayPulsePiece p A d ϑ X inverse i) t v)
      (times out) (𝓝 v) := by
  let Y := circleEndGenerator p A d out i
  have hc (s : ℝ) (w : x.H.E) :
      Tendsto (fun t => delayFreeConjugate x (circleMeshPiece p A d ϑ s i) t w)
        (times out) (𝓝 (exp (s • Y) w)) :=
    circleMeshPiece_free_tendsto p A d ϑ out s i w
  have hn (w : x.H.E) :
      Tendsto (fun t => delayFreeConjugate x (-X i) t w) (times out) (𝓝 ((-Y) w)) := by
    simpa only [delayFreeConjugate_neg, neg_apply] using (h w).neg
  cases inverse
  · simp only [delayPulsePiece, Bool.false_eq_true, ite_false, delayFreeConjugate_product]
    have ht := tendsto_apply_uniformly_bounded
      (delayFreeConjugate_bound x (circleMeshPiece p A d ϑ (-1) i))
      (delayExp_free_tendsto _ Y h v) (hc (-1) (exp Y v))
    have he : exp ((-1 : ℝ) • Y) (exp Y v) = v := by
      rw [neg_smul, one_smul, ← mul_apply_eq_comp,
        show exp (-Y) * exp Y = 1 by simpa only [neg_neg] using delayExp_cancel (-Y),
        one_apply_eq_self]
    rwa [he] at ht
  · simp only [delayPulsePiece, ite_true, delayFreeConjugate_product]
    have ht := tendsto_apply_uniformly_bounded (delayFreeConjugate_bound x (exp (-X i)))
      (hc 1 v) (delayExp_free_tendsto _ (-Y) hn (exp ((1 : ℝ) • Y) v))
    have he : exp (-Y) (exp ((1 : ℝ) • Y) v) = v := by
      rw [one_smul, ← mul_apply_eq_comp,
        show exp (-Y) * exp Y = 1 by simpa only [neg_neg] using delayExp_cancel (-Y),
        one_apply_eq_self]
    rwa [he] at ht

/-- When the bounded active generator has the signed half-quartic
comparison on each piece, the ordered pulse and its inverse converge
to the identity in every real homogeneous energy graph. -/
theorem delayPulseMesh_homogeneous_tendsto (p : Packets x) (A : CollisionData)
    (d : Design c M) (ϑ : Cutoff) (X : ℕ × ℤ → Op x.H)
    (hX : ∀ i, X i ∈ skewAdjoint (Op x.H))
    (hP : ∀ i, P d i * X i = X i ∧ X i * P d i = X i)
    (out inverse : Bool) (q : ℝ) {v w : x.H.E}
    (hw : Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) v w)
    (h : ∀ i (v : x.H.E), Tendsto (fun t => delayFreeConjugate x (X i) t v) (times out)
      (𝓝 (circleEndGenerator p A d out i v))) :
    ∃ y : ℝ → x.H.E,
      (∀ t, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q))
        (x.F.free (-t) (delayPulseMesh p A d ϑ X hX hP inverse (x.F.free t v)) - v) (y t)) ∧
      Tendsto y (times out) (𝓝 0) := by
  let U := delayPulsePiece p A d ϑ X inverse
  have hU := delayPulsePiece_unitary p A d ϑ X hX inverse
  have hS := delayPulsePiece_support p A d ϑ X hP inverse
  have h1U (i : Piece) : (1 : Op x.H) ∈ unitary (Op x.H) := (unitary (Op x.H)).one_mem
  have h1P (i : Piece) : P (x := x) d i * (1 : Op x.H) = 1 * P d i ∧
      (1 - P d i) * (1 : Op x.H) = 1 - P d i := by simp
  have h1 : delayMeshIsometry d (fun _ => (1 : Op x.H)) h1U h1P v = v := by
    simp [delayMeshIsometry_apply, correction]
  obtain ⟨y, hy, ht⟩ := delayMeshIsometry_homogeneous_tendsto d
    (fun t i => delayFreeConjugate x (U i) t) (fun _ => 1)
    (fun t i => delayFreeConjugate_mem_unitary t (U i) (hU i)) h1U
    (fun t i => delayFreeConjugate_piece d i t (U i) (hS i)) h1P
    q hw (fun i v => by simpa only [one_apply_eq_self] using
      delayPulsePiece_free_tendsto p A d ϑ X out inverse i (h i) v)
  refine ⟨y, fun t => ?_, ht⟩
  change Graph _ (x.F.free (-t) (delayMeshIsometry d U hU hS (x.F.free t v)) - v) (y t)
  rw [delayMeshIsometry_free_conjugate d U hU hS]
  simpa only [h1] using hy t

end QG.Scalar.Scattering
