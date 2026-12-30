import QG.Scalar.Scattering.Delay.DelayQuarticFree

/-! Self-adjointness and output support of the actual delay masks. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate Classical

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical.RadialDelay

variable {c : Constants} {x : Realized c}

open private positionCoord momentumCoord lpMultiplier closeWeight_bounds closeWeight_measurable
  from QG.Canonical.RadialDelay
open private lpMultiplier_ae from QG.Scalar.Scattering.Delay.DelayFockTransfer
open private delayMaskedQuartic_symmetric from QG.Scalar.Scattering.Delay.DelayMaskedQuartic

private theorem delayRealMultiplier_adjoint {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {b : Z → ℂ} (hb : IsBoundedBorel b) (h₁ : ∀ z, ‖b z‖ ≤ 1)
    (hreal : ∀ z, conj (b z) = b z) :
    (lpMultiplier (μ := μ) b hb h₁).adjoint = lpMultiplier (μ := μ) b hb h₁ := by
  apply ContinuousLinearMap.ext
  intro v
  refine ext_inner_left ℂ fun u => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [lpMultiplier_ae hb h₁ u, lpMultiplier_ae hb h₁ v] with z hu hv
  simp only [RCLike.inner_apply, hu, hv, Pi.mul_apply, map_mul, hreal]
  ring

private theorem delaySumAdjoint {ι : Type} [Fintype ι] {H : Hilbert}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : ι → H.E →L[ℂ] E) (B : E →L[ℂ] E) (hB : B.adjoint = B) :
    IsSelfAdjoint (∑ i, (F i).adjoint.comp (B.comp (F i))) := by
  change star (∑ i, (F i).adjoint.comp (B.comp (F i))) = _
  rw [star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, hB]
  rfl

theorem delayB_selfAdjoint (x : Realized c) (g : Bump) (n : ℕ) (D : ℝ) :
    IsSelfAdjoint (B x g n D) := by
  unfold B
  dsimp only
  refine delaySumAdjoint (positionCoord x) _ (delayRealMultiplier_adjoint _ _ fun z => ?_)
  exact Complex.conj_ofReal (closeWeight c g D z)

theorem delayPna_selfAdjoint (x : Realized c) {M : UpperMesh} (A : Design c M) (n : ℕ) (a : ℤ) :
    IsSelfAdjoint (Pna x A n a) := by
  unfold Pna
  dsimp only
  refine delaySumAdjoint (momentumCoord x) _ (delayRealMultiplier_adjoint _ _ fun z => ?_)
  by_cases hz : z ∈ pieceSet c A.windows n a <;> simp [Recognition.ind, hz]

theorem delayLna_selfAdjoint (x : Realized c) {M : UpperMesh} (A : Design c M) (n : ℕ) (a : ℤ) :
    IsSelfAdjoint (Lna x A n a) := by
  unfold Lna
  change star (_ * _ * _) = _
  rw [star_mul, star_mul, (delayPna_selfAdjoint x A n a).star_eq,
    (delayB_selfAdjoint x A.g n (A.D n)).star_eq, ← mul_assoc]

theorem delayPna_numberProjection (x : Realized c) {M : UpperMesh} (A : Design c M)
    (n : ℕ) (a : ℤ) (v : x.H.E) :
    x.F.number.P {(n : ℝ)} (Pna x A n a v) = Pna x A n a v := by
  let Q := x.F.number.P {(n : ℝ)}
  have hQ : Q.adjoint = Q := x.F.number.symm _ (measurableSet_singleton _)
  change Q (Pna x A n a v) = Pna x A n a v
  apply ext_inner_left ℂ
  intro w
  rw [← Q.adjoint_inner_left, hQ, delayPna_inner, delayPna_inner]
  apply Finset.sum_congr rfl
  intro s _
  apply integral_congr_ae
  filter_upwards [x.F.count {(n : ℝ)} (measurableSet_singleton _) n w] with p hp
  have hg : x.F.wave n (Q w) p = x.F.wave n w p := by simpa only [mem_singleton_iff, ite_true] using hp
  rw [hg]

theorem delayMaskedQuartic_selfAdjoint (p : Packets x) (A : CollisionData) (W : Windows)
    (m : ℕ) (D : ℝ) : IsSelfAdjoint (delayMaskedQuartic p A W m D) := by
  let K := delayMaskedQuartic p A W m D
  change K.adjoint = K
  apply ContinuousLinearMap.ext
  intro v
  refine ext_inner_left ℂ fun w => ?_
  rw [K.adjoint_inner_right]
  have hwr : ⟪v, K w⟫_ℂ = _ := delayMaskedQuartic_inner p A W m D w v
  have hvr : ⟪w, K v⟫_ℂ = _ := delayMaskedQuartic_inner p A W m D v w
  rw [← inner_conj_symm, hwr, hvr, liftElement_adjoint p (delayMaskedQuartic_symmetric A c W m), Complex.conj_conj]

end QG.Scalar.Scattering
