import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMomentum
import QG.Scalar.BlackHoles.Microscopic.Emission.EmissionBanks
import QG.Canonical.BlackHoles.LateRanges
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! Physical momentum support of the full late block, including both signs and the
additional multiplicity. The full-bin geometric support is the input from the high-clock
placement (Volume I, Volume I). -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition
open scoped InnerProductSpace
open QG.Scalar.Binding

namespace QG.Scalar.Microscopic

variable {c : Constants} {x : Realized c}

private def momentumCoordinates : Four → Space3 :=
  fun q => (c.length / c.hbar) • q.2

private theorem momentumCoordinates_measurable :
    Measurable (momentumCoordinates (c := c)) := by
  unfold momentumCoordinates
  fun_prop

private def momentumSpectral (x : Realized c) : Spectral x.H Space3 :=
  (marginal x.F.charge (momentumCoordinates_measurable (c := c))).spectral

private theorem momentum_char (x : Realized c) (v : x.H.E) (t : Space3) :
    charFun ((momentumSpectral x).law v) t =
      ⟪v, x.F.charge.bounded (character c.hbar (0, (-c.length) • t)) v⟫_ℂ := by
  let f : Space3 → ℂ := fun p => Complex.exp ((↑⟪p,t⟫_ℝ : ℂ) * Complex.I)
  have hf : IsBoundedBorel f := by
    refine ⟨by unfold f; fun_prop, 1, ?_⟩
    intro p
    exact (Complex.norm_exp_ofReal_mul_I _).le
  have heq : f ∘ momentumCoordinates (c := c) =
      character c.hbar (0, (-c.length) • t) := by
    funext p
    dsimp [f, momentumCoordinates, character]
    simp only [zero_mul, zero_sub, real_inner_smul_left, neg_mul, neg_neg]
    have he : (c.length / c.hbar) * ⟪p.2,t⟫_ℝ = (c.length * ⟪t,p.2⟫_ℝ) / c.hbar := by
      rw [real_inner_comm p.2 t]
      ring
    rw [he, mul_comm _ Complex.I]
  calc
    charFun ((momentumSpectral x).law v) t =
        ⟪v, (momentumSpectral x).bounded f v⟫_ℂ := (boundedDiag _ hf v).symm
    _ = _ := by
      rw [momentumSpectral, marginalBounded _ (momentumCoordinates_measurable (c := c)) hf, heq]

/-- Intertwining spatial translation phases implies intertwining every
measurable physical momentum event, via uniqueness of the finite scalar laws. -/
theorem momentumCut_equivariant (U : Unitary x.H x.H)
    (hU : x.θ.boundary.symmetry.equivariant U) {A : Set Space3}
    (hA : MeasurableSet A) (v : x.H.E) :
    U (RowMomentum.cut x A v) = RowMomentum.cut x A (U v) := by
  let S := momentumSpectral x
  have hLaw (w : x.H.E) : S.law (U w) = S.law w := by
    let := S.finite (U w)
    let := S.finite w
    apply Measure.ext_of_charFun
    funext t
    change charFun ((momentumSpectral x).law (U w)) t =
      charFun ((momentumSpectral x).law w) t
    rw [momentum_char, momentum_char, ← hU.2.2.2.1, U.inner_map_map]
  change U (S.P A v) = S.P A (U v)
  rw [← boundedInd S hA]
  exact (transferBounded hLaw (indBB hA) v).symm

theorem momentumCut_of_subset {A B : Set Space3} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : A ⊆ B) {v : x.H.E}
    (hv : RowMomentum.cut x A v = v) : RowMomentum.cut x B v = v := by
  let S := momentumSpectral x
  change S.P A v = v at hv
  change S.P B v = v
  have h : S.P B * S.P A = S.P A := by
    rw [← S.inter B A hB hA, inter_eq_right.mpr hAB]
  calc
    S.P B v = S.P B (S.P A v) := congrArg _ hv.symm
    _ = v := (DFunLike.congr_fun h v).trans hv

/-- Any full physical momentum support of the high-clock bins restricts
to the late block, without imposing either wave's admission tests. -/
theorem lateBlock_momentumCut {f : Factors x} {J : ℝ} (D : Canonical.BH.HighClock x f J)
    (j : ℕ) {A : Set Space3} (hA : MeasurableSet A)
    (hPut : D.s.floor ≤ j → ∀ u, RowMomentum.cut x A (D.put j u) = D.put j u)
    (v : x.H.E) :
    RowMomentum.cut x A (QG.Canonical.LateRanges.lateBlock D j v) =
      QG.Canonical.LateRanges.lateBlock D j v := by
  have hp : x.θ.boundary.symmetry.equivariant f.placement := f.symmetries _ (by simp)
  have hb : x.θ.boundary.symmetry.equivariant f.binding := f.symmetries _ (by simp)
  unfold QG.Canonical.LateRanges.lateBlock
  split
  · rename_i hj
    let u := (D.join j).right.pull (D.line.X.P {z | 3 * Δ D.s j < |z|})
      ((D.put j).toContinuousLinearMap.adjoint (f.placement (f.binding v)))
    let U := (f.binding.trans f.placement).symm
    change RowMomentum.cut x A (U (D.put j u)) = U (D.put j u)
    apply U.symm.injective
    change f.placement (f.binding (RowMomentum.cut x A (U (D.put j u)))) =
      U.symm (U (D.put j u))
    rw [momentumCut_equivariant f.binding hb hA, momentumCut_equivariant f.placement hp hA]
    exact (congrArg _ (U.symm_apply_apply (D.put j u))).trans
      ((hPut hj u).trans (U.symm_apply_apply (D.put j u)).symm)
  · exact map_zero _

/-- Both exact reserve balls contain all of the full late clock at the
momentum radius of the high placement. -/
theorem lateBlock_emissionBall {f : Factors x} {J : ℝ} (D : Canonical.BH.HighClock x f J)
    (i : EmissionBanks.Key)
    (hPut : D.s.floor ≤ i.2 → ∀ u,
      RowMomentum.cut x (Metric.closedBall 0 (r i.2 / 50)) (D.put i.2 u) = D.put i.2 u)
    (v : x.H.E) :
    RowMomentum.cut x (Metric.ball 0 (EmissionBanks.radius i))
      (QG.Canonical.LateRanges.lateBlock D i.2 v) =
      QG.Canonical.LateRanges.lateBlock D i.2 v :=
  momentumCut_of_subset Metric.isClosed_closedBall.measurableSet Metric.isOpen_ball.measurableSet
    (EmissionBanks.closedClockBall_subset i)
    (lateBlock_momentumCut D i.2 Metric.isClosed_closedBall.measurableSet hPut v)

end QG.Scalar.Microscopic
