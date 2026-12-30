import QG.Geometry.Constraints.WeightedCharges

/-! Analytic germs of the energy and momentum densities on the weighted field spaces. -/

noncomputable section

open MeasureTheory

namespace QG.Geometry
open ScalarModel

namespace FieldBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : ℕ} {z : E → Fields} {p : E → Potentials} (H : FieldBounds s z p)

private theorem square_decay {f : E → Function3} (h : Decay 7 f) :
    Decay 14 (fun y x => f y x ^ 2) := by
  simpa only [pow_two] using (Decay.mul (d := 7) (e := 7) h h)

private theorem gradientSquare_decay {f : E → Function3} (hf : SobGerm (s+1) 0 false f) :
    Decay 14 (fun y x => gradientSquare (f y) x) := by
  unfold gradientSquare
  exact Decay.sum (u := fun (i : Axis) y x => partialD (f y) i x ^ 2)
    Finset.univ fun i _ => square_decay (f := diff i f) (hf.diff i).decay

include H

theorem free_decay : Decay 14 (fun y => (z y).freeDensity) := by
  have hq : Decay 14 (fun y x => ∑ i, ∑ j, gradientSquare ((z y).q i j) x) := by
    apply Decay.sum Finset.univ
    intro i _
    apply Decay.sum Finset.univ
    intro j _
    exact gradientSquare_decay (H.q i j)
  have hp : Decay 14 (fun y x => ∑ i, ∑ j, (z y).p i j x ^ 2) :=
    Decay.sum (u := fun i y x => ∑ j, (z y).p i j x ^ 2) Finset.univ fun i _ =>
      Decay.sum (u := fun j y x => (z y).p i j x ^ 2) Finset.univ fun j _ =>
        square_decay (f := fun y => (z y).p i j) (H.pTensor i j).decay
  have hphi := gradientSquare_decay H.phi
  have hpi := square_decay (f := fun y => (z y).pi) H.pi.decay
  unfold Fields.freeDensity
  simp only [div_eq_mul_inv]
  exact Decay.mul (d := 14) (e := 0) (((hq.add hphi).add hp).add hpi) (Decay.const _)

theorem translation_decay (i : Axis) : Decay 14 (fun y => (z y).translation i) := by
  unfold Fields.translation
  exact (H.pi.decay.mul (H.phi.diff i).decay).add
    (Decay.sum _ fun j _ => Decay.sum _ fun k _ =>
      (H.pTensor j k).decay.mul ((H.q j k).diff i).decay)

theorem charge_decay (c : Constants) (i : Axis) :
    Decay 14 (fun y => (z y).charge c (p y) i) := by
  have hD (j k : Axis) : Decay 7 (fun y => entryD ((z y).metric c (p y)) i j k) := by
    refine ((H.perturbation c j k).diff i).decay.congr (.of_forall fun y => ?_)
    funext x
    simp only [Geometry.diff, entryD, partialD, fderiv_sub_const]
  unfold Fields.charge
  exact (H.pi.decay.mul (H.phi.diff i).decay).add
    (Decay.sum _ fun j _ => Decay.sum _ fun k _ => (H.momentum c j k).decay.mul (hD j k))

theorem momentum_analytic : AnalyticAt ℝ (fun y => (z y).momentum3) 0 := by
  let L : (Axis → ℝ) →L[ℝ] Space3 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)).symm.toContinuousLinearMap
  have hA : AnalyticAt ℝ (fun y (i : Axis) => -∫ x, (z y).translation i x) 0 :=
    analyticAt_pi_iff.mpr fun i => ((H.translation_decay i).integral (by decide)).2.neg
  exact (L.analyticAt _).comp hA

end FieldBounds
end QG.Geometry
