import QG.Geometry.Constraints.TranslateEquations

/-! Local uniqueness transfers smooth dependence on translated test data
to spatial smoothness of the solved potentials. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Geometry
open ScalarModel

private theorem smooth_of_smooth_translation {s m : ℕ} {u : Unknown s} {f : Function3}
    (eval : Space3 → Unknown s →L[ℝ] ℝ)
    (he : ∀ x y, eval y (translatePotential x u) = f (y+x))
    (hs : ContDiffAt ℝ m (fun x => translatePotential x u) 0) : ContDiff ℝ m f := by
  refine contDiff_iff_contDiffAt.mpr fun y => ?_
  have ht : ContDiffAt ℝ m (fun x => f (y+x)) 0 :=
    ((eval y).contDiff.contDiffAt.fun_comp 0 hs).congr_of_eventuallyEq
      (Eventually.of_forall fun x => (he x y).symm)
  have hback : ContDiffAt ℝ m (fun x : Space3 => -y+x) y :=
    contDiffAt_const.add contDiffAt_id
  have ht' : ContDiffAt ℝ m (fun x => f (y+x)) (-y+y) := by simpa using ht
  simpa only [← add_assoc, add_neg_cancel, zero_add] using ht'.fun_comp y hback

set_option synthInstance.maxSize 512 in
theorem spatial_bootstrap {s : ℕ} {c : Constants} {S : FreeData s → Unknown s}
    (ha : AnalyticAt ℝ S 0) (hz : S 0 = 0)
    (he : ∀ᶠ z in 𝓝 0, Equations c (readData z) (readPotential (S z)))
    (hu : ∀ᶠ p : Coupled s in 𝓝 0,
      Equations c (readData p.1) (readPotential p.2) → p.2 = S p.1) :
    ∀ᶠ Z : FreeData s in 𝓝 0, ∀ z : Label, includeLabel s z = Z →
      (∀ m : ℕ, ContDiff ℝ m (readPotential (S Z)).u) ∧
        (∀ i (m : ℕ), ContDiff ℝ m ((readPotential (S Z)).Y i)) := by
  have hgraph : ContinuousAt (fun Z => (Z, S Z)) (0 : FreeData s) :=
    continuousAt_id.prodMk ha.continuousAt
  have hzero : ((0 : FreeData s), S 0) = (0 : Coupled s) := by
    rw [hz]
    rfl
  have huGraph : ∀ᶠ Z : FreeData s in 𝓝 0, ∀ᶠ p : Coupled s in 𝓝 (Z, S Z),
      Equations c (readData p.1) (readPotential p.2) → p.2 = S p.1 :=
    hgraph.tendsto.eventually (by simpa only [hzero] using hu.eventually_nhds)
  filter_upwards [ha.eventually_analyticAt, he, huGraph] with Z hA hE hU
  rintro z rfl
  let Z := includeLabel s z
  have hpair : ContinuousAt (fun x => (translateData x Z, translatePotential x (S Z))) 0 :=
    (smooth_translateData s z 0).continuous.continuousAt.prodMk
      (continuous_translatePotential (S Z)).continuousAt
  have huShift : ∀ᶠ x : Space3 in 𝓝 0,
      Equations c (readData (translateData x Z)) (readPotential (translatePotential x (S Z))) →
        translatePotential x (S Z) = S (translateData x Z) :=
    hpair.tendsto.eventually (by simpa only [translateData_zero, translatePotential_zero] using hU)
  have hshift : (fun x => translatePotential x (S Z)) =ᶠ[𝓝 0]
      (fun x => S (translateData x Z)) := by
    filter_upwards [huShift] with x hx
    exact hx (hE.translate x)
  have horbit (m : ℕ) : ContDiffAt ℝ m (fun x => translatePotential x (S Z)) 0 := by
    have hOuter : ContDiffAt ℝ m S (translateData 0 Z) := by
      simpa only [translateData_zero] using hA.contDiffAt
    exact (hOuter.fun_comp 0 (smooth_translateData s z m).contDiffAt).congr_of_eventuallyEq hshift
  constructor
  · intro m
    refine smooth_of_smooth_translation
      (fun y => sobEval (s+2) 0 y ∘L ContinuousLinearMap.fst ℝ _ _) ?_ (horbit m)
    intro x y
    exact sobValue_shift (s+2) 0 (S Z).1 x y
  · intro i m
    refine smooth_of_smooth_translation
      (fun y => sobEval (s+2) 0 y ∘L ContinuousLinearMap.proj i ∘L ContinuousLinearMap.snd ℝ _ _)
      ?_ (horbit m)
    intro x y
    exact sobValue_shift (s+2) 0 ((S Z).2 i) x y

end QG.Geometry
