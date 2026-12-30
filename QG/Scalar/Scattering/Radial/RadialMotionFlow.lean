import QG.Scalar.Scattering.Radial.RadialMotionCore
import QG.Canonical.RadialGroup
import Mathlib.Analysis.Calculus.MeanValue

/-! Equivariance of a radial flow from its finite matrix entries.
The derivative is taken in the real group parameter for all actions. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Scalar.Scattering.RadialMotion
open ScalarModel Canonical.RadialGroup

variable {c : Constants} {x : Realized c} (U : Flow x)

private theorem transported_derivative {v w : x.H.E}
    (h : HasDerivAt (fun r => U.run r v) w 0) (t : ℝ) :
    HasDerivAt (fun r => U.run r (U.run t v)) (U.run t w) 0 := by
  have he := ((unitaryOp (U.run t)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  change HasDerivAt (fun r => U.run t (U.run r v)) (U.run t w) 0 at he
  exact he.congr_of_eventuallyEq (by
    filter_upwards with r
    rw [← U.group,← U.group,add_comm])

private theorem derivative_at {v w : x.H.E}
    (h : HasDerivAt (fun r => U.run r v) w 0) (t : ℝ) :
    HasDerivAt (fun r => U.run r v) (U.run t w) t := by
  have he := (transported_derivative U h t).scomp_of_eq t
    ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  simpa only [Function.comp_def,one_smul,← U.group,sub_add_cancel] using he

private theorem constant_norm {f g : ℝ → x.H.E}
    (h : ∀ t, HasDerivAt f (g t) t)
    (hU : ∀ t, HasDerivAt (fun r => U.run r (f t)) (g t) 0) (t : ℝ) :
    ⟪f t,f t⟫_ℂ = ⟪f 0,f 0⟫_ℂ := by
  have hd (s : ℝ) : HasDerivAt (fun r => ⟪f r,f r⟫_ℂ) 0 s := by
    have he := (hU s).inner ℂ (hU s)
    simp only [U.zero,LinearIsometryEquiv.inner_map_map] at he
    have hz := he.unique (hasDerivAt_const (0 : ℝ) ⟪f s,f s⟫_ℂ)
    exact hz ▸ (h s).inner ℂ (h s)
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0

/-- It suffices to compare any two readable entries on the original and
transformed inputs. This requires no prior derivative law off the core. -/
theorem flow_commute (S : RadialMotion)
    {form : ℕ → x.H.E → x.H.E → ℂ → Prop} (he : U.entries form)
    (h : ∀ N D u v a b, boundedEnergy x D u → boundedEnergy x D v →
      finiteCount x N u → finiteCount x N v → form N u v a →
      form N (S.act x u) (S.act x v) b → b = S.scalar a)
    (t : ℝ) (v : x.H.E) :
    U.run t (S.act x v) = S.act x (U.run t v) := by
  let G (u y : x.H.E) := HasDerivAt (fun r => U.run r u) y 0
  have hg : ∀ u y, G u y → G (S.act x u) (S.act x y) := by
    refine S.graph_map G U.core U.closed ?_
    intro N D u w y z hu hw hn hm hy hz
    exact h N D u w _ _ hu hw hn hm (he N D u w y hu hw hn hm hy)
      (he N D _ _ z (S.energy hu) (S.energy hw) (S.count hn) (S.count hm) hz)
  have eq : (fun u => U.run t (S.act x u)) = (fun u => S.act x (U.run t u)) := by
    refine Continuous.ext_on (dense_collisionCore x)
      ((U.run t).continuous.comp (S.continuous_act x))
      ((S.continuous_act x).comp (U.run t).continuous) ?_
    intro u hu
    obtain ⟨y,hy⟩ := U.core u hu
    let f (r : ℝ) := U.run r (S.act x u) - S.act x (U.run r u)
    let g (r : ℝ) := U.run r (S.act x y) - S.act x (U.run r y)
    have hd (s : ℝ) : HasDerivAt f (g s) s := by
      have ha := (S.realAction x).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
        (derivative_at U hy s)
      change HasDerivAt (fun r => S.realAction x (U.run r u)) (S.realAction x (U.run s y)) s at ha
      simp only [realAction_apply] at ha
      exact (derivative_at U (hg u y hy) s).sub ha
    have horbit (s : ℝ) : HasDerivAt (fun r => U.run r (f s)) (g s) 0 := by
      have hw := (transported_derivative U (hg u y hy) s).sub
        (hg _ _ (transported_derivative U hy s))
      simpa only [f,g,map_sub,Pi.sub_def] using hw
    have hn := constant_norm U hd horbit t
    have hzero : f 0 = 0 := by simp only [f,U.zero,sub_self]
    rw [hzero,inner_zero_left] at hn
    exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp hn)
  exact congrFun eq v

end QG.Scalar.Scattering.RadialMotion
