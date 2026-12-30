import QG.Scalar.Scattering.Radial.RadialMotionCore
import QG.Scalar.Scattering.UpperClock.Operators.FittedRoundedSymmetryCalculus
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountAverage
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexPlateauWindow
import QG.Spectral.Continuous

/-! Real motion through either one of the two ordered spectral averages.
The antiunitary action reverses both phase parameters. The inserted
factor i stays with the generator throughout the calculation. -/

noncomputable section

open Filter Set MeasureTheory
open scoped InnerProductSpace ContDiff

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering Witness Canonical.RadialDelay
open Recognition QG.Spectral
open scoped ComplexConjugate
open private boundedAdd boundedSmul from QG.Spectral.Continuous

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {x : Realized c} (M : RadialMotion)

private def time (M : RadialMotion) (s : ℝ) : ℝ :=
  match M with
  | .mate => -s
  | _ => s

private theorem action_scalar (z : ℂ) (v : x.H.E) :
    M.act x (z • v) = M.scalar z • M.act x v := by
  apply ext_inner_left ℂ
  intro w
  obtain ⟨u, rfl⟩ := M.act_surjective x w
  rw [M.inner_act, inner_smul_right, map_mul, inner_smul_right, M.inner_act]

private theorem phase (A : Spectrum x.H)
    (ha : ∀ s, MeasurableSet s → Function.Commute (A.P s) (M.act x))
    (t : ℝ) (v : x.H.E) :
    M.act x (A.bounded (wave t) v) = A.bounded (wave (time M t)) (M.act x v) := by
  let a (e : ℝ) := (wave t e).re
  let b (e : ℝ) := (wave t e).im
  let f (e : ℝ) := (a e : ℂ)
  let g (e : ℝ) := (b e : ℂ)
  have hf : IsBoundedBorel f := by
    refine ⟨by unfold f a wave; fun_prop, 1, fun e => ?_⟩
    simpa only [f, a, Complex.norm_real, Real.norm_eq_abs] using
      (Complex.abs_re_le_norm (wave t e)).trans (waveNorm t e).le
  have hg : IsBoundedBorel g := by
    refine ⟨by unfold g b wave; fun_prop, 1, fun e => ?_⟩
    simpa only [g, b, Complex.norm_real, Real.norm_eq_abs] using
      (Complex.abs_im_le_norm (wave t e)).trans (waveNorm t e).le
  have hr (s : Set ℝ) (hs : MeasurableSet s) :
      Function.Commute (A.P s) (M.realAction x) := by
    intro u
    rw [M.realAction_apply, M.realAction_apply, ha s hs u]
  have hc (r : ℝ → ℝ) (h : IsBoundedBorel (fun e => (r e : ℂ))) :
      M.act x (A.bounded (fun e => (r e : ℂ)) v) =
        A.bounded (fun e => (r e : ℂ)) (M.act x v) := by
    simpa only [M.realAction_apply] using
      (FittedRoundedSymmetry.bounded_real_commutes (M.realAction x) A hr h v).symm
  have h₀ : wave t = f + Complex.I • g := by
    funext e
    change wave t e = ((wave t e).re : ℂ) + Complex.I * ((wave t e).im : ℂ)
    rw [mul_comm, Complex.re_add_im]
  have h₁ : wave (time M t) = f + M.scalar Complex.I • g := by
    funext e
    have he : wave (time M t) e = M.scalar (wave t e) := by
      cases M <;> first | rfl | exact congrFun (waveNeg t) e
    rw [he, h₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
    exact congrArg₂ (· + ·) (M.scalar_real (a e))
      (congrArg (M.scalar Complex.I * ·) (M.scalar_real (b e)))
  rw [h₀, h₁, boundedAdd A hf (bbSmul _ hg), boundedAdd A hf (bbSmul _ hg),
    boundedSmul A _ hg, boundedSmul A _ hg, M.act_add, action_scalar, hc a hf, hc b hg]

private theorem average_apply (A : Spectrum x.H) (w : ℝ) (T : Op x.H) (v : x.H.E) :
    (Complex.I • relativeEntry_countAverage A w T wickVertexPlateauWindow_integrable :
      Op x.H) v =
    ∫ t, wickVertexPlateauWindow t • A.bounded (wave (t/w))
      ((Complex.I • T : Op x.H) (A.bounded (wave (-t/w)) v)) := by
  rw [smul_apply, relativeEntry_countAverage_apply, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [smul_apply, map_smul, smul_comm Complex.I]

/-- The actual plateau window is real and even. No evenness of a
particle amplitude is required at this step. -/
theorem average_motion (A : Spectrum x.H)
    (ha : ∀ s, MeasurableSet s → Function.Commute (A.P s) (M.act x))
    (w : ℝ) (T : Op x.H) (ht : Function.Commute (Complex.I • T : Op x.H) (M.act x)) :
    Function.Commute (Complex.I • relativeEntry_countAverage A w T
      wickVertexPlateauWindow_integrable : Op x.H) (M.act x) := by
  intro v
  let f (u : x.H.E) (t : ℝ) := wickVertexPlateauWindow t • A.bounded (wave (t/w))
    ((Complex.I • T : Op x.H) (A.bounded (wave (-t/w)) u))
  have hmap : M.act x (∫ t, f v t) = ∫ t, M.act x (f v t) := by
    rw [← funext (M.realAction_apply x)]
    exact ((M.realAction x).toLinearIsometry.integral_comp_comm (μ := volume) (f v)).symm
  have hh (t : ℝ) : M.act x (f v t) = f (M.act x v) (time M t) := by
    have hψ : M.scalar (wickVertexPlateauWindow t) = wickVertexPlateauWindow (time M t) := by
      cases M <;> try rfl
      exact (wickVertexPlateauWindow_real t).trans (wickVertexPlateauWindow_even t).symm
    have h₁ : time M (t/w) = time M t / w := by cases M <;> simp [time, neg_div]
    have h₂ : time M (-t/w) = -time M t / w := by cases M <;> simp [time, neg_div]
    unfold f
    rw [action_scalar, hψ, phase M A ha, ← ht _, phase M A ha, h₁, h₂]
  rw [average_apply, average_apply]
  change (∫ t, f (M.act x v) t) = M.act x (∫ t, f v t)
  rw [hmap]
  simp_rw [hh]
  cases M <;> first | rfl | exact (integral_neg_eq_self _ volume).symm

end QG.Scalar.Integration.RegisteredSplitting
