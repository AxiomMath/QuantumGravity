import QG.Scalar.Geometry.Flow.WordEnergy
import QG.Scalar.Geometry.Dirichlet.WeakJets
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! Spatial differentiation of the physical Hessian and the ordered-word
remainder in the commuted equation. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

private def phaseFactor (x : Space3) (k : Space3) : ℂ := cis (-⟪k, x⟫_ℝ)

private theorem phaseFactor_memLp (x : Space3) : MemLp (phaseFactor x) ∞ volume := by
  apply memLp_top_of_bound (C := 1)
  · apply Measurable.aestronglyMeasurable
    unfold phaseFactor cis
    fun_prop
  · exact .of_forall fun k => (Complex.norm_exp_I_mul_ofReal (-⟪k, x⟫_ℝ)).le

private def translateMap (x : Space3) : Phase →L[ℝ] Phase :=
  let M := (ContinuousLinearMap.lsmul ℝ ℂ (E := ℂ)).holderL volume ∞ 2 2
    ((phaseFactor_memLp x).toLp (phaseFactor x))
  ContinuousLinearMap.pi (fun i : Component => M ∘L ContinuousLinearMap.proj i)

private theorem coordinates_ae {m : ℕ} {y : Amp} (hy : X m y) (i : Component) :
    ⇑(coordinates m y i) =ᵐ[volume] fun k => xWeight m y k i := by
  simp only [coordinates, dite_eq_left (hy.1 i)]
  exact (hy.1 i).coeFn_toLp

private theorem translateMap_coordinates (x : Space3) {m : ℕ} {y : Amp} (hy : X m y) :
    translateMap x (coordinates m y) = coordinates m (DS.translate x y) := by
  funext i
  let w := (phaseFactor_memLp x).toLp (phaseFactor x)
  have hm : ⇑(translateMap x (coordinates m y) i) =ᵐ[volume]
      fun k => w k • coordinates m y i k :=
    (ContinuousLinearMap.lsmul ℝ ℂ (E := ℂ)).coeFn_holder w (coordinates m y i)
  apply Lp.ext
  filter_upwards [hm, (phaseFactor_memLp x).coeFn_toLp, coordinates_ae hy i,
    coordinates_ae (X_translate hy x) i] with k h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  simp only [phaseFactor, xWeight, weightedAmp, DS.translate, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  ring

private theorem translate_ray (x : Space3) (y v : Amp) (t : ℝ) :
    DS.translate x (y + t • v) = DS.translate x y + t • DS.translate x v := by
  funext k i
  simp only [DS.translate, Pi.smul_apply, Pi.add_apply, Complex.real_smul, smul_eq_mul]
  ring

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)

private theorem grad_ray_hasDerivAt {y v : Amp} (hy : inBall G.radius y) (hv : X 2 v) :
    HasDerivAt (fun t : ℝ => coordinates 2 (G.grad (y + t • v)))
      (coordinates 2 (G.linearization y v)) 0 := by
  let P := physicalRiesz ∘ G.load
  have ha : AnalyticAt ℝ P (coordinates 2 y) :=
    (physicalRiesz.analyticAt _).comp (G.analytic _ (G.coordinates_mem hy))
  have hline : HasDerivAt (fun t : ℝ => coordinates 2 y + t • coordinates 2 v) (coordinates 2 v) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (coordinates 2 v)).const_add (coordinates 2 y)
  rw [G.coordinates_linearization hy]
  simpa only [grad, coordinates_loadAmplitude, coordinates_add hy.1 (x_smul _ hv), coordinates_smul _ hv,
    P, Function.comp_def]
    using ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)

/-- The physical linearized gradient is covariant under simultaneous
translation of its base and direction. -/
theorem linearization_translate {y v : Amp} (hy : inBall G.radius y) (hv : X 2 v) (x : Space3) :
    G.linearization (DS.translate x y) (DS.translate x v) =ᵐ[volume]
      DS.translate x (G.linearization y v) := by
  have hyx : inBall G.radius (DS.translate x y) :=
    ⟨X_translate hy.1 x, by rw [xNorm_translate]; exact hy.2⟩
  have hl := G.grad_ray_hasDerivAt hyx (X_translate hv x)
  have hr := (translateMap x).hasFDerivAt.comp_hasDerivAt 0 (G.grad_ray_hasDerivAt hy hv)
  rw [translateMap_coordinates x (G.linearization_X y v)] at hr
  apply SmallBranch.ae_eq_of_coordinates_eq (G.linearization_X _ _) (X_translate (G.linearization_X _ _) _)
  apply hl.unique (hr.congr_of_eventuallyEq ?_)
  filter_upwards [energy_ray_ball hy hv] with t ht
  change coordinates 2 (G.grad (DS.translate x y + t • DS.translate x v)) =
    translateMap x (coordinates 2 (G.grad (y + t • v)))
  rw [← translate_ray, translateMap_coordinates x (G.grad_X _)]
  apply SmallBranch.coordinates_congr (G.grad_X _) (X_translate (G.grad_X _) _)
  simpa only [neg_neg] using G.grad_translate ht (-x)

/-- Spatial differentiation of the linearized gradient includes both the
derivative in its base point and the derivative of its direction. -/
theorem linearization_spatialAxis {y v : Amp} (hy : inBall G.radius y)
    (hyS : SmoothEnergy y) (hvS : SmoothEnergy v) (j : Axis) :
    X 2 (spatialAxis j (G.linearization y v)) ∧
      spatialAxis j (G.linearization y v) =ᵐ[volume]
        G.jet y ![spatialAxis j y, v] + G.linearization y (spatialAxis j v) := by
  let Ty := fun t : ℝ => DS.translate (t • axis j) y
  let Tv := fun t : ℝ => DS.translate (t • axis j) v
  let P := physicalRiesz ∘ G.load
  have h0 (u : Amp) : DS.translate ((0 : ℝ) • axis j) u = u := by
    funext k
    simp [DS.translate, cis]
  have hP : AnalyticAt ℝ P (coordinates 2 y) :=
    (physicalRiesz.analyticAt _).comp (G.analytic _ (G.coordinates_mem hy))
  have hD := hP.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (spatialAxis_smooth 2 j hyS).2 (congrArg (coordinates 2) (h0 y)).symm
  have h := hD.clm_apply (spatialAxis_smooth 2 j hvS).2
  simp only [Function.comp_apply, h0] at h
  have he (t : ℝ) :
      fderiv ℝ P (coordinates 2 (Ty t)) (coordinates 2 (Tv t)) =
        coordinates 2 (DS.translate (t • axis j) (G.linearization y v)) := by
    have hb : inBall G.radius (Ty t) :=
      ⟨X_translate hy.1 _, by dsimp [Ty]; rw [xNorm_translate]; exact hy.2⟩
    rw [← G.coordinates_linearization hb]
    exact SmallBranch.coordinates_congr (G.linearization_X _ _) (X_translate (G.linearization_X _ _) _)
      (G.linearization_translate hy (hvS 2) (t • axis j))
  obtain ⟨hx, hd⟩ := spatialAxis_of_hasDerivAt 2 j (G.linearization_X y v)
    (h.congr_of_eventuallyEq (Eventually.of_forall fun t => (he t).symm))
  have hsum : X 2 (G.jet y ![spatialAxis j y, v] + G.linearization y (spatialAxis j v)) :=
    x_add (G.jet_X _ _) (G.linearization_X _ _)
  refine ⟨hx, SmallBranch.ae_eq_of_coordinates_eq hx hsum ?_⟩
  rw [coordinates_add (G.jet_X _ _) (G.linearization_X _ _), G.coordinates_jet hy,
    G.coordinates_linearization hy, iteratedFDeriv_two_apply, ← hd]
  rfl

private theorem spatialAxis_sub (j : Axis) (y v : Amp) :
    spatialAxis j (y - v) = spatialAxis j y - spatialAxis j v := by
  funext k i
  simp only [spatialAxis, Pi.sub_apply]
  ring

/-- Differentiating the ordered-word remainder adds the next spatial
direction and subtracts the derivative of the physical Hessian. -/
theorem wordRemainder_axis {n : ℕ} {y : Amp} (hy : inBall G.radius y) (hs : SmoothEnergy y)
    (a : Fin n → Axis) (j : Axis) :
    spatialAxis j (G.wordRemainder a y) =ᵐ[volume]
      G.wordRemainder (Fin.cons j a) y - G.jet y ![spatialAxis j y, spatialWord a y] := by
  have hv : SmoothEnergy (spatialWord a y) := fun m => (spatialWord_bound m a (hs (m + n))).1
  filter_upwards [(G.linearization_spatialAxis hy hs hv j).2] with k hk
  simp only [wordRemainder, spatialAxis_sub, spatialWord_cons, Pi.sub_apply, hk, Pi.add_apply]
  abel

end PhaseGradient

end QG.Scalar.Geometry.Dirichlet
