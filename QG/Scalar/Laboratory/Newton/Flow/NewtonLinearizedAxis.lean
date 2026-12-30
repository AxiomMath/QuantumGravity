import QG.Scalar.Laboratory.Newton.Flow.NewtonSpatialChain

/-! Spatial differentiation of the linearized physical gradient on the free phase. -/

noncomputable section

open Filter
open scoped ContDiff

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Canonical.BH.RegularFlow Geometry.Dirichlet
open private projectFree translate_orbit_eq from QG.Scalar.Laboratory.Newton.Flow.NewtonPhaseTranslation
open private translate_at_zero from QG.Scalar.Geometry.Dirichlet.SpatialGenerator

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

/-- The Hessian is equivariant under simultaneous translation of the
base point and the direction. -/
theorem newton_linearization_translate {f : E → ℝ} (hf : NewtonKernelPair f)
    (hSmooth : ContDiff ℝ ∞ (newtonGradient f)) (hInvariant : ∀ b x, f (newtonTranslate b x) = f x)
    (b : Space3) (x u : E) :
    fderiv ℝ (newtonGradient f) (newtonTranslate b x) (newtonTranslate b u) =
      newtonTranslate b (fderiv ℝ (newtonGradient f) x u) := by
  have hDiff := (contDiff_infty.mp hSmooth 1).differentiable (by norm_num)
  have hLeft := (hDiff (newtonTranslate b x)).hasFDerivAt.comp x (newtonTranslate b).hasFDerivAt
  have hRight := (newtonTranslate b).hasFDerivAt.comp x (hDiff x).hasFDerivAt
  have hEq : newtonGradient f ∘ newtonTranslate b = newtonTranslate b ∘ newtonGradient f :=
    funext fun z => newton_gradient_translate hf hInvariant b z
  rw [hEq] at hLeft
  exact DFunLike.congr_fun (hLeft.unique hRight) u

private theorem linearization_orbit_eq {f : E → ℝ} (hf : NewtonKernelPair f)
    (hSmooth : ContDiff ℝ ∞ (newtonGradient f)) (hInvariant : ∀ b x, f (newtonTranslate b x) = f x)
    (x u : E) :
    (fun b => newtonTranslate b (fderiv ℝ (newtonGradient f) x u)) =
      (fun b => fderiv ℝ (newtonGradient f) (newtonTranslate b x) (newtonTranslate b u)) :=
  funext fun b => (newton_linearization_translate hf hSmooth hInvariant b x u).symm

/-- The linearized gradient on smooth base and direction has all energy
orders in every order-two representative. -/
theorem newton_linearization_smooth_energy {f : E → ℝ} (hf : NewtonKernelPair f)
    (hSmooth : ContDiff ℝ ∞ (newtonGradient f)) (hInvariant : ∀ b x, f (newtonTranslate b x) = f x)
    {y v l : Amp} (hy : SmoothEnergy y) (hv : SmoothEnergy v) (hl : X 2 l)
    (hRep : trialStrongPoint hl =
      fderiv ℝ (newtonGradient f) (trialStrongPoint (hy 2)) (trialStrongPoint (hv 2))) :
    SmoothEnergy l := by
  let x := trialStrongPoint (hy 2)
  let u := trialStrongPoint (hv 2)
  have hCoords : (fun b : Space3 => coordinates 2 (DS.translate b l)) =
      freeSpace.subtypeL ∘ (fun b => newtonTranslate b (fderiv ℝ (newtonGradient f) x u)) := by
    funext b
    exact congrArg Subtype.val
      ((newtonTranslate_apply b hl).symm.trans (congrArg (newtonTranslate b) hRep))
  have hD : ContDiff ℝ ∞ (fderiv ℝ (newtonGradient f)) :=
    hSmooth.fderiv_right (m := ∞) (by simp)
  have hOrbit : ContDiff ℝ ∞ (fun b : Space3 => coordinates 2 (DS.translate b l)) := by
    rw [hCoords, linearization_orbit_eq hf hSmooth hInvariant]
    exact freeSpace.subtypeL.contDiff.comp
      ((hD.comp (newton_translate_contDiff hy)).clm_apply (newton_translate_contDiff hv))
  exact smoothEnergy_of_spatialWord fun n a =>
    (spatialWord_of_contDiff hl (contDiff_infty.mp hOrbit) a).1

/-- The linearization at a smooth base in a smooth direction admits
a smooth energy representative. -/
theorem newton_linearization_smooth_rep {f : E → ℝ} (hf : NewtonKernelPair f)
    (hSmooth : ContDiff ℝ ∞ (newtonGradient f)) (hInvariant : ∀ b x, f (newtonTranslate b x) = f x)
    {y v : Amp} (hy : SmoothEnergy y) (hv : SmoothEnergy v) :
    ∃ l : Amp, ∃ hl : SmoothEnergy l, trialStrongPoint (hl 2) =
      fderiv ℝ (newtonGradient f) (trialStrongPoint (hy 2)) (trialStrongPoint (hv 2)) := by
  let z := fderiv ℝ (newtonGradient f) (trialStrongPoint (hy 2)) (trialStrongPoint (hv 2))
  obtain ⟨l, hl, hCoords⟩ := freeSpace_realize z.property
  have hRep : trialStrongPoint hl = z := Subtype.ext hCoords
  exact ⟨l, newton_linearization_smooth_energy hf hSmooth hInvariant hy hv hl hRep, hRep⟩

private theorem translate_axis_hasDerivAt {y : Amp} (hy : SmoothEnergy y) (j : Axis) :
    HasDerivAt (fun t : ℝ => newtonTranslate (t • axis j) (trialStrongPoint (hy 2)))
      (trialStrongPoint (spatialAxis_smooth 2 j hy).1) 0 := by
  have hAxis := spatialAxis_smooth 2 j hy
  have hOrbit : (fun t : ℝ => newtonTranslate (t • axis j) (trialStrongPoint (hy 2))) =
      projectFree ∘ (fun t : ℝ => coordinates 2 (DS.translate (t • axis j) y)) :=
    funext fun t => congrFun (translate_orbit_eq (hy 2)) (t • axis j)
  have hPoint : projectFree (coordinates 2 (spatialAxis j y)) = trialStrongPoint hAxis.1 :=
    Subtype.ext (freeProjection_eq hAxis.1)
  rw [hOrbit, ← hPoint]
  exact projectFree.hasFDerivAt.comp_hasDerivAt 0 hAxis.2

private theorem translate_axis_at_zero {y : Amp} (hy : X 2 y) (j : Axis) :
    newtonTranslate ((0 : ℝ) • axis j) (trialStrongPoint hy) = trialStrongPoint hy := by
  rw [zero_smul, newtonTranslate_apply]
  exact Subtype.ext (congrArg (coordinates 2) (translate_at_zero y))

/-- The spatial derivative of the linearization differentiates its base
through the second gradient derivative and its direction through the Hessian. -/
theorem newton_linearization_spatialAxis {f : E → ℝ} (hf : NewtonKernelPair f)
    (hSmooth : ContDiff ℝ ∞ (newtonGradient f)) (hInvariant : ∀ b x, f (newtonTranslate b x) = f x)
    {y v l : Amp} (hy : SmoothEnergy y) (hv : SmoothEnergy v) (hl : SmoothEnergy l)
    (hRep : trialStrongPoint (hl 2) =
      fderiv ℝ (newtonGradient f) (trialStrongPoint (hy 2)) (trialStrongPoint (hv 2))) (j : Axis) :
    let x := trialStrongPoint (hy 2)
    trialStrongPoint (spatialAxis_smooth 2 j hl).1 =
      iteratedFDeriv ℝ 2 (newtonGradient f) x
        ![trialStrongPoint (spatialAxis_smooth 2 j hy).1, trialStrongPoint (hv 2)] +
        fderiv ℝ (newtonGradient f) x (trialStrongPoint (spatialAxis_smooth 2 j hv).1) := by
  let G := newtonGradient f
  let x := trialStrongPoint (hy 2)
  let u := trialStrongPoint (hv 2)
  have hD : ContDiff ℝ ∞ (fderiv ℝ G) := hSmooth.fderiv_right (m := ∞) (by simp)
  have hDiff := (contDiff_infty.mp hD 1).differentiable (by norm_num) (trialStrongPoint (hy 2))
  have hBase := hDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (translate_axis_hasDerivAt hy j) (translate_axis_at_zero (hy 2) j).symm
  have hProduct := hBase.clm_apply (translate_axis_hasDerivAt hv j)
  have hOrbit : (fun t : ℝ => newtonTranslate (t • axis j) (trialStrongPoint (hl 2))) =
      (fun t : ℝ => fderiv ℝ G (newtonTranslate (t • axis j) x) (newtonTranslate (t • axis j) u)) := by
    rw [hRep]
    exact funext fun t => congrFun (linearization_orbit_eq hf hSmooth hInvariant x u) (t • axis j)
  have hLinearized := translate_axis_hasDerivAt hl j
  rw [hOrbit] at hLinearized
  have hEq := hLinearized.unique hProduct
  simp only [Function.comp_apply, translate_axis_at_zero] at hEq
  dsimp only
  rw [iteratedFDeriv_two_apply]
  exact hEq

end QG.Scalar.Laboratory
