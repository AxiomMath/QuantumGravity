import QG.Scalar.Fields.Peierls.WaitSecondVariation
import QG.Scalar.Laboratory.Newton.Flow.NewtonCorrectedGradient

/-! The quadratic response of the physical, inverse-sheared stationary gradient. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Interval

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering QG.Scalar.Laboratory
open Canonical.BH.RegularFlow Geometry.Dirichlet
open QG.Scalar.Geometry (coordinates_smul energy_ray_ball)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open private iteratedDeriv_two_eq from QG.Scalar.Fields.Peierls.WaitSecondVariation

private theorem ray_product_second {f : ℝ → Phase} (hf : ContDiffAt ℝ 2 f 0) :
    iteratedDeriv 2 (fun b : ℝ => b • f b) 0 = deriv f 0 + deriv f 0 := by
  have h : deriv (fun b : ℝ => b • f b) =ᶠ[𝓝 0] fun b => f b + b • deriv f b := by
    filter_upwards [hf.eventually (by simp)] with b hb
    simpa only [one_smul,add_comm] using! ((hasDerivAt_id' b).smul
      (hb.differentiableAt (by norm_num)).hasDerivAt).deriv
  have h₁ := (hf.differentiableAt (by norm_num)).hasDerivAt
  have h₂ := ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  rw [iteratedDeriv_two_eq,h.deriv_eq]
  simpa only [zero_smul,one_smul,zero_add] using!
    (h₁.add ((hasDerivAt_id' (0:ℝ)).smul h₂)).deriv

/-- Half the second differential on the physical subspace. The linear
part was already removed in trialEinsteinPhysicalGradient. -/
def broadResponseJet (c : Constants) (p : ↥freeSpace) : ↥freeSpace :=
  (2:ℝ)⁻¹ • iteratedFDeriv ℝ 2 (trialEinsteinPhysicalGradient c).gradient 0 (fun _ => p)

private local instance : CompleteSpace ↥freeSpace := freeSpace_closed.completeSpace_coe

private theorem ray_second {c : Constants} {p q : ↥freeSpace} :
    let P := fun b : ℝ => b • p + b • b • q
    iteratedDeriv 2 (fun b => ((trialEinsteinPhysicalGradient c).gradient (P b) : Phase)) 0 =
      ((iteratedFDeriv ℝ 2 (trialEinsteinPhysicalGradient c).gradient 0 (fun _ => p) : ↥freeSpace) :
        Phase) := by
  intro P
  let G := trialEinsteinPhysicalGradient c
  have h₀ : P 0 = 0 := by simp only [P,zero_smul,zero_add]
  have hP : ContDiffAt ℝ 2 P 0 :=
    (contDiffAt_id.smul contDiffAt_const).add (contDiffAt_id.smul (contDiffAt_id.smul contDiffAt_const))
  have hd : HasDerivAt P p 0 := by
    simpa only [P,one_smul,zero_smul,add_zero] using!
      (((hasDerivAt_id' (0:ℝ)).smul_const p).add
        ((hasDerivAt_id' (0:ℝ)).smul ((hasDerivAt_id' (0:ℝ)).smul_const q)))
  have hG : ContDiffAt ℝ 2 G.gradient (P 0) := h₀.symm ▸ G.analytic.contDiffAt
  have hF : ContDiffAt ℝ 2 (G.gradient ∘ P) 0 := hG.comp 0 hP
  have hSub : iteratedDeriv 2 (freeSpace.subtypeL ∘ (G.gradient ∘ P)) 0 =
      freeSpace.subtypeL (iteratedDeriv 2 (G.gradient ∘ P) 0) := by
    unfold iteratedDeriv
    rw [freeSpace.subtypeL.iteratedFDeriv_comp_left hF le_rfl]
    rfl
  rw [iteratedDeriv_vcomp_two hG hP,hd.deriv,h₀,G.linearization,
    zero_apply,add_zero] at hSub
  exact hSub

/-- The quadratic term of the registered gradient has two shear
corrections, one from the centre and one from the inverse adjoint. -/
theorem broad_response_ray {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
    {y : Amp} (hy : X 2 y) :
    let p := coordinates 2 y
    (broadResponseJet c (trialStrongPoint hy) : Phase) =
      (2:ℝ)⁻¹ • iteratedDeriv 2 (fun b : ℝ => coordinates 2 (e.grad (b • y))) 0 -
        (trialEinsteinStrongShear c p p + trialEinsteinStrongAdjoint c p p) := by
  intro p
  let B := trialEinsteinStrongShear c
  let A := trialEinsteinStrongAdjoint c
  let z := trialStrongPoint hy
  obtain ⟨_,_,hCentre⟩ := newton_strong_centre c
  have hB : B p p ∈ freeSpace := by
    have h := coordinates_mem_freeSpace (hCentre hy).1
    rw [(hCentre hy).2.1] at h
    exact (freeSpace.add_mem_iff_right (coordinates_mem_freeSpace hy)).mp h
  let q : ↥freeSpace := ⟨B p p,hB⟩
  let P := fun b : ℝ => b • z + b • b • q
  obtain ⟨G,hG,heq,hid⟩ := vacuum_gradient_extension e
  let J := fun b : ℝ => G (b • p)
  have hJ : ContDiffAt ℝ 2 J 0 := by
    have hG' : ContDiffAt ℝ 2 G ((0:ℝ) • p) := by rw [zero_smul]; exact hG.contDiffAt
    exact hG'.comp 0 (contDiffAt_id.smul contDiffAt_const)
  have hdJ : HasDerivAt J p 0 := by
    have hg : DifferentiableAt ℝ G ((0:ℝ) • p) := by rw [zero_smul]; exact hG.differentiableAt
    simpa only [J,Function.comp_def,one_smul,zero_smul,hid p z.property] using
      (hg.hasFDerivAt.comp_hasDerivAt (0:ℝ) ((hasDerivAt_id' (0:ℝ)).smul_const p))
  let f := fun b : ℝ => p + b • B p p + A p (J b)
  have hf : ContDiffAt ℝ 2 f 0 :=
    (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)).add
      ((A p).contDiff.contDiffAt.comp 0 hJ)
  have hdf : deriv f 0 = B p p + A p p := by
    simpa only [f,Function.comp_def,one_smul,zero_add] using!
      (((hasDerivAt_const (0:ℝ) p).add ((hasDerivAt_id' (0:ℝ)).smul_const (B p p))).add
        ((A p).hasFDerivAt.comp_hasDerivAt (0:ℝ) hdJ)).deriv
  obtain ⟨r,hr,hre,hAgree⟩ := newton_corrected_gradient e
  have hSmall : ∀ᶠ b : ℝ in 𝓝 0, inBall r (b • y) := by
    have hz : inBall r 0 := ⟨Geometry.x_zero _, by simpa using hr⟩
    simpa only [zero_add] using energy_ray_ball hz hy
  have hRay : J =ᶠ[𝓝 0] fun b => coordinates 2 (e.grad (b • y)) := by
    filter_upwards [hSmall] with b hb
    dsimp only [J,p]
    rw [← coordinates_smul b hy,heq _ ⟨hb.1,hb.2.trans_le hre⟩]
  have hEq : (fun b => ((trialEinsteinPhysicalGradient c).gradient (P b) : Phase)) =ᶠ[𝓝 0]
      fun b => J b - b • f b := by
    filter_upwards [hSmall,hRay] with b hb hj
    have hX := (hCentre hb.1).1
    have hp : trialStrongPoint hX = P b := by
      apply Subtype.ext
      change coordinates 2 (newtonStrongCentre c (b • y)) = b • p + b • b • B p p
      rw [(hCentre hb.1).2.1,coordinates_smul b hy]
      simp only [map_smul,smul_apply,p,B]
    have hh := hAgree hb hX
    dsimp only at hh
    rw [hp,← hj,coordinates_smul b hy,map_smul,smul_apply] at hh
    change _ + (b • p + b • b • B p p) = J b - b • A p (J b) at hh
    rw [eq_sub_of_add_eq hh]
    dsimp only [f]
    rw [smul_add,smul_add]
    abel
  have hSecond := hEq.iteratedDeriv_eq 2
  have hProd : ContDiffAt ℝ 2 (fun b : ℝ => b • f b) 0 := contDiffAt_id.smul hf
  rw [ray_second (p := z) (q := q) (c := c),iteratedDeriv_fun_sub hJ hProd,
    ray_product_second hf,hdf,hRay.iteratedDeriv_eq] at hSecond
  unfold broadResponseJet
  rw [Submodule.coe_smul_of_tower, hSecond,smul_sub,← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

end QG.Scalar.Dynamics.Radiation
