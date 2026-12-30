import QG.Scalar.Laboratory.Newton.Shear.NewtonThirdSymmetry
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalStability

/-! The weak Hessian and its chord variation for the quadratic energy plus
a Newton interaction. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Laboratory

open Scattering Geometry.Dirichlet
open private strongFree strongFree_hasFDerivAt weakPair_symmetric
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048

private abbrev E := ↥freeSpace

private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- A unit weak Hessian price and a first strong jet price along a chord
give the interaction bounds used by the physical stability estimate. -/
theorem newton_kernel_chord {p q b : E} {f : E → ℝ} {D : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∃ A B A' B' : ℝ,
      NewtonKernelJets 0 (q + s • (p - q)) f A B 1 ∧
      NewtonKernelJets 1 (q + s • (p - q)) f A' B' D) :
    NewtonEnergyChord (fun z => strongFree z + f z) p q b (D * ‖b‖) := by
  let d := p - q
  let line (s : ℝ) := q + s • d
  let F (z : E) := strongFree z + f z
  let H (z v w : E) := fderiv ℝ (fderiv ℝ f) z v w
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have hLine₀ : line 0 = q := by simp [line]
  obtain ⟨_, _, _, _, hJet₀, hJet₁⟩ := h 0 h₀
  have hf := hJet₀.value.smooth
  have hD := hJet₁.nonneg
  have hDerivF (z : E) : HasFDerivAt F
      (trialWeakPhasePair z + fderiv ℝ f z) z :=
    (strongFree_hasFDerivAt z).add ((hf.differentiable (by simp) z).hasFDerivAt)
  have hDerivEq : fderiv ℝ F = fun z => trialWeakPhasePair z + fderiv ℝ f z :=
    funext fun z => (hDerivF z).fderiv
  have hDeriv' (z : E) : HasFDerivAt (fderiv ℝ F)
      ((trialWeakPhasePair : E →L[ℝ] E →L[ℝ] ℝ) + fderiv ℝ (fderiv ℝ f) z) z := by
    rw [hDerivEq]
    have hd : ContDiff ℝ 1 (fderiv ℝ f) :=
      (contDiff_infty.mp hf 2).fderiv_right (by norm_num)
    exact trialWeakPhasePair.hasFDerivAt.add ((hd.differentiable (by norm_num) z).hasFDerivAt)
  have hH (z v w : E) : fderiv ℝ (fderiv ℝ F) z v w =
      trialWeakPhasePair v w + H z v w := by
    rw [(hDeriv' z).fderiv]
    rfl
  have hSymm (z v w : E) : H z v w = H z w v :=
    (contDiff_infty.mp hf 2).contDiffAt.isSymmSndFDerivAt (by norm_num) v w
  let g (s : ℝ) := H (line s) d b
  let price := (D * ‖b‖) * weakNorm d ^ 2
  have hLine (s : ℝ) : HasDerivAt line d s := by
    simpa only [line, one_smul] using ((hasDerivAt_id' s).smul_const d).const_add q
  have hg (s : ℝ) :
      HasDerivWithinAt g (fderiv ℝ (fun z => H z d d) (line s) b) (Icc 0 1) s := by
    have hDifferentiable := (hJet₀.second d b).smooth.differentiable (by simp) (line s)
    have hSwap : (fun z => H z d b) = fun z => H z b d :=
      funext fun z => hSymm z d b
    have hRotate : fderiv ℝ (fun z => H z d b) (line s) d =
        fderiv ℝ (fun z => H z d d) (line s) b := by
      rw [hSwap]
      exact newton_third_variation_swap hf (line s) d b d
    rw [← hRotate]
    exact (hDifferentiable.hasFDerivAt.comp_hasDerivAt_of_eq s (hLine s) rfl).hasDerivWithinAt
  have hBound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖fderiv ℝ (fun z => H z d d) (line s) b‖ ≤ price := by
    obtain ⟨_, _, _, _, _, hJet⟩ := h s hs
    have hTest := (hJet.second d d).bound 1 le_rfl
    rw [norm_iteratedFDeriv_one] at hTest
    calc
      _ ≤ ‖fderiv ℝ (fun z => H z d d) (line s)‖ * ‖b‖ :=
        (fderiv ℝ (fun z => H z d d) (line s)).le_opNorm b
      _ ≤ (D * weakNorm d * weakNorm d) * ‖b‖ :=
        mul_le_mul_of_nonneg_right hTest (norm_nonneg _)
      _ = price := by dsimp only [price]; ring
  change ∀ s ∈ Icc (0 : ℝ) 1,
    DifferentiableAt ℝ F (line s) ∧ DifferentiableAt ℝ (fderiv ℝ F) (line s) ∧
    (∀ v w, |fderiv ℝ (fderiv ℝ F) (line s) v w - trialWeakPhasePair v w| ≤
      weakNorm v * weakNorm w) ∧
    |fderiv ℝ (fderiv ℝ F) (line s) d b - fderiv ℝ (fderiv ℝ F) q b d| ≤ price
  intro s hs
  refine ⟨(hDerivF _).differentiableAt, (hDeriv' _).differentiableAt, ?_, ?_⟩
  · intro v w
    obtain ⟨_, _, _, _, hJet, _⟩ := h s hs
    have hTest := (hJet.second v w).bound 0 le_rfl
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, one_mul] at hTest
    rw [hH, add_sub_cancel_left]
    exact hTest
  · have hMean := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => hg t) hBound h₀ hs
    have hPrice : 0 ≤ price := mul_nonneg (mul_nonneg hD (norm_nonneg _)) (sq_nonneg _)
    have hSmall : ‖s - 0‖ ≤ 1 := by
      simpa only [sub_zero, Real.norm_eq_abs, abs_of_nonneg hs.1] using hs.2
    rw [hH, hH, weakPair_symmetric b d, hSymm q b d, add_sub_add_left_eq_sub]
    change |g s - H q d b| ≤ price
    rw [← hLine₀, ← show g 0 = H (line 0) d b from rfl, ← Real.norm_eq_abs]
    exact hMean.trans (mul_le_of_le_one_right hPrice hSmall)

end QG.Scalar.Laboratory
