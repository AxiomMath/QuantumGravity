import QG.Scalar.Fields.Newton.Angular.HighRowEstimate
import QG.Scalar.Geometry.Flow.ReadingJetWords

/-! The signed dyads are summed on a fixed live list. At a given point
both the word estimate and the two weak bounds depend only on the germ. -/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory Scattering Geometry.Dirichlet
open QG.Scalar.Geometry (x_zero xNorm_zero xNorm_nonneg xNorm_add_le x_add)
open private weakHilbert weakNorm weakNorm_nonneg
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

variable {m : ℕ} {y : Amp} {R A B : ℝ} {G H : E → E}

theorem HighRowWords.mono (h : HighRowWords m y A G) (hAB : A ≤ B) :
    HighRowWords m y B G := by
  obtain ⟨g,hg,hRep,hLow,hTop,hR⟩ := h
  have h := mul_le_mul_of_nonneg_right hAB (sq_nonneg (xNorm m y))
  refine ⟨g,hg,hRep,hLow.trans ?_,hTop.trans h,?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hAB (xNorm_nonneg m y)) (xNorm_nonneg 0 y)
  intro n hn a
  obtain ⟨l,hl,he,hr⟩ := hR hn a
  exact ⟨l,hl,he,hr.trans h⟩

theorem HighRowEstimate.mono (h : HighRowEstimate m y R A G) (hAB : A ≤ B) :
    HighRowEstimate m y R B G := by
  refine ⟨h.1.mono hAB,fun v => (h.2.1 v).trans ?_,fun u v => (h.2.2 u v).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hAB (xNorm_nonneg m y)) (weakNorm_nonneg _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAB
      (add_nonneg (mul_nonneg (sq_nonneg _) (weakNorm_nonneg _)) (norm_nonneg _)))
        (weakNorm_nonneg _)

theorem HighRowEstimate.congr (h : HighRowEstimate m y R A G)
    (he : G =ᶠ[𝓝 (newtonPoint y)] H) : HighRowEstimate m y R A H := by
  unfold HighRowEstimate HighRowWords at *
  rw [← he.self_of_nhds, ← he.fderiv_eq (𝕜 := ℝ), ← (he.iteratedFDeriv ℝ 2).self_of_nhds]
  exact h

theorem HighRowEstimate.zero (m : ℕ) (y : Amp) (R : ℝ) :
    HighRowEstimate m y R 0 (fun _ => 0) := by
  have hPoint : newtonPoint (0 : Amp) = 0 := by
    have h := newton_point_add (x_zero 2) (x_zero 2)
    rw [zero_add] at h
    exact (add_left_cancel (show newtonPoint 0 + newtonPoint 0 = newtonPoint 0 + 0 by
      rw [add_zero]; exact h.symm))
  have hWeak : weakNorm 0 = 0 := by simp only [weakNorm,map_zero,norm_zero]
  refine ⟨⟨0,x_zero,hPoint,by simp,by simp,?_⟩,?_,?_⟩
  · intro n hn a
    have hWord : spatialWord a 0 = 0 := by simpa only [zero_smul] using spatialWord_smul a 0 0
    have hv : vectorField 0 = 0 := by funext k i; simp [vectorField]
    refine ⟨0,x_zero,by simp [hPoint],?_⟩
    rw [hWord,sub_zero,hv,← xNorm_zero_eq_normAmp]
    simp
  · intro v
    simp [hWeak]
  · intro u v
    rw [iteratedFDeriv_succ_const]
    simp [hWeak]

private theorem vector_word_add {g h l k : Amp} (hg : SmoothEnergy g) (hh : SmoothEnergy h)
    (hl : SmoothEnergy l) (hk : SmoothEnergy k) {n : ℕ} (a : Fin n → Axis) :
    normAmp (vectorField (spatialWord a (g+h) - (l+k))) ≤
      normAmp (vectorField (spatialWord a g - l)) + normAmp (vectorField (spatialWord a h - k)) := by
  let u := spatialWord a g - l
  let v := spatialWord a h - k
  have hu : SmoothEnergy u := fun i => x_sub (smooth_spatialWord hg a i) (hl i)
  have hv : SmoothEnergy v := fun i => x_sub (smooth_spatialWord hh a i) (hk i)
  have he : vectorField (spatialWord a (g+h) - (l+k)) = vectorField u + vectorField v := by
    rw [spatialWord_add, add_sub_add_comm]
    funext p j
    simp only [vectorField, Pi.add_apply, mul_add, u, v]
  rw [he]
  simpa only [xNorm_zero_eq_normAmp] using xNorm_add_le
    (newton_vector_smooth hu 0) (newton_vector_smooth hv 0)

/-- The common energy scale lets the two dyads share a single
symmetrizer. Both linearizations are summed before estimating the error. -/
theorem HighRowEstimate.add (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    (g : HighRowEstimate m y R A G) (h : HighRowEstimate m y R B H) :
    HighRowEstimate m y R (A+B) (fun x => G x + H x) := by
  have hF := fderiv_fun_add (hG.differentiable (by simp) (newtonPoint y))
    (hH.differentiable (by simp) (newtonPoint y))
  have hWeak (x y : E) : weakNorm (x+y) ≤ weakNorm x + weakNorm y := by
    unfold weakNorm
    rw [map_add]
    exact norm_add_le _ _
  refine ⟨?_,?_,?_⟩
  · obtain ⟨u,hu,hU,hLow,hTop,hRem⟩ := g.1
    obtain ⟨v,hv,hV,hLow',hTop',hRem'⟩ := h.1
    refine ⟨u+v,fun i => x_add (hu i) (hv i),?_,?_,?_,?_⟩
    · rw [newton_point_add (hu 2) (hv 2),hU,hV]
    · rw [add_mul,add_mul]
      exact (xNorm_add_le (hu 0) (hv 0)).trans (add_le_add hLow hLow')
    · rw [add_mul]
      exact (xNorm_add_le (hu m) (hv m)).trans (add_le_add hTop hTop')
    intro n hn a
    obtain ⟨l,hl,he,hr⟩ := hRem hn a
    obtain ⟨k,hk,hk',hr'⟩ := hRem' hn a
    refine ⟨l+k,fun i => x_add (hl i) (hk i),?_,?_⟩
    · rw [newton_point_add (hl 2) (hk 2),he,hk',hF,add_apply]
    · rw [add_mul]
      exact (vector_word_add hu hv hl hk a).trans (add_le_add hr hr')
  · intro v
    rw [hF,add_apply,add_mul,add_mul]
    exact (hWeak _ _).trans (add_le_add (g.2.1 v) (h.2.1 v))
  · intro u v
    rw [fun_iteratedFDeriv_add_apply ((hG.of_le (by simp)).contDiffAt)
      ((hH.of_le (by simp)).contDiffAt), add_apply, add_mul, add_mul]
    exact (hWeak _ _).trans (add_le_add (g.2.2 u v) (h.2.2 u v))

/-- A scalar identity in a neighbourhood determines both variations
of its physical gradient, even at the edge of the mass window. -/
theorem high_gradient_germ {f g : E → ℝ} {x : E} (h : f =ᶠ[𝓝 x] g) :
    newtonGradient f =ᶠ[𝓝 x] newtonGradient g :=
  (h.fderiv (𝕜 := ℝ)).mono fun _ he => by rw [newtonGradient,newtonGradient,he]

theorem high_gradient_add {f g : E → ℝ} (hf : NewtonKernelPair f) (hg : NewtonKernelPair g) :
    newtonGradient (fun x => f x + g x) = fun x => newtonGradient f x + newtonGradient g x := by
  funext x
  apply newton_gradient_eq
  rw [map_add]
  exact (hf x).fun_add (hg x)

end QG.Scalar.Fields
