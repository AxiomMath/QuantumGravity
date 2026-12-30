import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitHessianMoving
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitHigherUniform
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitScreenOrderRep
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitScreenUpgrade

/-! `sp:II:dy:fit-theorem`. The first-order residual tends to zero uniformly on a signed
interval of positive limiting mass. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical.BH.RegularFlow
open private trialScreen from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

private abbrev E := ↥freeSpace

/-- Translation invariance and the two mixed weak jets give the
uniform order-two bound needed for the signed amplitude residual. -/
theorem orbit_hessian_uniform {c : Constants} {a r T K : ℝ} {u : Amp} {q : ℝ → Amp}
    (ref : OrbitReference c a r T u q) (hr : 0 < r) (hK : 0 ≤ K)
    {V : ℕ → E → ℝ} (hV : ∀ᶠ n in atTop, OrbitTrackingJets r K (V n))
    (hInv : ∀ᶠ n in atTop, ∀ b x, V n (newtonTranslate b x) = V n x)
    {y : ℕ → ℝ → Amp}
    (hSize : ∀ᶠ n in atTop, ∀ s, |s| ≤ T → SmoothEnergy (y n s) ∧ xNorm 6 (y n s) ≤ r/2)
    (hTrack : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s, |s| ≤ T → normAmp (y n s - q s) ≤ ε)
    (hSecond : ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ s, |s| ≤ T → ∀ v w,
      NewtonJets 2 (newtonPoint (y n s)) (fun p => fderiv ℝ (fderiv ℝ (V n)) p v w)
        (C * weakNorm v * weakNorm w))
    {z D : ℝ → Amp} (hz : ∀ s ∈ Icc (-T) T, SmoothEnergy (z s))
    (hBound : ∃ M ≥ (0:ℝ), ∀ s ∈ Icc (-T) T, xNorm 6 (z s) ≤ M)
    (hcz : ContinuousOn (coordinates 2 ∘ z) (Icc (-T) T))
    (hD : ∀ s ∈ Icc (-T) T, X 2 (D s)) (hc : ContinuousOn (coordinates 2 ∘ D) (Icc (-T) T))
    (hFixed : ∀ s ∈ Icc (-T) T,
      Tendsto (fun n => weakHilbert (newtonPoint (z s) +
        fderiv ℝ (newtonGradient (V n)) (newtonPoint (q s)) (newtonPoint (z s))))
          atTop (𝓝 (weakHilbert (newtonPoint (D s)))))
    {W : ℕ → ℝ → Amp} (hW : ∀ᶠ n in atTop, ∀ s ∈ Icc (-T) T,
      SmoothEnergy (W n s) ∧ newtonPoint (W n s) = newtonPoint (z s) +
        fderiv ℝ (newtonGradient (V n)) (newtonPoint (y n s)) (newtonPoint (z s))) :
    ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc (-T) T, xNorm 1 (D s - W n s) ≤ ε := by
  obtain ⟨C,hC,hJet⟩ := hSecond
  obtain ⟨M,hM,hOrder⟩ := hBound
  obtain ⟨N,_,bound⟩ := orbit_screen_order_rep hC (hM.trans (le_max_left M (r/2)))
  have hStrong : ∀ᶠ n in atTop, ∀ s ∈ Icc (-T) T, X 2 (W n s) ∧ xNorm 2 (W n s) ≤ N := by
    filter_upwards [hW,hV,hSize,hInv,hJet] with n hw hf hy hI hj s hs
    obtain ⟨hY,hR⟩ := hy s (abs_le.mpr hs)
    obtain ⟨hSmooth,hEq⟩ := hw s hs
    exact ⟨hSmooth 2,bound hf.pair hf.smooth hI hY (hR.trans (le_max_right _ _))
      (hz s hs) ((hOrder s hs).trans (le_max_left _ _)) hSmooth hEq (hj s (abs_le.mpr hs))⟩
  refine orbit_screen_upgrade hc hD hStrong ?_
  intro φ hφ t s ht hs hTime
  have hTop := hφ.tendsto_atTop
  have hPoint := orbit_higher_point (y := y ∘ φ) ref (hTop.eventually hSize)
    (fun ε hε => hTop.eventually (hTrack ε hε)) ht hs hTime
  have hCol := (hcz.continuousWithinAt hs).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hTime,.of_forall ht⟩)
  have hWeak : Tendsto (fun n => weakHilbert (newtonPoint (z (t n)))) atTop
      (𝓝 (weakHilbert (newtonPoint (z s)))) :=
    ((weakHilbert.comp trialScreen).continuous.tendsto _).comp hCol
  have hd : 0 < normAmp (q s) := by
    have h₂ := (mul_pos (by norm_num : (0:ℝ) < 127/128) ref.positive).trans_le
      (ref.collar s (abs_le.mpr hs)).1
    exact (show 0 ≤ normAmp (q s) from Real.sqrt_nonneg _).lt_of_ne (Ne.symm (sq_pos_iff.mp h₂))
  have hMove := orbit_hessian_moving hr hK (V := V ∘ φ) (hTop.eventually hV)
    (x := fun n => y (φ n) (t n))
    ((hTop.eventually hSize).mono fun n hn => hn _ (abs_le.mpr (ht n)))
    (ref.orbit.smooth s (abs_le.mpr hs)) (ref.six s (abs_le.mpr hs)) hd hPoint
    (a := fun n => newtonPoint (z (t n))) hWeak ((hFixed s hs).comp hTop)
  refine hMove.congr' ?_
  filter_upwards [hTop.eventually hW] with n hn
  exact congrArg weakHilbert (hn _ (ht n)).2.symm

end QG.Scalar.Dynamics.Einstein
