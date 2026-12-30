import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitHessianReading
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitHessianRay
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitHessianSlope

/-! `sp:II:dy:fit-theorem`. Convergence of the signed Hessian on a fixed smooth variation.
Both gradient tests use the original list. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Scattering QG.Scalar.Laboratory Canonical.BH.RegularFlow Geometry.Dirichlet
open QG.Scalar.Geometry (solveEinsteinFlow lower_X x_add x_smul xNorm_add_le xNorm_smul)
open private weakHilbert weakNorm weakNorm_nonneg
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

private abbrev E := ↥freeSpace

/-- The testing radius is fixed before the choice of the variation and
the date. The difference step is taken after fixing them. -/
theorem orbit_hessian_fixed (c : Constants) :
    ∃ ρ > (0:ℝ), ∀ {r K η m : ℝ}, 0 < r → 0 ≤ K → 0 < m →
    ∀ {V : ℕ → E → ℝ}, (∀ᶠ n in atTop, OrbitTrackingJets r K (V n)) →
      (∀ {w : Amp}, SmoothEnergy w → xNorm 6 w ≤ η →
        let x := newtonStrongCentre c w
        let p := newtonPoint x
        normAmp x^2 ∈ Icc (63/64*m) (65/64*m) →
          xNorm 6 x ≤ r/2 ∧ Tendsto (fun n => weakHilbert (newtonGradient (V n) p))
            atTop (𝓝 (weakHilbert ((trialEinsteinPhysicalGradient c).gradient p)))) →
    ∀ {y v D : Amp}, SmoothEnergy y → SmoothEnergy v → xNorm 6 y < min ρ η →
      let F := solveEinsteinFlow c
      let g := F.gradient.grad y
      let l := F.gradient.linearization y v
      let A := trialEinsteinStrongAdjoint c
      coordinates 2 D = coordinates 2 l - A (coordinates 2 y) (coordinates 2 l) -
        A (coordinates 2 v) (coordinates 2 g) →
      let C := newtonStrongCentre c
      let z := C (y+v) - C y - C v + v
      let q := newtonPoint (C y)
      normAmp (C y)^2 ∈ Icc (127/128*m) (129/128*m) →
        Tendsto (fun n => weakHilbert (newtonPoint z +
          fderiv ℝ (newtonGradient (V n)) q (newtonPoint z))) atTop
            (𝓝 (weakHilbert (newtonPoint D))) := by
  obtain ⟨ρ,hρ,ray⟩ := orbit_hessian_ray c
  refine ⟨ρ,hρ,?_⟩
  intro r K η m hr hK hm V hJets hRead y v D hy hv hSize F g l A hD C z q hMass
  let w (h : ℝ) := y + h • v
  let p (h : ℝ) := newtonPoint (C (w h))
  have h₀ : p 0 = q := by simp [p,w,q]
  have hw (h : ℝ) : SmoothEnergy (w h) := fun k => x_add (hy k) (x_smul h (hv k))
  have hx (h : ℝ) := newton_centre_smooth c (hw h)
  have hY := newton_centre_smooth c hy
  have hη := hSize.trans_le (min_le_right _ _)
  obtain ⟨hp,hg⟩ := ray hy hv
    ((lower_X (by decide : 2 ≤ 6) (hy 6)).2.trans_lt (hSize.trans_le (min_le_left _ _))) hD
  have hLt : normAmp (C y)^2 ∈ Ioo (63/64*m) (65/64*m) :=
    ⟨by linarith only [hMass.1,hm], by linarith only [hMass.2,hm]⟩
  have hBase := (hRead hy hη.le (Ioo_subset_Icc_self hLt)).1
  have hd : 0 < normAmp (C y) :=
    (show 0 ≤ normAmp (C y) from Real.sqrt_nonneg _).lt_of_ne
      (Ne.symm (sq_pos_iff.mp ((mul_pos (by norm_num : (0:ℝ) < 63/64) hm).trans hLt.1)))
  obtain ⟨B,_,chord⟩ := orbit_hessian_chord hr hK hd
  have hLin : ∀ᶠ n in atTop, ∀ u,
      weakNorm (fderiv ℝ (newtonGradient (V n)) (p 0) u) ≤
        K * xNorm 6 (C y) * weakNorm u := by
    rw [h₀]
    exact hJets.mono fun n hn => (hn.estimates hY (hBase.trans (half_le_self hr.le))).2.1
  have hPoint : Tendsto p (𝓝 0) (𝓝 q) := h₀ ▸ (show ContinuousAt p 0 from hp.continuousAt).tendsto
  have hBall : ∀ᶠ h in 𝓝 (0:ℝ), xNorm 6 (w h) ≤ η := by
    have hSmall : ContinuousAt (fun h : ℝ => xNorm 6 y + |h| * xNorm 6 v) 0 := by fun_prop
    filter_upwards [hSmall.eventually_le_const (by simpa using hη)] with h hh
    exact (xNorm_add_le (hy 6) (x_smul h (hv 6))).trans
      (by rw [xNorm_smul h (hv 6)]; exact hh)
  have hEnergy : ∀ᶠ h in 𝓝 (0:ℝ), normAmp (C (w h))^2 ∈ Icc (63/64*m) (65/64*m) := by
    have hE := (strongFree_hasFDerivAt q).continuousAt.tendsto.comp hPoint
    rw [show strongFree q = normAmp (C y)^2 from orbit_reference_free (hY 2)] at hE
    filter_upwards [hE.eventually (Icc_mem_nhds hLt.1 hLt.2)] with h hh
    rw [← orbit_reference_free (hx h 2)]
    exact hh
  have hNear : ∀ᶠ h in 𝓝 (0:ℝ), normAmp (C (w h) - C y) ≤ normAmp (C y)/2 := by
    have hWeak := (weakHilbert.continuous.tendsto _).comp hPoint
    filter_upwards [Metric.tendsto_nhds.mp hWeak _ (half_pos hd)] with h hh
    rw [← newton_point_distance (hx h 2) (hY 2), weakNorm,map_sub]
    rw [dist_eq_norm] at hh
    exact hh.le
  have hSlope := orbit_hessian_slope (p := p) (G := fun n => newtonGradient (V n))
    (K := B) hp hg hLin (by
      filter_upwards [hBall,hEnergy,hNear] with h hSize' hE hClose
      obtain ⟨hX,hLimit⟩ := hRead (hw h) hSize' hE
      refine ⟨hLimit,?_⟩
      rw [h₀]
      exact hJets.mono fun n hn => (chord hn (hx h) hY hX hBase hClose le_rfl).2)
  rw [h₀] at hSlope
  have hSum := hSlope.const_add (weakHilbert (newtonPoint z))
  rw [map_sub, show weakHilbert (newtonPoint z) +
      (weakHilbert (newtonPoint D) - weakHilbert (newtonPoint z)) =
      weakHilbert (newtonPoint D) by abel] at hSum
  simpa only [map_add] using hSum

end QG.Scalar.Dynamics.Einstein
