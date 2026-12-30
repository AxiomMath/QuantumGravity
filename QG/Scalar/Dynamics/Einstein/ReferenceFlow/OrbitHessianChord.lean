import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitTrackingJets

/-! `sp:II:dy:fit-theorem`. The two weak derivatives of the finite gradient give uniform
remainders on a positive-mass tracking segment. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Scattering Geometry.Dirichlet QG.Scalar.Laboratory
open private weakHilbert weakNorm weakNorm_nonneg
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

private theorem hessian_line {G : E → E} (hg : ContDiff ℝ ∞ G)
    {K : ℝ} (hK : 0 ≤ K) (p q : E)
    (h : ∀ s ∈ Icc (0:ℝ) 1, ∀ v, weakNorm (iteratedFDeriv ℝ 2 G (q + s • (p-q)) ![p-q,v])
        ≤ K * ‖p-q‖ * weakNorm v) :
    (∀ v, weakNorm (fderiv ℝ G p v - fderiv ℝ G q v) ≤ K * ‖p-q‖ * weakNorm v) ∧
      weakNorm (G p - G q - fderiv ℝ G q (p-q)) ≤ K * ‖p-q‖ * weakNorm (p-q) := by
  let d := p-q
  let z (s : ℝ) := q + s • d
  have h₀ : z 0 = q := by simp [z]
  have h₁ : z 1 = p := by simp [z,d]
  have hd (s : ℝ) : HasDerivAt z d s := by
    simpa only [z, one_smul] using ((hasDerivAt_id' s).smul_const d).const_add q
  have hDiff := (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hLeft : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have hRight : (1:ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hMove (v : E) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      weakNorm (fderiv ℝ G (z s) v - fderiv ℝ G q v) ≤ K * ‖d‖ * weakNorm v := by
    let g (t : ℝ) := weakHilbert (fderiv ℝ G (z t) v)
    let g' (t : ℝ) := weakHilbert (fderiv ℝ (fderiv ℝ G) (z t) d v)
    have hD (t : ℝ) : HasDerivAt g (g' t) t := by
      let ev := weakHilbert.comp (ContinuousLinearMap.apply ℝ E v)
      have he := ev.hasFDerivAt.comp_hasDerivAt t
        ((hDiff (z t)).hasFDerivAt.comp_hasDerivAt t (hd t))
      exact he
    have hBound (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖g' t‖ ≤ K * ‖d‖ * weakNorm v := by
      simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        weakNorm,g',z,d]
        using h t ht v
    have hLip := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hD t).hasDerivWithinAt) hBound hLeft hs
    have hDate : ‖s-0‖ ≤ 1 := by
      simpa only [sub_zero,Real.norm_eq_abs,abs_of_nonneg hs.1] using hs.2
    unfold weakNorm
    rw [map_sub,← h₀]
    exact hLip.trans (mul_le_of_le_one_right
      (mul_nonneg (by positivity) (weakNorm_nonneg _)) hDate)
  refine ⟨fun v => by simpa only [h₁] using hMove v 1 hRight,?_⟩
  let g (t : ℝ) := weakHilbert (G (z t) - t • fderiv ℝ G q d)
  let g' (t : ℝ) := weakHilbert (fderiv ℝ G (z t) d - fderiv ℝ G q d)
  have hD (t : ℝ) : HasDerivAt g (g' t) t := by
    have hId : HasDerivAt (fun s : ℝ => s • fderiv ℝ G q d) (fderiv ℝ G q d) t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const (fderiv ℝ G q d)
    exact weakHilbert.hasFDerivAt.comp_hasDerivAt t
      ((((hg.differentiable (by simp)) (z t)).hasFDerivAt.comp_hasDerivAt t (hd t)).sub hId)
  have hLip := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hD t).hasDerivWithinAt) (hMove d) hLeft hRight
  simpa only [g,h₁,h₀,one_smul,zero_smul,sub_zero,norm_one,mul_one,weakNorm,
    ← map_sub,sub_right_comm,d] using hLip

/-- A mass floor at the reference point controls the interpolation
scale for the entire chord. The constant works for every bank. -/
theorem orbit_hessian_chord {r D d : ℝ} (hr : 0 < r) (hD : 0 ≤ D) (hd : 0 < d) :
    ∃ K ≥ (0:ℝ), ∀ {f : E → ℝ}, OrbitTrackingJets r D f →
    ∀ {x y : Amp}, SmoothEnergy x → SmoothEnergy y → xNorm 6 x ≤ r/2 → xNorm 6 y ≤ r/2 →
      normAmp (x-y) ≤ d/2 → d ≤ normAmp y →
      let p := newtonPoint x
      let q := newtonPoint y
      let G := newtonGradient f
      (∀ v, weakNorm (fderiv ℝ G p v - fderiv ℝ G q v) ≤ K * ‖p-q‖ * weakNorm v) ∧
        weakNorm (G p - G q - fderiv ℝ G q (p-q)) ≤ K * ‖p-q‖ * weakNorm (p-q) := by
  obtain ⟨C,hC,segment⟩ := orbit_tracking_segment hr hd
  let K := D * (C * ‖weakHilbert‖ + 1)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K,hK,?_⟩
  intro f jets x y hx hy hX hY hNear hFloor p q G
  refine hessian_line jets.smooth hK p q ?_
  intro s hs v
  obtain ⟨hz,hSize,hPoint,hScale⟩ := segment hx hy hX hY hNear hFloor s hs
  obtain ⟨_,_,R,hR,he,hJet⟩ := jets.estimates hz hSize
  dsimp only [p,q]
  rw [← hPoint]
  refine (hJet (p-q) v).trans (mul_le_mul_of_nonneg_right ?_ (weakNorm_nonneg v))
  have hBound := mul_le_mul (hScale hR he) (weakHilbert.le_opNorm (p-q)) (weakNorm_nonneg _) hC
  exact (mul_le_mul_of_nonneg_left (add_le_add hBound le_rfl) hD).trans_eq
    (by dsimp only [K]; ring)

end QG.Scalar.Dynamics.Einstein
