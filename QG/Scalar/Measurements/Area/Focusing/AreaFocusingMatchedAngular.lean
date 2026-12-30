import QG.Scalar.Measurements.Area.Focusing.AreaFocusingMatchedRayUniqueness
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingJacobiRadius

/-! Move the physical screen through agreement on the unit sky. -/

noncomputable section

open Filter Metric Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology InnerProductSpace

namespace QG.Scalar.Laboratory

open private orthogonal_path tangent_axis_orthogonal from QG.Scalar.Measurements.Area.VacuumArea

/-- The transverse ambient derivatives only use the original unit sky. -/
theorem screenMetric_congr_unitSky {g : Metric4} {U X : Rays} {t : ℝ}
    (hEq : ∀ n ∈ sphere (0 : Space3) 1, U n t = X n t) (n : Angle)
    (hU : DifferentiableAt ℝ (fun m => U m t) n.val)
    (hX : DifferentiableAt ℝ (fun m => X m t) n.val) :
    screenMetric g U t n.val = screenMetric g X t n.val := by
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hTan (z : Space3) (hz : ⟪n.val,z⟫_ℝ = 0) :
      fderiv ℝ (fun m => U m t) n.val z = fderiv ℝ (fun m => X m t) n.val z := by
    obtain ⟨p,hp,hpDer,hpSphere⟩ := orthogonal_path hn hz
    have hdU : HasFDerivAt (fun m => U m t) (fderiv ℝ (fun m => U m t) n.val) (p 0) :=
      hp ▸ hU.hasFDerivAt
    have hdX : HasFDerivAt (fun m => X m t) (fderiv ℝ (fun m => X m t) n.val) (p 0) :=
      hp ▸ hX.hasFDerivAt
    have hSame : (fun s => U (p s) t) = fun s => X (p s) t :=
      funext fun s => hEq (p s) (mem_sphere_zero_iff_norm.mpr (hpSphere s))
    have hLeft := hdU.comp_hasDerivAt 0 hpDer
    rw [show (fun m => U m t) ∘ p = (fun m => X m t) ∘ p from hSame] at hLeft
    exact hLeft.unique (hdX.comp_hasDerivAt 0 hpDer)
  ext i j
  simp only [screenMetric,Matrix.of_apply]
  rw [hEq n.val n.property, hTan _ (tangent_axis_orthogonal n.val hn i),
    hTan _ (tangent_axis_orthogonal n.val hn j)]

/-- One symmetric amplitude interval keeps the existing positive sky inside
any open tube containing its compact vacuum reference. -/
theorem matchedSky_eventually_mem_spacetimeTube {g : ℝ → Metric4} {tip : Four} {U : ℝ → Rays}
    (hSky : QG.Canonical.AreaSource.MatchedSky g tip U)
    (hVacRay : ∀ n t, U 0 n t = tip + t • ((-1 : ℝ),n))
    {V : Set (ℝ × Four)} (hV : IsOpen V) {b : ℝ} (hb : 0 < b)
    (hVacTube : ∀ n ∈ sphere (0 : Space3) 1, ∀ t ∈ Icc 0 b,
      (0,tip + t • ((-1,n) : Four)) ∈ V) :
    ∀ᶠ a in 𝓝 (0 : ℝ), ∀ n ∈ sphere (0 : Space3) 1, ∀ t ∈ Icc 0 b,
      (a,U a n t) ∈ V := by
  let F := focusingRayReflection (fun p : (ℝ × Space3) × ℝ => U p.1.1 p.1.2 p.2)
  let N : Set Space3 := {n | 0 < ‖n‖}
  let K := sphere (0 : Space3) 1 ×ˢ Icc (0 : ℝ) b
  have hN : IsOpen N := isOpen_lt continuous_const continuous_norm
  have hK : IsCompact K := (isCompact_sphere _ _).prod isCompact_Icc
  obtain ⟨β,hβ,hRef⟩ := matchedSky_reflected_rays hSky (show 0 < b+1 by linarith)
  let D := (Ioo (-β) β ×ˢ N) ×ˢ Ioo (-(b+1)/6) (b+1)
  have hFD : ContDiffOn ℝ 5 F D := hRef β hβ le_rfl N hN Subset.rfl
  let Φ (p : ℝ × (Space3 × ℝ)) : (ℝ × Space3) × ℝ := ((p.1,p.2.1),p.2.2)
  have hΦ : Continuous Φ := (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
  have hNear : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ p ∈ K, (a,F (Φ (a,p))) ∈ V := by
    apply hK.eventually_forall_of_forall_eventually
    intro p hp
    have hn : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.mp hp.1
    have hD : Φ (0,p) ∈ D :=
      ⟨⟨⟨neg_lt_zero.mpr hβ,hβ⟩,show 0 < ‖p.1‖ from hn.symm ▸ zero_lt_one⟩, by linarith [hp.2.1], by linarith [hp.2.2]⟩
    have hF₀ := (hFD.contDiffAt (((isOpen_Ioo.prod hN).prod isOpen_Ioo).mem_nhds hD)).continuousAt
    have hCont : ContinuousAt (fun ap : ℝ × (Space3 × ℝ) => (ap.1,F (Φ ap))) (0,p) :=
      continuousAt_fst.prodMk (hF₀.comp hΦ.continuousAt)
    have hOld : F (Φ (0,p)) = U 0 p.1 p.2 := focusingRayReflection_of_nonneg hp.2.1
    have hIn : (0,F (Φ (0,p))) ∈ V := by rw [hOld,hVacRay]; exact hVacTube p.1 hp.1 p.2 hp.2
    exact hCont.preimage_mem_nhds (hV.mem_nhds hIn)
  filter_upwards [hNear] with a ha n hn t ht
  have he : F (Φ (a,n,t)) = U a n t := focusingRayReflection_of_nonneg ht.1
  simpa only [he] using ha (n,t) ⟨hn,ht⟩

/-- The same scalar and normalized screen shape give the same focusing
density at each interior date of the common positive interval. -/
theorem rayFocusingDensity_congr_originalRay {c : Constants} {g : Metric4} {φ : Function4}
    {U X : Rays} {n : Space3} {t : ℝ}
    (hRay : U n =ᶠ[𝓝 t] X n)
    (hScreen : (fun s => screenMetric g U s n) =ᶠ[𝓝 t] fun s => screenMetric g X s n) :
    rayFocusingDensity c g φ U n t = rayFocusingDensity c g φ X n t := by
  have hScalar : φ ∘ U n =ᶠ[𝓝 t] φ ∘ X n := hRay.mono fun _ hs => congrArg φ hs
  have hShape : shape g U n =ᶠ[𝓝 t] shape g X n := by
    filter_upwards [hScreen] with s hs
    change (radiusSq g U s n)⁻¹ • screenMetric g U s n + 1 - Project n =
      (radiusSq g X s n)⁻¹ • screenMetric g X s n + 1 - Project n
    rw [radiusSq,radiusSq,hs]
  have hShapeDeriv : deriv (shape g U n) t = deriv (shape g X n) t :=
    congrArg (fun L : ℝ →L[ℝ] Mat3 => L 1) (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hShape)
  simp only [rayFocusingDensity, hScalar.deriv_eq, hShapeDeriv, hShape.self_of_nhds]

end QG.Scalar.Laboratory
