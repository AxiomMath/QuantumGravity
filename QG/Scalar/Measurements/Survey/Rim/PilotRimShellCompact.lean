import QG.Scalar.Geometry.Dirichlet.CompactHamiltonian

/-! Differentiate a compact spatial action increment twice along two field directions. -/

noncomputable section

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry.Hamiltonian Filter MeasureTheory Set
open scoped Topology

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

private abbrev Plane := (ℝ × ℝ) × Space3

private def secondDirection : Plane := ((0,1),0)
private def firstDirection : Plane := ((1,0),0)

private def secondPartial (G : Plane → ℝ) (p : Plane) : ℝ :=
  fderiv ℝ G p secondDirection

private theorem slice_first (t : ℝ) (x : Space3) :
    HasDerivAt (fun s : ℝ => (((s,0),x) : Plane)) firstDirection t :=
  ((hasDerivAt_id' t).prodMk (hasDerivAt_const t 0)).prodMk (hasDerivAt_const t x)

private theorem slice_second (t s : ℝ) (x : Space3) :
    HasDerivAt (fun u : ℝ => (((t,u),x) : Plane)) secondDirection s :=
  ((hasDerivAt_const s t).prodMk (hasDerivAt_id' s)).prodMk (hasDerivAt_const s x)

private theorem compact_mixed_integral {G : Plane → ℝ} {K : Set Space3}
    (hK : IsCompact K) (hOff : ∀ t s x, x ∉ K → G ((t,s),x) = 0)
    {d : ℝ} (hd : 0 < d)
    (hSmooth : ∀ t s : ℝ, |t| < d → |s| < d → ∀ x, ContDiffAt ℝ 2 G ((t,s),x)) :
    HasDerivAt (fun t : ℝ => deriv (fun s : ℝ => ∫ x, G ((t,s),x)) 0)
      (∫ x, fderiv ℝ (fderiv ℝ G) ((0,0),x) firstDirection secondDirection) 0 := by
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, |t| < d :=
    ((continuous_abs : Continuous (fun t : ℝ => |t|)).continuousAt (x := 0)).eventually
      (gt_mem_nhds (by simpa using hd))
  have hzero : |(0 : ℝ)| < d := by simpa using hd
  have hInner (t : ℝ) (ht : |t| < d) :
      HasDerivAt (fun s : ℝ => ∫ x, G ((t,s),x)) (∫ x, secondPartial G ((t,0),x)) 0 := by
    refine integral_joint_derivative (F := fun p => G ((t,p.1),p.2)) hK ?_ (hOff t) ?_
    · filter_upwards [hNear] with s hs x
      have h := (hSmooth t s ht hs x).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
      exact h.comp (s,x) ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd)
    · intro x
      exact ((hSmooth t 0 ht hzero x).differentiableAt (by norm_num)).hasFDerivAt
        |>.comp_hasDerivAt 0 (slice_second t 0 x)
  have hPartial (t s : ℝ) (ht : |t| < d) (hs : |s| < d) (x : Space3) :
      ContDiffAt ℝ 1 (secondPartial G) ((t,s),x) :=
    (((hSmooth t s ht hs x).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)
  have hPartialOff (t : ℝ) (x : Space3) (hx : x ∉ K) : secondPartial G ((t,0),x) = 0 := by
    have he : G =ᶠ[𝓝 ((t,0),x)] (fun _ => 0) := by
      have h : ∀ᶠ p : Plane in 𝓝 ((t,0),x), p.2 ∈ Kᶜ :=
        (continuous_snd.continuousAt (x := (((t,0),x) : Plane))).eventually
          (hK.isClosed.isOpen_compl.mem_nhds (show x ∈ Kᶜ from hx))
      exact h.mono fun p hp => hOff p.1.1 p.1.2 p.2 hp
    rw [secondPartial,he.fderiv_eq (𝕜 := ℝ)]
    simp
  have hOuter : HasDerivAt (fun t : ℝ => ∫ x, secondPartial G ((t,0),x))
      (∫ x, fderiv ℝ (fderiv ℝ G) ((0,0),x) firstDirection secondDirection) 0 := by
    refine integral_joint_derivative (F := fun p => secondPartial G ((p.1,0),p.2)) hK ?_ hPartialOff ?_
    · filter_upwards [hNear] with t ht x
      exact (hPartial t 0 ht hzero x).comp (t,x)
        ((contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd)
    · intro x
      have hD := ((hSmooth 0 0 hzero hzero x).fderiv_right (m := 1) (by norm_num)).differentiableAt_one
      exact (ContinuousLinearMap.apply ℝ ℝ secondDirection).hasFDerivAt.comp_hasDerivAt 0
        (hD.hasFDerivAt.comp_hasDerivAt 0 (slice_first 0 x))
  exact hOuter.congr_of_eventuallyEq (hNear.mono fun t ht => (hInner t ht).deriv)

/-- When the restriction of an analytic action to two affine directions
has a compact spatial increment, the actual Fréchet Hessian is the
integral of the pointwise mixed derivative of that increment. -/
theorem rimShell_compactHessian {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : V → ℝ} {z u v : V} (hA : AnalyticAt ℝ A z)
    {G : Plane → ℝ} {K : Set Space3} (hK : IsCompact K)
    (hOff : ∀ t s x, x ∉ K → G ((t,s),x) = 0)
    {d : ℝ} (hd : 0 < d)
    (hSmooth : ∀ t s : ℝ, |t| < d → |s| < d → ∀ x, ContDiffAt ℝ 2 G ((t,s),x))
    (hIntegral : ∀ t s : ℝ, |t| < d → |s| < d →
      A (z+t • u+s • v) = A (z+t • u) + ∫ x, G ((t,s),x)) :
    fderiv ℝ (fderiv ℝ A) z u v =
      ∫ x, fderiv ℝ (fderiv ℝ G) ((0,0),x) ((1,0),0) ((0,1),0) := by
  let γ := fun t : ℝ => z+t • u
  have hγ : γ 0 = z := by simp [γ]
  have hLine : HasDerivAt γ u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add z
  have hD := hA.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine hγ.symm
  have hOuter : HasDerivAt (fun t => fderiv ℝ A (γ t) v) (fderiv ℝ (fderiv ℝ A) z u v) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 hD
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, |t| < d :=
    ((continuous_abs : Continuous (fun t : ℝ => |t|)).continuousAt (x := 0)).eventually
      (gt_mem_nhds (by simpa using hd))
  have hAnalytic : ∀ᶠ t : ℝ in 𝓝 0, AnalyticAt ℝ A (γ t) :=
    hLine.continuousAt.tendsto.eventually (hγ.symm ▸ hA.eventually_analyticAt)
  have he : (fun t => fderiv ℝ A (γ t) v) =ᶠ[𝓝 0]
      fun t => deriv (fun s : ℝ => ∫ x, G ((t,s),x)) 0 := by
    filter_upwards [hNear,hAnalytic] with t ht ha
    have hs : HasDerivAt (fun s : ℝ => γ t+s • v) v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (γ t)
    have hInner := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hs (by simp)
    have hEq : (fun s : ℝ => ∫ x, G ((t,s),x)) =ᶠ[𝓝 0]
        fun s => A (γ t+s • v) - A (γ t) := by
      filter_upwards [hNear] with s hsd
      rw [show A (γ t+s • v) = A (γ t) + ∫ x, G ((t,s),x) from hIntegral t s ht hsd]
      ring
    exact ((hInner.sub_const (A (γ t))).congr_of_eventuallyEq hEq).deriv.symm
  exact (hOuter.congr_of_eventuallyEq he.symm).unique (compact_mixed_integral hK hOff hd hSmooth)


end QG.Scalar.Geometry.Dirichlet
