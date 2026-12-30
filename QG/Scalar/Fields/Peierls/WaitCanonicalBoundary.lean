import QG.Scalar.Fields.Peierls.SourcePeierls
import QG.Scalar.Fields.Slices.SliceRestoredPairing
import QG.Scalar.Geometry.Dirichlet.CompactHamiltonian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The time boundary of the full first-order Hamiltonian variation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology Interval

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry QG.Geometry.Hamiltonian
open QG.Scalar.Geometry (integral_joint_derivative)
open private sourcePair_integrand_integrable from QG.Scalar.Fields.Slices.SourceWard

/-- The spatial canonical slots and the lapse and shift test slots. -/
abbrev FullCanonicalDirection := (Space3 → Direction) × Potentials

/-- The canonical form in h, Π, φ and π, integrated against spatial volume. -/
def fullCanonicalForm (u v : Space3 → Direction) : ℝ :=
  ∫ x, pairing (u x) (v x)

private theorem canonicalPairing_skew (u v : Direction) : pairing u v = -pairing v u := by
  unfold pairing
  rw [dot3_comm u.metric v.momentum, dot3_comm u.momentum v.metric]
  ring

theorem fullCanonicalForm_skew (u v : Space3 → Direction) :
    fullCanonicalForm u v = -fullCanonicalForm v u := by
  rw [fullCanonicalForm, fullCanonicalForm, ← integral_neg]
  exact integral_congr_ae (.of_forall fun x => canonicalPairing_skew (u x) (v x))

/-- The spatial components have their specified time derivative at a date. -/
def CanonicalPhaseHasDerivAt (u : ℝ → Space3 → Direction)
    (du : Space3 → Direction) (t : ℝ) : Prop :=
  (∀ x i j, HasDerivAt (fun s => (u s x).metric i j) ((du x).metric i j) t) ∧
  (∀ x i j, HasDerivAt (fun s => (u s x).momentum i j) ((du x).momentum i j) t) ∧
  (∀ x, HasDerivAt (fun s => (u s x).phi) (du x).phi t) ∧
  (∀ x, HasDerivAt (fun s => (u s x).pi) (du x).pi t)

private theorem hasDerivAt_dot3 {a b : ℝ → Mat3} {da db : Mat3} {t : ℝ}
    (ha : ∀ i j, HasDerivAt (fun s => a s i j) (da i j) t)
    (hb : ∀ i j, HasDerivAt (fun s => b s i j) (db i j) t) :
    HasDerivAt (fun s => dot3 (a s) (b s))
      (dot3 da (b t) + dot3 (a t) db) t := by
  simp only [dot3, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (ha i j).fun_mul (hb i j)

private theorem hasDerivAt_canonicalPairing {u v : ℝ → Space3 → Direction}
    {du dv : Space3 → Direction} {t : ℝ}
    (hu : CanonicalPhaseHasDerivAt u du t) (hv : CanonicalPhaseHasDerivAt v dv t) (x : Space3) :
    HasDerivAt (fun s => pairing (u s x) (v s x))
      (pairing (du x) (v t x) + pairing (u t x) (dv x)) t := by
  obtain ⟨um, up, us, ur⟩ := hu
  obtain ⟨vm, vp, vs, vr⟩ := hv
  have h₁ := hasDerivAt_dot3 (um x) (vp x)
  have h₂ := hasDerivAt_dot3 (up x) (vm x)
  have h₃ := (us x).fun_mul (vr x)
  have h₄ := (ur x).fun_mul (vs x)
  unfold pairing
  convert ((h₁.fun_sub h₂).fun_add h₃).fun_sub h₄ using 1
  ring

/-- Differentiate the full spatial canonical form when the crossed density
has locally uniform compact spatial support. The two rate pairings are
assumed integrable with respect to spatial volume. -/
theorem hasDerivAt_fullCanonicalForm {u v : ℝ → Space3 → Direction}
    {du dv : Space3 → Direction} {t : ℝ}
    (hu : CanonicalPhaseHasDerivAt u du t) (hv : CanonicalPhaseHasDerivAt v dv t)
    {K : Set Space3} (hK : IsCompact K)
    (hKnear : ∀ᶠ s in 𝓝 t, ∀ x ∉ K, pairing (u s x) (v s x) = 0)
    (hsmooth : ∀ᶠ s in 𝓝 t, ∀ x, ContDiffAt ℝ 1
      (fun p : ℝ × Space3 => pairing (u p.1 p.2) (v p.1 p.2)) (s,x))
    (huInt : Integrable (fun x => pairing (du x) (v t x)))
    (hvInt : Integrable (fun x => pairing (u t x) (dv x))) :
    HasDerivAt (fun s => fullCanonicalForm (u s) (v s))
      (fullCanonicalForm du (v t) + fullCanonicalForm (u t) dv) t := by
  classical
  let D (s : ℝ) := ∀ x ∉ K, pairing (u s x) (v s x) = 0
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (show {s | D s} ∈ 𝓝 t from hKnear)
  let I := Metric.ball t r
  have hI : I ∈ 𝓝 t := Metric.ball_mem_nhds t hr
  let A (z : ℝ × Space3) := pairing (u (t + z.1) z.2) (v (t + z.1) z.2)
  let B (z : ℝ × Space3) := if t + z.1 ∈ I then A z else 0
  have hT : Tendsto (fun s : ℝ => t + s) (𝓝 0) (𝓝 t) := by
    have hc : ContinuousAt (fun s : ℝ => t + s) 0 :=
      (continuous_const.add continuous_id).continuousAt
    change Tendsto (fun s : ℝ => t + s) (𝓝 0) (𝓝 (t + 0)) at hc
    simpa only [add_zero] using hc
  have hN : ∀ᶠ s : ℝ in 𝓝 0, t + s ∈ I := hT.eventually hI
  have hShift : ContDiff ℝ 1 (fun z : ℝ × Space3 => (t + z.1,z.2)) :=
    (contDiff_const.add contDiff_fst).prodMk contDiff_snd
  have hBs : ∀ᶠ s : ℝ in 𝓝 0, ∀ x : Space3, ContDiffAt ℝ 1 B (s,x) := by
    filter_upwards [hN, hT.eventually hsmooth] with s hs hsc
    intro x
    have hEq : B =ᶠ[𝓝 (s,x)] A := by
      have hO : ∀ᶠ z : ℝ × Space3 in 𝓝 (s,x), t + z.1 ∈ I :=
        (Metric.isOpen_ball.preimage (continuous_const.add continuous_fst)).mem_nhds hs
      exact hO.mono fun z hz => ite_eq_left hz
    have hA := (hsc x).comp (s,x) (hShift.contDiffAt (x := (s,x)))
    change ContDiffAt ℝ 1 A (s,x) at hA
    exact hA.congr_of_eventuallyEq hEq
  have hBzero (s : ℝ) (x : Space3) (hx : x ∉ K) : B (s,x) = 0 := by
    by_cases hs : t+s ∈ I
    · exact (ite_eq_left hs).trans (hball hs x hx)
    · exact ite_eq_right hs
  have hBderiv (x : Space3) : HasDerivAt (fun s : ℝ => B (s,x))
      (pairing (du x) (v t x) + pairing (u t x) (dv x)) 0 := by
    have h := (hasDerivAt_canonicalPairing hu hv x).comp_of_eq (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).const_add t) (by simp)
    simp only [mul_one] at h
    exact h.congr_of_eventuallyEq (hN.mono fun s hs => ite_eq_left hs)
  have hB := integral_joint_derivative hK hBs hBzero hBderiv
  rw [integral_add huInt hvInt] at hB
  have hBack := hB.comp_of_eq t ((hasDerivAt_id' t).sub_const t) (by simp)
  simp only [mul_one] at hBack
  have hIn : ∀ᶠ s in 𝓝 t, s ∈ I := hI
  exact hBack.congr_of_eventuallyEq (hIn.mono fun s hs => by
    apply congrArg (fun f : Space3 → ℝ => ∫ x, f x)
    funext x
    have hs' : t + (s - t) = s := by ring
    simp only [B, A, hs', ite_eq_left hs])

/-- The linearized first-order Euler expression paired against a fixed full
test. The symplectic kinetic term has slots `-Π̇, ḣ, -π̇, φ̇` and no multiplier
velocity. The common spatial Hamiltonian Hessian acts on all slots. -/
def pairedCanonicalEuler
    (H : FullCanonicalDirection → FullCanonicalDirection → ℝ)
    (u w : FullCanonicalDirection) (du : Space3 → Direction) : ℝ :=
  fullCanonicalForm du w.1 - H u w

/-- The subtraction of the two paired first-order Euler equations. The
source term is the actual volume-weighted spacetime test restricted to
the date, supplied by the Legendre reading of the first variation. -/
theorem fullCanonicalForm_hasDerivAt_of_pairedEuler
    {u v : ℝ → FullCanonicalDirection} {du dv : Space3 → Direction} {t : ℝ}
    {H : FullCanonicalDirection → FullCanonicalDirection → ℝ}
    {g : Metric4} {J W : Source}
    (hu : CanonicalPhaseHasDerivAt (fun s => (u s).1) du t)
    (hv : CanonicalPhaseHasDerivAt (fun s => (v s).1) dv t)
    {K : Set Space3} (hK : IsCompact K)
    (hKnear : ∀ᶠ s in 𝓝 t, ∀ x ∉ K, pairing ((u s).1 x) ((v s).1 x) = 0)
    (hsmooth : ∀ᶠ s in 𝓝 t, ∀ x, ContDiffAt ℝ 1
      (fun p : ℝ × Space3 => pairing ((u p.1).1 p.2) ((v p.1).1 p.2)) (s,x))
    (huInt : Integrable (fun x => pairing (du x) ((v t).1 x)))
    (hvInt : Integrable (fun x => pairing ((u t).1 x) (dv x)))
    (hH : H (u t) (v t) = H (v t) (u t))
    (hU : pairedCanonicalEuler H (u t) (v t) du = 0)
    (hV : pairedCanonicalEuler H (v t) (u t) dv = sourcePairAt g J W t) :
    HasDerivAt (fun s => fullCanonicalForm (u s).1 (v s).1) (-sourcePairAt g J W t) t := by
  have h := hasDerivAt_fullCanonicalForm hu hv hK hKnear hsmooth huInt hvInt
  have hsum : fullCanonicalForm du (v t).1 + fullCanonicalForm (u t).1 dv =
      -sourcePairAt g J W t := by
    rw [fullCanonicalForm_skew (u t).1 dv, ← sub_eq_add_neg]
    unfold pairedCanonicalEuler at hU hV
    linarith only [hH, hU, hV]
  exact hsum ▸ h

/-- Symmetry of the tested full Hamiltonian Hessian whenever the chosen
space of slice variations has a twice differentiable Hamiltonian chart. -/
theorem fullCanonicalHessian_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → ℝ} {z : E} (hA : ContDiffAt ℝ 2 A z)
    (u v : E) :
    fderiv ℝ (fderiv ℝ A) z u v = fderiv ℝ (fderiv ℝ A) z v u :=
  (hA.isSymmSndFDerivAt (by simp)).eq u v

/-- The boundary sign integrated from a vanishing initial retarded slice. -/
theorem fullCanonicalForm_boundary_integral {u v : ℝ → FullCanonicalDirection}
    {g : Metric4} {J W : Source} {a b : ℝ}
    (h : ∀ t ∈ uIcc a b, HasDerivAt (fun s => fullCanonicalForm (u s).1 (v s).1)
      (-sourcePairAt g J W t) t)
    (hint : IntervalIntegrable (sourcePairAt g J W) volume a b)
    (hzero : ∀ x, pairing ((u a).1 x) ((v a).1 x) = 0) :
    (∫ t in a..b, sourcePairAt g J W t) = -fullCanonicalForm (u b).1 (v b).1 :=
  retarded_boundary_sign h hint (integral_eq_zero_of_ae (.of_forall hzero))

/-- Integrating the boundary sign across a slab containing the compact
source gives the spacetime source pairing with future orientation. -/
theorem sourcePair_eq_neg_fullCanonicalForm_of_boundary
    {u v : ℝ → FullCanonicalDirection} {g : Metric4} {φ : Function4} {J W : Source}
    {a b : ℝ} (hJ : CompleteSource g φ (uIoo a b) J)
    (hg : ContinuousOn g (Prod.fst ⁻¹' uIoo a b))
    (hWM : ContinuousOn W.1 (Prod.fst ⁻¹' uIoo a b))
    (hWS : ContinuousOn W.2 (Prod.fst ⁻¹' uIoo a b))
    (h : ∀ t ∈ uIcc (min a b) (max a b),
      HasDerivAt (fun s => fullCanonicalForm (u s).1 (v s).1) (-sourcePairAt g J W t) t)
    (hzero : ∀ x, pairing ((u (min a b)).1 x) ((v (min a b)).1 x) = 0) :
    sourcePair g J W = -fullCanonicalForm (u (max a b)).1 (v (max a b)).1 := by
  rw [sourcePair_eq_future_integral hJ hg hWM hWS]
  have hI : IsOpen (uIoo a b) := isOpen_Ioo
  have hD := sourcePair_integrand_integrable hI hJ hg hWM hWS
  rw [Measure.volume_eq_prod] at hD
  exact fullCanonicalForm_boundary_integral h hD.integral_prod_left.intervalIntegrable hzero

end QG.Scalar.Fields
