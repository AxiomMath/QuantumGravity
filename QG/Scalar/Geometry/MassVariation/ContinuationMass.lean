import QG.Scalar.Geometry.MassVariation.MassCalibration
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The reduced mass on the selected continuation chart, under explicit
differentiation bounds for the true integrated action. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.Calibration

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

def massDensity (y : Amp) (a : Aux) (x : Space3) : ℝ :=
  let z := Energy.data y
  let p := Energy.potentials a
  let m := Energy.multipliers a
  Energy.bulk units z p x + Energy.lapse units z p m.u x +
    ∑ i, Energy.shift units z p i (m.Y i) x

theorem massDensity_integral {y : Amp} {a : Aux} (h : Energy.Stationary units y 0 a) :
    Integrable (massDensity y a) ∧ Energy.action units y 0 a = ∫ x, massDensity y a x := by
  obtain ⟨hb, hl, hv, _⟩ := h.defined
  have hsum := integrable_finsetSum Finset.univ (fun i _ => hv i)
  refine ⟨(hb.add hl).add hsum, ?_⟩
  have hsource : Energy.source units y 0 a = fun _ => 0 :=
    funext fun x => Energy.source_off units y 0 a x rfl
  unfold Energy.action Energy.functional
  rw [hsource, integral_zero, add_zero]
  symm
  calc
    _ = _ := integral_add (hb.add hl) hsum
    _ = _ := congrArg (· + _) (integral_add hb hl)
    _ = _ := congrArg (_ + ·) (integral_finsetSum _ fun i _ => hv i)


def massRayDensity (y : Amp) (solve : Amp → Aux) (v : Amp) (t : ℝ) : Space3 → ℝ :=
  massDensity (packet y v t) (solve (packet y v t))

/-- On a fixed interval of the signed ray, the two parameter derivatives
have one integrable spatial envelope. The interval and envelope may depend
on the entrance and on the chosen regular direction. -/
def DominatedMassRay (F : ℝ → Space3 → ℝ) : Prop :=
  ∃ r > (0 : ℝ), ∃ G : Space3 → ℝ, Integrable G ∧
    (∀ t ∈ Metric.ball (0 : ℝ) r,
      AEStronglyMeasurable (fun x => deriv (F · x) t) volume ∧
      AEStronglyMeasurable (fun x => deriv (deriv (F · x)) t) volume) ∧
    ∀ᵐ x ∂volume, ContDiffOn ℝ 2 (F · x) (Metric.ball (0 : ℝ) r) ∧
      ∀ t ∈ Metric.ball (0 : ℝ) r,
        ‖deriv (F · x) t‖ ≤ G x ∧ ‖deriv (deriv (F · x)) t‖ ≤ G x

private theorem integral_massRay_deriv {F : ℝ → Space3 → ℝ} (h : DominatedMassRay F)
    (hF : ∀ᶠ t in 𝓝 0, Integrable (F t)) :
    ContDiffAt ℝ 2 (fun t => ∫ x, F t x) 0 ∧
      iteratedDeriv 2 (fun t => ∫ x, F t x) 0 = ∫ x, deriv (deriv (F · x)) 0 := by
  obtain ⟨r, hr, G, hG, hmeas, hbound⟩ := h
  obtain ⟨ε, hε, hFi⟩ := Metric.eventually_nhds_iff.mp hF
  let U := Metric.ball (0 : ℝ) (min r ε)
  have hU : IsOpen U := Metric.isOpen_ball
  have h0 : (0 : ℝ) ∈ U := Metric.mem_ball_self (lt_min hr hε)
  have hr' : U ⊆ Metric.ball (0 : ℝ) r := Metric.ball_subset_ball (min_le_left _ _)
  have hε' : U ⊆ Metric.ball (0 : ℝ) ε := Metric.ball_subset_ball (min_le_right _ _)
  let D (t : ℝ) (x : Space3) := deriv (F · x) t
  let DD (t : ℝ) (x : Space3) := deriv (deriv (F · x)) t
  have hfirst (t : ℝ) (ht : t ∈ U) : Integrable (D t) ∧
      HasDerivAt (fun s => ∫ x, F s x) (∫ x, D t x) t := by
    apply hasDerivAt_integral_of_dominated_loc_of_deriv_le (hU.mem_nhds ht)
      (mem_of_superset (hU.mem_nhds ht) fun _ hs => (hFi (hε' hs)).aestronglyMeasurable)
      (hFi (hε' ht)) (hmeas t (hr' ht)).1
      (hbound.mono fun x hx s hs => (hx.2 s (hr' hs)).1) hG
    exact hbound.mono fun x hx s hs =>
      ((hx.1.contDiffAt (Metric.isOpen_ball.mem_nhds (hr' hs))).differentiableAt
        (by norm_num)).hasDerivAt
  have hsecond (t : ℝ) (ht : t ∈ U) :
      HasDerivAt (fun s => ∫ x, D s x) (∫ x, DD t x) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (hU.mem_nhds ht)
      (mem_of_superset (hU.mem_nhds ht) fun s hs => (hmeas s (hr' hs)).1) (hfirst t ht).1
      (hmeas t (hr' ht)).2 (hbound.mono fun x hx s hs => (hx.2 s (hr' hs)).2) hG ?_).2
    exact hbound.mono fun x hx s hs =>
      (((hx.1.deriv_of_isOpen Metric.isOpen_ball (m := 1) (by norm_num)).contDiffAt
        (Metric.isOpen_ball.mem_nhds (hr' hs))).differentiableAt (by norm_num)).hasDerivAt
  have hcont : ContinuousOn (fun t => ∫ x, DD t x) U := by
    apply continuousOn_of_dominated (bound := G) (fun t ht => (hmeas t (hr' ht)).2)
    · exact fun t ht => hbound.mono fun x hx => (hx.2 t (hr' ht)).2
    · exact hG
    · exact hbound.mono fun x hx =>
        ((hx.1.deriv_of_isOpen Metric.isOpen_ball (m := 1) (by norm_num)).continuousOn_deriv_of_isOpen
          Metric.isOpen_ball (by norm_num)).mono hr'
  have hD : ContDiffOn ℝ 1 (fun s => ∫ x, D s x) U := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hU]
    exact ⟨fun t ht => (hsecond t ht).differentiableAt.differentiableWithinAt,
      by simp, (contDiffOn_zero.mpr hcont).congr fun t ht => (hsecond t ht).deriv⟩
  have hF₂ : ContDiffOn ℝ 2 (fun s => ∫ x, F s x) U := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hU]
    exact ⟨fun t ht => (hfirst t ht).2.differentiableAt.differentiableWithinAt,
      by simp, hD.congr fun t ht => (hfirst t ht).2.deriv⟩
  refine ⟨hF₂.contDiffAt (hU.mem_nhds h0), ?_⟩
  have hDg : deriv (fun s => ∫ x, F s x) =ᶠ[𝓝 0] fun s => ∫ x, D s x :=
    mem_of_superset (hU.mem_nhds h0) fun s hs => (hfirst s hs).2.deriv
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, hDg.deriv_eq]
  exact (hsecond 0 h0).deriv

private theorem onBranch_stationary_packet {y v : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ}
    {solve : Amp → Aux} (h : Canonical.BH.onBranch y a 6 d B solve) (hd : 0 < d)
    (hy : SmoothEnergy y) (hv : SmoothEnergy (toEnergy units v)) :
    ∀ᶠ t : ℝ in 𝓝 0, Energy.Stationary units (packet y v t) 0 (solve (packet y v t)) := by
  have hc : Continuous (fun t : ℝ => |t| * xNorm 6 (toEnergy units v)) :=
    continuous_abs.mul continuous_const
  have hnear := hc.continuousAt.eventually (gt_mem_nhds (show |(0 : ℝ)| *
    xNorm 6 (toEnergy units v) < d by simpa using hd))
  filter_upwards [hnear] with t ht
  have he : packet y v t - y = t • toEnergy units v := by
    simp [packet, add_comm y]
  apply (h.2 _ (fun m => x_add (hy m) (x_smul t (hv m))) ?_).1
  change xNorm 6 (packet y v t - y) < d
  rw [he, xNorm_smul t (hv 6)]
  exact ht

/-- The selected solve has a genuine mass Hessian along the ray when
differentiation of its spatial integral is justified. -/
theorem onBranch_massRay {y v : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ}
    {solve : Amp → Aux} (h : Canonical.BH.onBranch y a 6 d B solve) (hd : 0 < d)
    (hy : SmoothEnergy y) (hv : SmoothEnergy (toEnergy units v))
    (hdom : DominatedMassRay (massRayDensity y solve v)) :
    let F := fun t => Energy.action units (packet y v t) 0 (solve (packet y v t))
    ContDiffAt ℝ 2 F 0 ∧
      iteratedDeriv 2 F 0 = ∫ x, deriv (deriv (massRayDensity y solve v · x)) 0 := by
  intro F
  have hstat := onBranch_stationary_packet h hd hy hv
  have hG : F =ᶠ[𝓝 0] fun t => ∫ x, massRayDensity y solve v t x :=
    hstat.mono fun _ hs => (massDensity_integral hs).2
  obtain ⟨hs, hh⟩ := integral_massRay_deriv hdom (hstat.mono fun _ hs => (massDensity_integral hs).1)
  exact ⟨hs.congr_of_eventuallyEq hG, (hG.iteratedDeriv_eq 2).trans hh⟩

/-- The wide continuation's selected solver itself defines one calibration
branch per entrance, once its actual ray densities have the stated bounds. -/
def calibrationBranch_onBranch {y : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ}
    {solve : Amp → Aux} (h : Canonical.BH.onBranch y a 6 d B solve) (hd : 0 < d)
    (hy : SmoothEnergy y)
    (hdom : ∀ v, Amplitude v → SmoothEnergy (toEnergy units v) →
      DominatedMassRay (massRayDensity y solve v)) : Branch y a where
  lift := solve
  base := h.1
  stationarity := ⟨d, hd, fun u hu hnear => (h.2 u hu hnear).1⟩
  smooth := fun v hv hvs => (onBranch_massRay h hd hy hvs (hdom v hv hvs)).1

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
variable (A : Canonical.BH.Continuation g J)

/-- The order-six radius and auxiliary jet envelope are common on the
compact entrance set. Every regular covariance direction uses the same lift. -/
theorem continuation_calibration_of_dominated_mass {K : Set ℝ} (hK : IsCompact K)
    (hdom : ∀ a ∈ K, ∀ v, Amplitude v → SmoothEnergy (toEnergy units v) →
      DominatedMassRay (massRayDensity (A.y a) (A.solve a) v)) :
    ∃ d > 0, ∃ B : ℕ → ℝ, ∀ a ∈ K,
      Canonical.BH.onBranch (A.y a) (A.a a) 6 d B (A.solve a) ∧
      ∃ M : Branch (A.y a) (A.a a), M.lift = A.solve a ∧
        ∀ v, Amplitude v → SmoothEnergy (toEnergy units v) →
          M.hessian v = ∫ x, deriv (deriv (massRayDensity (A.y a) (A.solve a) v · x)) 0 := by
  obtain ⟨I, _, _, hKI, _, _, _, d, hd, _, _, _, ⟨B, hB⟩, _⟩ := A.moves K hK
  refine ⟨d, hd, B, fun a ha => ⟨hB a (hKI ha), ?_⟩⟩
  have hy : SmoothEnergy (A.y a) := (A.lift a).2.1
  exact ⟨calibrationBranch_onBranch (hB a (hKI ha)) hd hy (hdom a ha), rfl,
    fun v hv hvs => (onBranch_massRay (hB a (hKI ha)) hd hy hvs (hdom a ha v hv hvs)).2⟩

/-- All supplied controls at an entrance share the selected mass branch.
The state, covariance decomposition and velocity are preserved. -/
theorem continuation_controls_of_dominated_mass {K : Set ℝ} (hK : IsCompact K)
    (hdom : ∀ a ∈ K, ∀ v, Amplitude v → SmoothEnergy (toEnergy units v) →
      DominatedMassRay (massRayDensity (A.y a) (A.solve a) v))
    {c : Constants} {x : Realized c} (w : Field x) (p : Composite.Prior)
    (ρ : ℝ → ℕ → ℝ → State x.H) (D : ∀ a n, Difference p n (A.tangent a p.date))
    (v : ℝ → ℕ → Amp) :
    ∃ T : ∀ a ∈ K, ∀ n, Control p w A a n,
      ∃ d > 0, ∃ B : ℕ → ℝ, ∀ a (ha : a ∈ K),
        Canonical.BH.onBranch (A.y a) (A.a a) 6 d B (A.solve a) ∧
        ∃ M : Branch (A.y a) (A.a a), M.lift = A.solve a ∧
          ∀ n, (T a ha n).ρ = ρ a n ∧ (T a ha n).diff = D a n ∧
            (T a ha n).velocity = v a n ∧ (T a ha n).mass = M ∧
            (T a ha n).agrees (A.solve a) := by
  obtain ⟨d, hd, B, hB⟩ := continuation_calibration_of_dominated_mass A hK hdom
  choose M hM _ using fun a (ha : a ∈ K) => (hB a ha).2
  refine ⟨fun a ha n => ⟨ρ a n, D a n, M a ha, v a n⟩, d, hd, B, fun a ha =>
    ⟨(hB a ha).1, M a ha, hM a ha, fun n => ⟨rfl, rfl, rfl, rfl, ?_⟩⟩⟩
  intro i
  change (M a ha).lift ∘ packet (A.y a) ((D a n).dir i) =ᶠ[𝓝 0]
    A.solve a ∘ packet (A.y a) ((D a n).dir i)
  rw [hM a ha]


end QG.Scalar.Geometry.Dirichlet
