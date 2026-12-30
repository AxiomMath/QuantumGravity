import QG.Scalar.Geometry.Flow.MixedTransport
import QG.Scalar.Geometry.Flow.SecondEntrance
import QG.Scalar.Geometry.Flow.JointSlope

/-! Mixed second variations of the untruncated Einstein flow. The
inhomogeneous term comes from differentiating the actual Hamiltonian
generator along the perturbed solution, keeping the other tangent fixed. -/

noncomputable section
open Filter Set
open scoped Topology Interval
namespace QG.Scalar.Geometry.EinsteinFlow
open ScalarModel Canonical Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2200000

variable {c : Constants} (F : EinsteinFlow c)

/-- One size threshold and time numerator for all pairs of smooth
directions. The signed integral represents the mixed derivative in
every weighted space, including at the two public endpoints. -/
theorem second_variation :
    ∃ d > 0, d ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧
      ∀ {δ : ℝ} {x a w : Amp}, δ ∈ Ioc 0 d → SmoothEnergy x → xNorm 6 x ≤ δ →
        SmoothEnergy a → SmoothEnergy w →
        ∃ T > τ / δ, ∃ b : ℝ → Amp,
          (∀ s, |s| < T → SmoothEnergy (b s) ∧ ∀ m,
            HasDerivAt (fun h : ℝ => coordinates m (vectorField (F.gradient.linearization
              (F.flow (x + h • a) s) (F.tangent x w s)))) (coordinates m (b s)) 0) ∧
          (∀ m, ContinuousOn (coordinates m ∘ b) (Ioo (-T) T)) ∧
          ∀ t, |t| < T → ∃ u, SmoothEnergy u ∧ ∀ m,
            HasDerivAt (fun h : ℝ => coordinates m (F.tangent (x + h • a) w t)) (coordinates m u) 0 ∧
            HasDerivAt (fun h : ℝ => deriv
              (fun k : ℝ => coordinates m (F.flow (x + h • a + k • w) t)) 0) (coordinates m u) 0 ∧
            coordinates m u =
              ∫ s in (0:ℝ)..t, coordinates m (F.tangent (F.flow x s) (b s) (t-s)) := by
  obtain ⟨D, K, W⟩ := F.tangent_window
  obtain ⟨D₁, hD₁, _, hfirst⟩ := F.first_variation
  have W' : F.TangentWindow (min D D₁) K := by
    refine ⟨lt_min W.positive hD₁, (min_le_left ..).trans W.small, W.bound, ?_, ?_⟩
    · intro δ x hδ
      exact W.interval ⟨hδ.1, hδ.2.trans (min_le_left ..)⟩
    · intro P _ S x v t δ hδ
      exact W.continuous ⟨hδ.1, hδ.2.trans (min_le_left ..)⟩
  obtain ⟨d, hd, hdD, τ, hτ, hτF, hentry⟩ := W'.second_entrance
  refine ⟨d, hd, hdD.trans W'.small, τ, hτ, hτF, ?_⟩
  intro δ x a w hδ hx hsize ha hw
  obtain ⟨ε, hε, r, hr, T, hT, htime, hdata, hC⟩ := hentry hδ hx hsize ha
  let X (h : ℝ) := x + h • a
  let y (p : ℝ × ℝ) := F.flow (X p.1) p.2
  let v := F.tangent (X 0) w
  let O := Ioo (-r) r ×ˢ Ioo (-T) T
  have hX : X 0 = x := by simp [X]
  have hzero : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  have hT₀ : 0 < T := (div_pos hτ hδ.1).trans hT
  have hT₁ : T < F.time / ε := by linarith
  have hI (h : ℝ) (hh : h ∈ Ioo (-r) r) : F.TangentInterval K (X h) (F.time / ε) :=
    W'.interval hε (hdata h hh).1 (hdata h hh).2.1
  have hy (p : ℝ × ℝ) (hp : p ∈ O) : inBall F.gradient.radius (y p) ∧ SmoothEnergy (y p) := by
    obtain ⟨hball, hs, _⟩ := (hI p.1 hp.1).solved.2 p.2
      (abs_le.mp ((abs_lt.mpr hp.2).trans hT₁).le)
    exact ⟨⟨hball.1, hball.2.trans_le F.subset⟩, hs⟩
  have hv := (hI 0 hzero).equation w hw
  have hvS (s : ℝ) (hs : s ∈ Ioo (-T) T) : SmoothEnergy (v s) :=
    (hv s ((abs_lt.mpr hs).trans hT₁).le).1
  have hvC (m : ℕ) : ContinuousOn (coordinates m ∘ v) (Ioo (-T) T) :=
    fun s hs => ((hv s ((abs_lt.mpr hs).trans hT₁).le).2 m).continuousAt.continuousWithinAt
  obtain ⟨b, hb, cb, he⟩ := F.gradient.joint_velocity_slope hr hy hvS hC hvC
  refine ⟨T, hT, fun s => b (0,s), ?_, ?_, ?_⟩
  · intro s hs
    refine ⟨hb (0,s) ⟨hzero, abs_lt.mp hs⟩, ?_⟩
    have hz := (he s (abs_lt.mp hs)).1
    dsimp only [v, y, Function.comp_def] at hz
    rw [hX] at hz
    exact hz
  · intro m
    exact (cb m).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hs => ⟨hzero, hs⟩)
  · intro t ht
    obtain ⟨u, hu, hd⟩ := W'.differentiate (x := X) hε hr htime hdata hw
      (fun m => (hC m).continuousOn) hb cb (fun s hs => (he s hs).2) ht
    refine ⟨u, hu, fun m => ⟨(hd m).1, ?_, ?_⟩⟩
    · apply (hd m).1.congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hzero] with h hh
      obtain ⟨_, _, S, hS, hder⟩ := hfirst (δ := ε) ⟨hε.1, hε.2.trans (min_le_right ..)⟩
        (hdata h hh).1 (hdata h hh).2.1 hw
      exact ((hder m).2.1 t ((ht.trans hT₁).trans hS).le).deriv
    · have hi := (hd m).2
      rw [hX] at hi
      exact hi

/-- The second derivative on each affine ray is an actual derivative of
the first derivative with a single smooth representative across all orders. -/
theorem second_ray :
    ∃ d > 0, d ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧
      ∀ {δ : ℝ} {x a : Amp} {t : ℝ}, δ ∈ Ioc 0 d → SmoothEnergy x → xNorm 6 x ≤ δ →
        SmoothEnergy a → |t| ≤ τ / δ → ∃ u, SmoothEnergy u ∧ ∀ m,
          let f := fun h : ℝ => coordinates m (F.flow (x + h • a) t)
          HasDerivAt (deriv f) (coordinates m u) 0 ∧ iteratedDeriv 2 f 0 = coordinates m u := by
  obtain ⟨d, hd, hdF, τ, hτ, hτF, h⟩ := F.second_variation
  refine ⟨d, hd, hdF, τ, hτ, hτF, ?_⟩
  intro δ x a t hδ hx hsize ha ht
  obtain ⟨T, hT, _, _, _, hder⟩ := h hδ hx hsize ha ha
  obtain ⟨u, hu, hv⟩ := hder t (ht.trans_lt hT)
  refine ⟨u, hu, fun m => ?_⟩
  let f := fun h : ℝ => coordinates m (F.flow (x + h • a) t)
  have he (h : ℝ) : deriv (fun k : ℝ => coordinates m (F.flow (x + h • a + k • a) t)) 0 =
      deriv f h := by
    have hfun : (fun k : ℝ => coordinates m (F.flow (x + h • a + k • a) t)) =
        fun k => f (h + k) := by
      funext k
      simp only [f, add_smul, add_assoc]
    rw [hfun, deriv_comp_const_add, add_zero]
  have hh := (hv m).2.1
  simp_rw [he] at hh
  refine ⟨hh, ?_⟩
  change iteratedDeriv (1 + 1) f 0 = _
  rw [iteratedDeriv_succ, iteratedDeriv_one, hh.deriv]

end QG.Scalar.Geometry.EinsteinFlow
