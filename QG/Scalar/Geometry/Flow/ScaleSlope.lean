import QG.Scalar.Geometry.Flow.ScaleLimit
import QG.Scalar.Geometry.Dirichlet.VariationForcing

/-! Difference quotients and derivative representatives in the weighted scale. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Boson QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

/-- Fill the value of the amplitude difference quotient at the origin. -/
def filledSlope (x : ℝ → Amp) (w : Amp) (h : ℝ) : Amp :=
  if h = 0 then w else variationQuotient h (x h) (x 0)

/-- The derivative is a continuous filling of the punctured slope at each
weighted order, even if the parameter set has an endpoint at the origin. -/
theorem filledSlope_continuousOn {x : ℝ → Amp} {w : Amp} {S : Set ℝ}
    (h0 : (0 : ℝ) ∈ S) (hx : ∀ h ∈ S, SmoothEnergy (x h)) (_hw : SmoothEnergy w)
    (hc : ∀ m, ContinuousOn (coordinates m ∘ x) S)
    (hd : ∀ m, HasDerivAt (coordinates m ∘ x) (coordinates m w) 0) (m : ℕ) :
    ContinuousOn (coordinates m ∘ filledSlope x w) S := by
  let q (h : ℝ) := h⁻¹ • (coordinates m (x h) - coordinates m (x 0))
  have hq (h : ℝ) (hh : h ∈ S) (hne : h ≠ 0) :
      (coordinates m ∘ filledSlope x w) h = q h := by
    simp only [Function.comp_apply, filledSlope, ite_eq_right hne, variationQuotient, q]
    rw [coordinates_smul _ (x_sub (hx h hh m) (hx 0 h0 m)),
      coordinates_sub (hx h hh m) (hx 0 h0 m)]
  have he : EqOn (coordinates m ∘ filledSlope x w) (Function.update q 0 (coordinates m w)) S := by
    intro h hh
    by_cases hne : h = 0
    · subst h
      simp [filledSlope]
    · rw [Function.update_of_ne hne]
      exact hq h hh hne
  apply ContinuousOn.congr _ he
  intro h hh
  by_cases hne : h = 0
  · subst h
    rw [continuousWithinAt_update_same]
    have hl := hasDerivWithinAt_iff_tendsto_slope.mp ((hd m).hasDerivWithinAt (s := S))
    change Tendsto (fun h => slope (coordinates m ∘ x) 0 h) (𝓝[S \ {0}] 0) (𝓝 (coordinates m w)) at hl
    simpa only [slope_def_module, sub_zero, Function.comp_apply, q] using hl
  · have hqcont : ContinuousWithinAt q S h :=
      ((continuousAt_id.inv₀ hne).continuousWithinAt).smul
        ((hc m h hh).sub continuousWithinAt_const)
    have heq : Function.update q 0 (coordinates m w) =ᶠ[𝓝[S] h] q := by
      have hpic : ∀ᶠ y in 𝓝 h, y ≠ (0 : ℝ) := isOpen_ne.mem_nhds hne
      exact (hpic.filter_mono nhdsWithin_le_nhds).mono fun y hy => Function.update_of_ne hy _ _
    exact hqcont.congr_of_eventuallyEq heq (Function.update_of_ne hne _ _)

/-- Differentiating at every weighted order gives the coordinates of one
smooth energy amplitude. -/
theorem smooth_derivative {x : ℝ → Amp} {v : ℕ → Phase}
    (hx : ∀ᶠ h in 𝓝 (0 : ℝ), SmoothEnergy (x h))
    (hd : ∀ m, HasDerivAt (fun h => coordinates m (x h)) (v m) 0) :
    ∃ w, SmoothEnergy w ∧ ∀ m, coordinates m w = v m := by
  let q (h : ℝ) := variationQuotient h (x h) (x 0)
  have hx0 : SmoothEnergy (x 0) := mem_of_mem_nhds hx
  have hx' : ∀ᶠ h in 𝓝[≠] (0 : ℝ), SmoothEnergy (x h) := hx.filter_mono nhdsWithin_le_nhds
  have hq (m : ℕ) : ∀ᶠ h in 𝓝[≠] (0 : ℝ), X m (q h) :=
    hx'.mono fun h hh => variationQuotient_X h (hh m) (hx0 m)
  have hl (m : ℕ) : Tendsto (fun h => coordinates m (q h)) (𝓝[≠] (0 : ℝ)) (𝓝 (v m)) := by
    refine (hd m).tendsto_slope_zero.congr' ?_
    filter_upwards [hx'] with h hh
    change h⁻¹ • (coordinates m (x (0 + h)) - coordinates m (x 0)) =
      coordinates m (variationQuotient h (x h) (x 0))
    rw [zero_add, variationQuotient, coordinates_smul _ (x_sub (hh m) (hx0 m)),
      coordinates_sub (hh m) (hx0 m)]
  have hreal (m : ℕ) : ∃ y : Amp, X m y ∧ coordinates m y = v m :=
    freeSpace_realize_order m (freeSpace_closed.mem_of_tendsto (hl m)
      ((hq m).mono fun _ h => coordinates_mem_freeSpace_of_order h))
  choose y hy hyv using hreal
  have hphys (m : ℕ) : Tendsto (fun h => ampLp (q h)) (𝓝[≠] (0 : ℝ)) (𝓝 (ampLp (y m))) := by
    have hcoord : Tendsto (fun h => coordinates m (q h)) (𝓝[≠] (0 : ℝ))
        (𝓝 (coordinates m (y m))) := by rw [hyv]; exact hl m
    have hn := xNorm_sub_tendsto_of_coordinates (hy m) (hq m) hcoord
    have hyA := (amplitude_norm_of_order (hy m)).1
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hn
    filter_upwards [hq m] with h hh
    have hhA := (amplitude_norm_of_order hh).1
    rw [dist_eq_norm, ← ampLp_sub hhA hyA, ampLp_norm (amplitude_sub hhA hyA)]
    exact (amplitude_norm_of_order (x_sub hh (hy m))).2
  have he (m : ℕ) : y m =ᵐ[volume] y 0 :=
    ae_of_ampLp_eq (amplitude_norm_of_order (hy m)).1 (amplitude_norm_of_order (hy 0)).1
      (tendsto_nhds_unique (hphys m) (hphys 0))
  have hy0 (m : ℕ) : X m (y 0) := x_of_ae (hy m) (he m)
  exact ⟨y 0, hy0, fun m => (SmallBranch.coordinates_congr (hy m) (hy0 m) (he m)).symm.trans (hyv m)⟩

/-- A fixed parameter direction differentiates a smooth energy family with
one lost parameter derivative and no loss of weighted energy regularity. -/
theorem scale_direction {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {O : Set P} {n : ℕ} {z : P → Amp} (hO : IsOpen O)
    (hz : ∀ p ∈ O, SmoothEnergy (z p))
    (hd : ∀ m, ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞ω) (coordinates m ∘ z) O) (w : P) :
    ∃ v : P → Amp, (∀ p ∈ O, SmoothEnergy (v p)) ∧
      (∀ m, ContDiffOn ℝ n (coordinates m ∘ v) O) ∧
      ∀ p ∈ O, ∀ m, HasDerivAt (fun h : ℝ => coordinates m (z (p + h • w)))
        (coordinates m (v p)) 0 := by
  let V (m : ℕ) (p : P) := fderiv ℝ (coordinates m ∘ z) p w
  have hline (p : P) : HasDerivAt (fun h : ℝ => p + h • w) w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add p
  have hdV (p : P) (hp : p ∈ O) (m : ℕ) :
      HasDerivAt (fun h : ℝ => coordinates m (z (p + h • w))) (V m p) 0 := by
    have h₁ : ((n + 1 : ℕ) : ℕ∞ω) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    have hd' := ((hd m).differentiableOn h₁ p hp).differentiableAt (hO.mem_nhds hp)
    exact hd'.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline p) (by simp)
  have hreal (p : P) (hp : p ∈ O) :
      ∃ v, SmoothEnergy v ∧ ∀ m, coordinates m v = V m p := by
    have hpre : ∀ᶠ h in 𝓝 (0 : ℝ), p + h • w ∈ O :=
      (hline p).continuousAt.eventually_mem (hO.mem_nhds (by simpa only [zero_smul, add_zero] using hp))
    exact smooth_derivative (hpre.mono fun _ hh => hz _ hh) (hdV p hp)
  classical
  let v (p : P) := if hp : p ∈ O then (hreal p hp).choose else 0
  have hv (p : P) (hp : p ∈ O) : SmoothEnergy (v p) ∧ ∀ m, coordinates m (v p) = V m p := by
    dsimp only [v]
    rw [dite_eq_left hp]
    exact (hreal p hp).choose_spec
  refine ⟨v, fun p hp => (hv p hp).1, ?_, ?_⟩
  · intro m
    have hn : (n : ℕ∞ω) + 1 ≤ ((n + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast (le_rfl : n + 1 ≤ n + 1)
    have hV : ContDiffOn ℝ n (V m) O :=
      ((hd m).fderiv_of_isOpen hO hn).clm_apply contDiffOn_const
    exact hV.congr fun p hp => (hv p hp).2 m
  · intro p hp m
    rw [(hv p hp).2 m]
    exact hdV p hp m

end QG.Scalar.Geometry.Dirichlet
