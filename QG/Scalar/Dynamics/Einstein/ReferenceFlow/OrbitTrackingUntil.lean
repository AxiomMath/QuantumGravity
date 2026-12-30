import QG.Scalar.Laboratory.Newton.Flow.NewtonOrbitTracking
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitReferenceInterval

/-! Physical tracking on a shorter signed interval from a reference gradient
estimate and the weak chord bounds. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical.BH.RegularFlow
open QG.Scalar.Geometry (lower_X x_add xNorm_nonneg)
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- One gradient tolerance gives a uniform physical tracking error on every
shorter signed interval where the actual evolution passes the chord test. -/
theorem orbit_tracking_until {c : Constants} {a r τ : ℝ} {q : ℝ → Amp} {u : Amp}
    (h : OrbitReference c a r τ u q) {K D ε : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D) (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ {f : E → ℝ}, NewtonKernelPair f →
      (∀ {y : Amp}, SmoothEnergy y → xNorm 6 y ≤ r → ∃ g : Amp,
        SmoothEnergy g ∧ newtonPoint g = newtonGradient f (newtonPoint y) ∧ xNorm 6 g ≤ D) →
      NewtonGradientAccuracy c q τ f η →
      ∀ {T ρ : ℝ} {y : ℝ → Amp} {z : Amp} {grad : Amp → Amp}, 0 ≤ T → T ≤ τ →
        solves ρ grad z y T → normAmp (y 0 - q 0) ≤ η →
        (∀ t, |t| ≤ T → X 2 (grad (y t)) ∧
          newtonPoint (grad (y t)) = newtonPoint (y t) + newtonGradient f (newtonPoint (y t)) ∧
          NewtonEnergyChord (fun z => strongFree z + f z) (newtonPoint (y t)) (newtonPoint (q t))
            (deriv (newtonPoint ∘ q) t) K) →
        ∀ t, |t| ≤ T → normAmp (y t - q t) ≤ ε := by
  obtain ⟨_, _, speed⟩ := h.orbit.equation
  obtain ⟨δ, hδ, close⟩ := newton_physical_stability_until hK h.orbit.time hε
  obtain ⟨ν, hν, test⟩ := newton_velocity_accuracy (add_nonneg hD zero_le_one) hδ
  have hr : 0 ≤ r := by
    have hZero : |(0 : ℝ)| ≤ τ := abs_zero.le.trans h.orbit.time
    have hBound := (xNorm_nonneg 6 (q 0)).trans (h.six 0 hZero)
    linarith only [hBound]
  refine ⟨min δ ν, lt_min hδ hν, ?_⟩
  intro f hf hRepresentative accuracy T ρ y z grad hT hTτ sol init data
  let F (x : E) := strongFree x + f x
  let p := newtonPoint ∘ y
  let b := newtonPoint ∘ q
  have hF (x : E) : HasFDerivAt F (trialWeakPhasePair (x + newtonGradient f x)) x := by
    rw [map_add]
    exact (strongFree_hasFDerivAt x).fun_add (hf x)
  have hy (s : ℝ) (hs : |s| ≤ T) : X 2 (y s) := (sol.2 s (abs_le.mp hs)).1.1
  have hq (s : ℝ) (hs : |s| ≤ T) : SmoothEnergy (q s) := h.orbit.smooth s (hs.trans hTτ)
  have h0 : |(0 : ℝ)| ≤ T := abs_zero.le.trans hT
  have initial : weakNorm (p 0 - b 0) ≤ δ :=
    (newton_point_distance (hy 0 h0) (hq 0 h0 2)).trans_le (init.trans (min_le_left _ _))
  suffices tracked : ∀ t, |t| ≤ T → weakNorm (p t - b t) ≤ ε by
    exact fun t ht => (newton_point_distance (hy t ht) (hq t ht 2)).symm.trans_le (tracked t ht)
  refine close hT hTτ F p b initial ?_
  intro t ht
  have htτ := ht.trans hTτ
  obtain ⟨hG, _, g, hg, hgRep, hv, hd⟩ := speed t htτ
  obtain ⟨hx, rep, chord⟩ := data t ht
  obtain ⟨j, hj, hjRep, hjBound⟩ := hRepresentative (hq t ht)
    ((h.six t htτ).trans (half_le_self hr))
  let w := q t + j
  have hw : SmoothEnergy w := fun m => x_add (hq t ht m) (hj m)
  have hwRep : newtonPoint w = b t + newtonGradient f (b t) := by
    rw [show w = q t + j from rfl, newton_point_add (hq t ht 2) (hj 2), hjRep]
    rfl
  have hDerivative : HasFDerivAt F (trialWeakPhasePair (newtonPoint w)) (b t) := by
    rw [hwRep]
    exact hF (b t)
  have hFinite : weakNorm (newtonPoint w - newtonPoint g) ≤ ν := by
    rw [← newton_gradient_eq hDerivative, hgRep]
    exact (accuracy t htτ).trans (min_le_right _ _)
  have hStrong : ‖newtonPoint w - newtonPoint g‖ ≤ D + 1 := by
    have hg' : newtonPoint g = b t + (trialEinsteinPhysicalGradient c).gradient (b t) :=
      hgRep.trans (add_comm _ _)
    change newtonPoint j = newtonGradient f (b t) at hjRep
    rw [hwRep, hg', add_sub_add_left_eq_sub, ← hjRep]
    have hjStrong := (newton_point_norm_le (hj 2)).trans
      ((lower_X (by decide : 2 ≤ 6) (hj 6)).2.trans hjBound)
    exact (norm_sub_le _ _).trans (add_le_add hjStrong hG)
  have hvw := newton_vector_smooth hw 2
  have hY : X 2 (vectorField (grad (y t))) := ((sol.2 t (abs_le.mp ht)).2.2 2).1
  refine ⟨grad (y t), w, hx, hw 2, hY, hvw, ?_, hDerivative,
    newton_point_derivative (solves_coordinates_hasDerivAt sol 2 t (abs_le.mp ht)),
    hd.differentiableAt, ?_, chord⟩
  · rw [rep]
    exact hF (p t)
  · change weakNorm (newtonPoint (vectorField w) - deriv (fun s => newtonPoint (q s)) t) ≤ δ
    rw [hd.deriv]
    exact test (hw 2) hg hvw hv hStrong hFinite

end QG.Scalar.Dynamics.Einstein
