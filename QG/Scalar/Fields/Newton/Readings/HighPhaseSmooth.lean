import QG.Scalar.Fields.Newton.Readings.HighPhaseSymmetry
import QG.Scalar.Laboratory.Newton.Flow.NewtonLinearizedAxis

/-! Smoothness and the physical symmetrizer estimates on a solved signed interval. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory Scattering Canonical.BH.RegularFlow Geometry.Dirichlet
open QG.Scalar.Geometry (x_add)
open private weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private abbrev E := ↥freeSpace

/-- The identity plus the interaction Hessian preserves all energy orders at
a smooth base when the interaction is translation invariant. -/
theorem high_phase_smooth {f : E → ℝ} (hPair : NewtonKernelPair f)
    (hSmooth : ContDiff ℝ ∞ (newtonGradient f))
    (hInvariant : ∀ b a, f (newtonTranslate b a) = f a)
    {y x : Amp} (hy : SmoothEnergy y) (hx : SmoothEnergy x) :
    SmoothEnergy (highPhaseSymmetrizer f (newtonPoint y) x) := by
  let S := highPhaseSymmetrizer f (newtonPoint y) x
  have hS₂ : X 2 S := high_phase_lift_X _ _
  have hPoint : newtonPoint S =
      newtonPoint x + fderiv ℝ (newtonGradient f) (newtonPoint y) (newtonPoint x) := by
    dsimp only [S, highPhaseSymmetrizer]
    rw [high_phase_lift_point, add_apply, ContinuousLinearMap.id_apply]
  have hDiff₂ : X 2 (S - x) := x_sub hS₂ (hx 2)
  have hRep : trialStrongPoint hDiff₂ =
      fderiv ℝ (newtonGradient f) (trialStrongPoint (hy 2)) (trialStrongPoint (hx 2)) := by
    rw [← newton_point_eq hDiff₂, newton_point_sub hS₂ (hx 2), hPoint, add_sub_cancel_left,
      newton_point_eq (hy 2), newton_point_eq (hx 2)]
  have hDiff := newton_linearization_smooth_energy hPair hSmooth hInvariant hy hx hDiff₂ hRep
  change SmoothEnergy S
  rw [← sub_add_cancel S x]
  exact fun m => x_add (hDiff m) (hx m)

/-- Jet bounds on the solved interval give smoothness, near-identity and
symmetry of the lifted Hessian on the signed flight, together with its
time-variation bound at the actual Hamiltonian velocity. -/
theorem high_phase_smooth_solved {f : E → ℝ} {y : ℝ → Amp} {z : Amp} {grad : Amp → Amp}
    {ρ t T δ : ℝ} (hPair : NewtonKernelPair f)
    (hInvariant : ∀ b a, f (newtonTranslate b a) = f a)
    (hSolve : solves ρ grad z y T) (ht : |t| < T)
    (hNearJets : ∀ s, |s| ≤ T → ∃ A B : ℝ, NewtonKernelJets 0 (newtonPoint (y s)) f A B (1 / 4))
    (hJets : ∀ s, |s| ≤ T → ∃ A B C : ℝ, NewtonKernelJets 1 (newtonPoint (y s)) f A B C ∧
      C * ‖newtonPoint (vectorField (grad (y s)))‖ ≤ δ) :
    let S (s : ℝ) := highPhaseSymmetrizer f (newtonPoint (y s))
    (∀ s ∈ uIcc 0 t, ∀ x, SmoothEnergy x → SmoothEnergy (S s x)) ∧
    (∀ s ∈ uIcc 0 t, ∀ x, SmoothEnergy x →
      normAmp (S s x - x) ≤ 1 / 4 * normAmp x) ∧
    (∀ s ∈ uIcc 0 t, ∀ x w, SmoothEnergy x → SmoothEnergy w →
      (pairAmp (S s x) w).re = (pairAmp x (S s w)).re) ∧
    (∀ s ∈ uIcc 0 t, ∀ p : ℝ → Amp, (∀ q, SmoothEnergy (p q)) →
      let v := vectorField (S s (p s))
      HasDerivAt (fun q => ampLp (p q)) (ampLp v) s →
        ∃ w : Amp, Amplitude w ∧ normAmp w ≤ δ * normAmp (p s) ∧
          HasDerivAt (fun q => ampLp (S q (p q))) (ampLp (S s v) + ampLp w) s) := by
  have hZero : |(0 : ℝ)| < T := by
    simpa only [abs_zero] using (abs_nonneg t).trans_lt ht
  have hInterior : uIcc 0 t ⊆ Ioo (-T) T :=
    ordConnected_Ioo.uIcc_subset (abs_lt.mp hZero) (abs_lt.mp ht)
  have hTime {s : ℝ} (hs : s ∈ uIcc 0 t) : |s| < T := abs_lt.mpr (hInterior hs)
  have hSmooth : ContDiff ℝ ∞ (newtonGradient f) := by
    obtain ⟨A, B, h⟩ := hNearJets t ht.le
    exact h.gradient.smooth
  have hS (s : ℝ) (hs : s ∈ uIcc 0 t) (x : Amp) (hx : SmoothEnergy x) :
      SmoothEnergy (highPhaseSymmetrizer f (newtonPoint (y s)) x) :=
    high_phase_smooth hPair hSmooth hInvariant
      (hSolve.2 s (abs_le.mp (hTime hs).le)).2.1 hx
  have hDeriv (s : ℝ) (hs : s ∈ uIcc 0 t) :
      HasDerivAt (fun q => newtonPoint (y q)) (newtonPoint (vectorField (grad (y s)))) s :=
    newton_point_derivative (solves_coordinates_hasDerivAt hSolve 2 s (abs_le.mp (hTime hs).le))
  refine ⟨hS, high_phase_symmetry hPair hDeriv
    (fun s hs => hNearJets s (hTime hs).le) (fun s hs => hJets s (hTime hs).le) ?_ hS⟩
  intro s hs
  refine ⟨1 / 4, ?_⟩
  have hNear : ∀ᶠ q in 𝓝[≠] s, |q| < T :=
    (continuous_abs.continuousAt.eventually_lt_const (hTime hs)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hNear] with q hq x
  obtain ⟨A, B, hJet⟩ := hNearJets q hq.le
  have hWeak := newton_weak_jet (n := 1) hPair hJet (by decide) (by decide)
    (fun _ => x) 0 zero_le_one (fun j hj => (hj (Fin.eq_zero j)).elim)
  simpa only [iteratedFDeriv_one_apply, Nat.sub_self, pow_zero, mul_one] using hWeak

end QG.Scalar.Fields
