import QG.Scalar.Dynamics.Radiation.Trials.BroadEntry
import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialGradient
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadTrialRay
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadTrialEnergy

/-! Derivatives and gradient bounds along the fitted closing segment. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Scattering
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry (x_smul)
open QG.Scalar.Geometry.Dirichlet (x_sub)

set_option autoImplicit false

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)

/-- The gradient determines the signed energy derivative on the closing ray,
where its error from the free gradient is uniformly fourth order in the signal. -/
theorem broad_trial_segment {X : Realized c} {e : Canonical.Background X} {d : History}
    {L b : ℕ → ℝ} {x : ℕ → Amp} {r : Amp} {g : ℕ → ℝ → Amp}
    (hs : SmallSignal L b) (hx : BroadEntry c L b x) (hr : Canonical.ReturnWave e d r)
    (hy : FittedReturn e d b (fun n => toEnergy c (x n))) (hG : BroadTrialEstimate S trial)
    (hg : ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      BroadTrialGradient c (broadTrialEnergy S trial (L n)) (t • toEnergy c (x n)) (g n t)) :
    let z := fun n => toEnergy c (x n)
    (∀ᶠ n in atTop, broadTrialEnergy S trial (L n) 0 = 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => broadTrialEnergy S trial (L n) (u • z n))
        (2 * (pairAmp (g n t) (z n)).re) t) ∧
    (∀ m : ℕ, ∃ K ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ScalarModel.X m (g n t - t • z n) ∧ xNorm m (g n t - t • z n) ≤ K * |b n|^4) := by
  dsimp only
  refine ⟨?_, hy.trial_ray_price (g := g) hr hs ?_⟩
  · filter_upwards [hs.1.eventually_ge_atTop 0, hg] with n hL hGrad
    refine ⟨broad_trial_energy_zero S trial hL, ?_⟩
    intro t ht
    let z := toEnergy c (x n)
    have hLocal := (hGrad t ht).2 (x n) (hx.input.valid n) (hx.input.weighted n)
    have hShift : HasDerivAt (fun u : ℝ => u - t) 1 t := (hasDerivAt_id' t).sub_const t
    have hRay (u : ℝ) : t • z + (u - t) • z = u • z := by
      rw [← add_smul, show t + (u - t) = u by ring]
    change HasDerivAt (fun u : ℝ => broadTrialEnergy S trial (L n) (u • z))
      (2 * (pairAmp (g n t) z).re) t
    simpa only [Function.comp_def, hRay, mul_one, z] using hLocal.comp_of_eq t hShift (sub_self t).symm
  · intro m
    obtain ⟨k, K, hK, ε, hε, hEstimate⟩ := hG m
    refine ⟨k, K, hK, ε, hε, ?_⟩
    filter_upwards [hs.1.eventually hEstimate, hg] with n hEstimate hGrad
    intro t ht hSmall
    have hSmooth : SmoothEnergy (t • toEnergy c (x n)) := fun j => x_smul t (hy.1 n j)
    exact ⟨x_sub ((hGrad t ht).1 m) (hSmooth m), hEstimate _ _ hSmooth (hGrad t ht) hSmall⟩

end QG.Scalar.Dynamics.Radiation
