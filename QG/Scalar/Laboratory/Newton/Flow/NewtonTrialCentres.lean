import QG.Scalar.Laboratory.NewtonDirect
import QG.Scalar.Laboratory.Newton.Flow.NewtonShortCentre
import QG.Scalar.Fields.Newton.Cubic.NewtonPositiveLoads
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialPlanckPositive
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialPlanckRays

/-! Compact fitted references with Planck positivity for the seven Newton trials. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay

set_option autoImplicit false

/-- The forward-sheared energy curve on the full signed entrance interval. -/
def newtonTrialCentres {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
    (z : Label) (t : ℝ) : Set Amp :=
  (fun s => newtonStrongCentre c (e.flow (energyData c z) s)) '' Icc (-t) t

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)

/-- One product tail gives compact positive reference families and the
Planck margin for every calibrated Newton trial. -/
theorem newton_trial_centres
    (G : TrialShellBounds x.F.energy (P.rows d) (c.mass*a) (24*(c.mass/4800)/c.mass))
    (hP : P.controls) (hC : 0 < C₀) (ha : a ≤ 1)
    (hSmall : newtonOpeningBudget c * Real.sqrt a ≤ min 1 P.b₀)
    (hb : Tendsto b atTop atTop) (hslow : ∀ᶠ j in atTop, b j ≤ j)
    (hℓ : Tendsto ℓ atTop atTop) (S : Sectors x.H) (hFree : x.F = S.fock c.hbar)
    {C : Chart c} (e : Canonical.Evolution C) (T : History → Tangent) (δ : ℝ)
    {R : ℝ} (hR : 0 < R) :
    NewtonTrialFits e T δ (fun z _ t =>
      let Q := newtonTrialCentres e z t
      (∀ w ∈ Q, Amplitude w ∧ 0 < normAmp w) ∧ IsCompact (ampLp '' Q) ∧
        (∀ w ∈ Q, ‖flux w‖ ≤ normAmp w ^ 2 / 4 ∧ X 2 w ∧ xNorm 2 w ≤ R) ∧
        TrialPlanckPositive d P Q) := by
  let fit (z : Label) (t : ℝ) : Prop :=
    let Q := newtonTrialCentres e z t
    (∀ w ∈ Q, Amplitude w ∧ 0 < normAmp w) ∧ IsCompact (ampLp '' Q) ∧
      (∀ w ∈ Q, ‖flux w‖ ≤ normAmp w ^ 2 / 4 ∧ X 2 w ∧ xNorm 2 w ≤ R) ∧
      TrialPlanckPositive d P Q
  change NewtonTrialFits e T δ (fun z _ t => fit z t)
  intro p q f E hCal
  have trial (z h : Label) (hz : NewtonTrial p q f E z h) :
      ∀ᶠ y : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0),
        Geometry.ShortSignedEntrance e T (y.1 • z) δ y.2 → fit (y.1 • z) y.2 := by
    filter_upwards [newton_short_centre e T δ (hz.ne_zero hCal) hR] with y hCentre
    intro hs
    obtain ⟨hAmp, hCompact, hBounds⟩ := hCentre (trialPlanckFlux_trial c hz y.1) hs
    exact ⟨hAmp, hCompact, hBounds, trialPlanckPositive d P G hP hC ha hSmall hb hslow hℓ S hFree
      hAmp hCompact (fun w hw => (hBounds w hw).1)⟩
  have pair (i j : Bool) := trial _ _ (.inl ⟨i, j, rfl, rfl⟩)
  have ref (j : Bool) := trial _ _ (.inr (.inl ⟨j, rfl, rfl⟩))
  have tensor := trial _ _ (.inr (.inr ⟨rfl, rfl⟩))
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (pair i),
    eventually_all.mpr ref, tensor] with y hPair hRef hTensor
  intro _ _ z h hz hs
  rcases hz with ⟨i, j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hPair i j hs
  · exact hRef j hs
  · exact hTensor hs

end QG.Scalar.Laboratory
