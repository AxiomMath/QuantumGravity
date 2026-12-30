import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialPlanckLower
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialPlanckNeighborhood
import QG.Scalar.Fields.Transfers.NewtonNearOrdinary

/-! Uniform cone margin for the signed near list in the same physical
neighbourhood as the displaced Newton comparison. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition Fields Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Geometry.Dirichlet (amplitude_norm_of_X)
open private near_dyad_tail from QG.Scalar.Fields.Transfers.NewtonNearOrdinary

set_option autoImplicit false
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)

/-- Use the original free flux, the actual two rounded copies and
the whole physical near list. The reference centres and the
perturbed incident labels may move with the laboratory scale. -/
def TrialPlanckPositive (Q : Set Amp) : Prop :=
  ∃ ρ > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ Q, ∀ {f : Amp}, Amplitude f →
    (∀ u, Amplitude (weightAmp (labelWeight u) f)) → X 2 (toEnergy c f) →
    xNorm 2 (toEnergy c f) ≤ Real.sqrt (c.mass*a)/4 →
    normAmp (toEnergy c f - p) ≤ ρ →
    let y := toEnergy c f
    let e := normAmp y ^ 2
    ∃ I : Finset ℕ, I.card ≤ 5 ∧
      (∀ i, i ∈ I ↔ L*e/4 ≤ c.mass*a*scale i ∧ c.mass*a*scale i ≤ 4*(L*e)) ∧
      let γ (i : ℕ) := trialOrderedStageGamma (d.windows.stage (scale i))
      let w := newtonDyadWick d a (fun j => b j) ℓ f L
      0 < trialOrderedMarginFloor I γ / 2 * trialOrderedPhysicalDefect y ∧
      trialOrderedMarginFloor I γ / 2 * trialOrderedPhysicalDefect y ≤
        trialOrderedPhysicalDefect y + ∑ i ∈ I, newtonDyadValue d P f L i (w i)

set_option maxHeartbeats 1500000 in
theorem trialPlanckPositive
    (G : TrialShellBounds x.F.energy (P.rows d) (c.mass*a) (24*(c.mass/4800)/c.mass))
    (hP : P.controls) (hC : 0 < C₀) (ha : a ≤ 1)
    (hSmall : newtonOpeningBudget c * Real.sqrt a ≤ min 1 P.b₀)
    (hb : Tendsto b atTop atTop) (hslow : ∀ᶠ j in atTop, b j ≤ j)
    (hℓ : Tendsto ℓ atTop atTop) (S : Sectors x.H) (hFree : x.F = S.fock c.hbar)
    {Q : Set Amp} (hQ : ∀ p ∈ Q, Amplitude p ∧ 0 < normAmp p)
    (hK : IsCompact (ampLp '' Q)) (hflux : ∀ p ∈ Q, ‖flux p‖ ≤ normAmp p ^ 2 / 4) :
    TrialPlanckPositive d P Q := by
  obtain ⟨r,hr,hF⟩ := trialPlanckFlux_near hQ hK hflux
  obtain ⟨lo,hlo,hi,_,s,hs,hE⟩ := newton_energy_range hQ hK
  have hstage : Tendsto (fun i => d.windows.stage (scale i)) atTop atTop :=
    d.windows.unbounded.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  have hwidth := near_dyad_tail (B := hi) hlo G.scale_pos
    (Q := fun i => 1 ≤ ℓ (d.windows.stage (scale i))) ((hℓ.comp hstage).eventually_ge_atTop 1)
  refine ⟨min r s,lt_min hr hs,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),hwidth,
    trialPlanckSum_cone d P G hP hC ha hSmall hb hslow hℓ S hFree hlo]
    with L hL hwidthL hSum p hp f hf hW hy hY hnear y e
  have hy' := (amplitude_norm_of_X hy).1
  have hflux' := hF p hp hy' (hnear.trans (min_le_left _ _))
  have henergy := hE p hp hy' (hnear.trans (min_le_right _ _))
  obtain ⟨I,hcard,hI,hpos,hbound⟩ := hSum hf hW hy hY henergy.1
  have hdef : 0 < trialOrderedPhysicalDefect y := by
    unfold trialOrderedPhysicalDefect y
    linarith only [hflux',henergy.1,hlo]
  refine ⟨I,hcard,hI,mul_pos (half_pos hpos) hdef,hbound ?_⟩
  intro i hi hactive
  exact trialPlanckLower d P hP hSmall hL hf hy hY hflux' i
    (hwidthL e henergy i ((hI i).mp hi)).1 hactive 1

end QG.Scalar.Scattering
