import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyCap
import QG.Scalar.Laboratory.Newton.Flow.NewtonFinitePath

/-! The finite Hamiltonian solution on every signed Newton reading.
All cutoffs, shell lists and background data are the installed ones. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Geometry.Dirichlet
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

section

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)

/-- A single list covers the entire signed trajectory and every
admissible entry. The high bound precedes the requested accuracy. -/
def NewtonEnergyMotion (q : ℝ → Amp) (τ : ℝ) : Prop :=
  let r := newtonPhaseRadius c a
  let hi := c.mass*a/4
  NewtonOrbit c r τ q ∧ ∃ lo > (0:ℝ), ∀ k ≥ 6, ∃ D > (0:ℝ),
    ∀ U ≥ (0:ℝ), ∃ B > (0:ℝ), ∀ ε > (0:ℝ), ∃ η > (0:ℝ), ∀ᶠ L : ℝ in atTop,
    ∀ hL : 0 < L, ∃ I : Finset ℕ, NewtonDyadList (c.mass*a) lo hi L I ∧
      (∀ i ∈ I, NewtonKernelPair (newtonPhysicalRow d P hL i)) ∧
      NewtonInteraction (fun z => ∑ i ∈ I, newtonPhysicalRow d P hL i z) r D k ∧
      ∀ {w : Amp}, SmoothEnergy w → xNorm k w ≤ U → normAmp (w - q 0) ≤ η →
      ∃ y grad, NewtonFinitePath (newtonPhysicalEnergy d P hL I) r τ w y grad ∧
        ∀ s, |s| ≤ τ → xNorm k (y s) ≤ B ∧ xNorm 2 (y s - q s) ≤ ε ∧
          normAmp (y s)^2 ∈ Icc lo hi

end

/-- One scale cap works before the design, moment order, initial bound
and accuracy. The solved equation uses the unbounded physical
Hamiltonian multiplier at every weighted order. -/
theorem newton_energy_motion (c : Constants) :
    ∃ a₀ > (0:ℝ), ∀ {x : Realized c} {U : RadialDelay.UpperMesh} {a C₀ : ℝ}
        {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c U)
        {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀),
      TrialShellBounds x.F.energy (P.rows d) (c.mass*a) (24*(c.mass/4800)/c.mass) →
      P.controls → 0 < C₀ → a ≤ a₀ → Tendsto b atTop atTop →
      (∀ᶠ j in atTop, b j ≤ j) → Tendsto ℓ atTop atTop →
      ∀ (S : Sectors x.H), x.F = S.fock c.hbar →
      ∀ {C : Chart c} (e : Canonical.Evolution C) (T : History → Tangent) (δ : ℝ),
      NewtonTrialFits e T δ (fun z _ t =>
        NewtonEnergyMotion d P (fun s => newtonStrongCentre c (e.flow (energyData c z) s)) t) := by
  obtain ⟨r,K,M,hr,hK,hM,jets⟩ := newton_energy_jets c
  obtain ⟨r',K',hr',hK',limit⟩ := newton_energy_limit c
  obtain ⟨a₀,ha₀,cap⟩ := newton_energy_cap c (lt_min hr hr') (hK.trans_le (le_max_left K K')) hM
  refine ⟨a₀,ha₀,?_⟩
  intro x U a C₀ m b ℓ d A P G hP hC ha hb hslow hℓ S hFree C e T δ
  obtain ⟨h₁,hSmall,hCap,hR,hV,hBudget,hUnit⟩ := cap ⟨A.a_pos,ha⟩ P hP
  have hOrbit := newton_orbit_trials d P G hP hC h₁ hSmall hCap hb hslow hℓ S hFree e T δ
  have hrad := newton_phase_radius_pos c A.a_pos
  let t := 4 * Real.sqrt (c.mass*a)
  have ht : 0 < t := mul_pos (by norm_num) (Real.sqrt_pos.mpr G.scale_pos)
  have hV₁ := (mul_le_mul_of_nonneg_right (le_max_left K K') (pow_nonneg ht.le 7)).trans hV
  have hV₂ := (mul_le_mul_of_nonneg_right (le_max_right K K') (pow_nonneg ht.le 7)).trans hV
  let hi := c.mass*a/4
  have hhi : 4*hi ≤ c.mass*a := by unfold hi; linarith
  intro p q₀ f E hCal
  filter_upwards [hOrbit p q₀ f E hCal] with a₁ ready hα hTime z h hz he
  let q := fun s => newtonStrongCentre c (e.flow (energyData c (a₁.1 • z)) s)
  obtain ⟨orb,compact,ref,lo,hlo,range,σ,hσ,stable⟩ := ready hα hTime z h hz he
  refine ⟨orb,lo,hlo,?_⟩
  intro k hk
  obtain ⟨D,hD,uniform⟩ := jets d P (hR.trans (min_le_left _ _)) hV₁ hBudget hUnit G hb hℓ
    hlo hhi k
  refine ⟨D,hD,?_⟩
  intro R hR₀
  obtain ⟨B,hB,solve⟩ := newton_finite_path orb hrad hk hD.le hR₀
  refine ⟨B,hB,?_⟩
  intro ε hε
  obtain ⟨η,hη,track⟩ := solve (min ε σ) (lt_min hε hσ)
  refine ⟨η,hη,?_⟩
  have consistent := limit d P ht (hR.trans (min_le_right _ _)) hV₂ G hb hℓ
    compact ref hlo hhi range hη
  filter_upwards [uniform,consistent] with L hList accurate hL
  obtain ⟨I,hI⟩ := newton_dyad_list_exists (lo := lo) (hi := hi) G.scale_pos hL
  obtain ⟨pair,interaction⟩ := hList hL I hI
  have error : NewtonGradientAccuracy c q a₁.2
      (fun u => ∑ i ∈ I, newtonPhysicalRow d P hL i u) η := by
    intro s hs
    exact accurate hL I hI pair _ ⟨q s,⟨s,abs_le.mp hs,rfl⟩,rfl⟩
  obtain ⟨N,split⟩ := (newton_energy_truncation d P hL I).exists
  refine ⟨I,hI,pair,interaction,?_⟩
  intro w hw hW near
  obtain ⟨y,grad,path,bound⟩ := track interaction error N (Φ := newtonBandEnergy d P hL I)
    split (newton_band_energy_scalar d P hL I).1
    (newton_band_gradient_scalar_continuous d P hL I N) hw hW near
  refine ⟨y,grad,path,?_⟩
  obtain ⟨T',hT',sol,inside⟩ := path.extend
  intro s hs
  have hS := hs.trans hT'.le
  have hy := (sol.2 s (abs_le.mp hS)).1.1
  obtain ⟨high,close⟩ := bound s hs
  have dist := (amplitude_norm_of_X (x_sub hy (orb.smooth s hs 2))).2.trans close
  exact ⟨high,close.trans (min_le_left _ _),stable s hs _ hy (dist.trans (min_le_right _ _)),
    newton_phase_energy_upper A.a_pos hy (inside s hS).le⟩

end QG.Scalar.Laboratory
