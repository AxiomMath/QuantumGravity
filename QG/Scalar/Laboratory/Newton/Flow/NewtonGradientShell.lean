import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyMotion
import QG.Scalar.Laboratory.Newton.Flow.NewtonInversePath

/-! Low frequencies for the solved physical energy. The uniform
order-two bound and inverse-frequency allowance follow from the
finite dynamics before testing the gradient on a shrinking ball. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Geometry.Dirichlet
open QG.Scalar.Geometry (xNorm_le_coordinates)
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)

/-- A small-ball estimate on the gradient of the actual finite energy,
uniform on the strong phase ball at bounded inverse-frequency norm. -/
def NewtonGradientShell : Prop :=
  ∀ {lo : ℝ}, 0 < lo → ∀ R ≥ (0:ℝ), ∃ B ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop,
    ∀ hL : 0 < L, ∀ I : Finset ℕ, NewtonDyadList (c.mass*a) lo (c.mass*a/4) L I →
      (∀ i ∈ I, NewtonKernelPair (newtonPhysicalRow d P hL i)) →
      ∀ {y g : Amp}, X 2 y → xNorm 2 y < newtonPhaseRadius c a →
        Amplitude (weightAmp newtonInverseFrequency y) →
        normAmp (weightAmp newtonInverseFrequency y) ≤ R → X 2 g →
        newtonPoint g = newtonGradient (newtonPhysicalEnergy d P hL I) (newtonPoint y) →
        ∀ u ∈ Ioc (0:ℝ) 1, normAmp ((Metric.ball (0:Space3) u).indicator g) ≤ B * Real.sqrt u

/-- Include the free gradient in the uniform order-two estimate. -/
private theorem full_gradient_bound {r D : ℝ} {k : ℕ} {F : E → ℝ}
    (h : NewtonInteraction F r D k) {y g : Amp} (hy : X 2 y) (hY : xNorm 2 y < r)
    (hg : X 2 g) (he : newtonPoint g =
      newtonGradient (fun z => strongFree z + F z) (newtonPoint y)) :
    xNorm 2 g ≤ Real.sqrt (Fintype.card Component) * (r + D) := by
  have hZ := (newton_point_norm_le hy).trans hY.le
  have hu : ‖newtonPoint g‖ ≤ r + D := by
    rw [he,newton_gradient_eq (h.gradient _)]
    exact (norm_add_le _ _).trans (add_le_add hZ (h.jets _ hZ).2.gradient.value)
  rw [newton_point_eq hg] at hu
  exact (xNorm_le_coordinates hg).trans (mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _))

/-- The inverse weight is propagated on a strict time margin. The
constant and the lower cutoff on L precede the entering amplitude. -/
theorem newton_path_shell (shell : NewtonGradientShell d P) {lo D R τ : ℝ}
    (hlo : 0 < lo) (hD : 0 ≤ D) (hR : 0 ≤ R) (ht : 0 ≤ τ) :
    let r := newtonPhaseRadius c a
    ∃ B ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ I : Finset ℕ,
      NewtonDyadList (c.mass*a) lo (c.mass*a/4) L I →
      (∀ i ∈ I, NewtonKernelPair (newtonPhysicalRow d P hL i)) →
      ∀ {k : ℕ}, NewtonInteraction (fun z => ∑ i ∈ I, newtonPhysicalRow d P hL i z) r D k →
      ∀ {x : Amp} {y : ℝ → Amp} {grad : Amp → Amp}, Amplitude x →
        Amplitude (weightAmp (labelWeight 0) x) →
        normAmp (weightAmp (labelWeight 0) x) ≤ R → X 2 (toEnergy c x) →
        NewtonFinitePath (newtonPhysicalEnergy d P hL I) r τ (toEnergy c x) y grad →
        ∃ T > τ, solves (r+1) grad (toEnergy c x) y T ∧
          ∀ s, |s| ≤ T → X 2 (grad (y s)) ∧ xNorm 2 (grad (y s)) ≤ B ∧
            ∀ u ∈ Ioc (0:ℝ) 1, normAmp ((Metric.ball (0:Space3) u).indicator (grad (y s))) ≤
              B * Real.sqrt u := by
  intro r
  let U := Real.sqrt (Fintype.card Component) * (r + D)
  have hr : 0 < r := newton_phase_radius_pos c A.a_pos
  have hU : 0 ≤ U := by unfold U; positivity
  let V := Real.sqrt c.hbar * R + U * (τ+1)
  obtain ⟨B,hB,test⟩ := shell hlo V (by unfold V; positivity)
  refine ⟨max U B,hB.trans (le_max_right _ _),?_⟩
  filter_upwards [test] with L estimate hL I hI pair k jets x y grad hx hw hN hz yPath
  obtain ⟨T,hT,sol,inside⟩ := yPath.extend
  have bound (s : ℝ) (hs : |s| ≤ T) : xNorm 2 (grad (y s)) ≤ U :=
    full_gradient_bound jets (sol.2 s (abs_le.mp hs)).1.1 (inside s hs)
      (yPath.gradient s).1 (yPath.gradient s).2
  obtain ⟨ha,hInit⟩ := newton_inverse_frequency c hx hw
  have inv := newton_inverse_path sol (ht.trans hT.le) hU hz ha
    (hInit.trans (mul_le_mul_of_nonneg_left hN (Real.sqrt_nonneg _)))
    (fun s hs => ⟨(yPath.gradient s).1,
      (amplitude_norm_of_X (yPath.gradient s).1).2.trans (bound s hs)⟩)
  refine ⟨min T (τ+1),lt_min hT (lt_add_one τ),⟨sol.1,fun s hs =>
    sol.2 s (abs_le.mp ((abs_le.mpr hs).trans (min_le_left _ _)))⟩,?_⟩
  intro s hs
  obtain ⟨hsT,hsτ⟩ := le_min_iff.mp hs
  obtain ⟨hi,hiB⟩ := inv s hsT
  obtain ⟨hg,he⟩ := yPath.gradient s
  refine ⟨hg,(bound s hsT).trans (le_max_left _ _),?_⟩
  intro u hu
  exact (estimate hL I hI pair (sol.2 s (abs_le.mp hsT)).1.1 (inside s hsT) hi
    (hiB.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsτ hU))) hg he u hu).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

end QG.Scalar.Laboratory
