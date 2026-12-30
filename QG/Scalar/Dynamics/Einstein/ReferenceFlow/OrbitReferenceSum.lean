import QG.Scalar.Fields.Newton.Evolution.HighLiveShell
import QG.Scalar.Laboratory.Newton.Flow.NewtonDyadGradientSum
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyJets
import QG.Scalar.Laboratory.Newton.Flow.NewtonGradientError

/-! Exact dyadic gradient summation on the live list and its weak error bound. -/

noncomputable section

open Set
open scoped BigOperators

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering
open Canonical.CellRegion (scale)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry.Dirichlet (freeSpace)
open QG.Scalar.Laboratory
  (newtonDyadGradient newtonGradient newton_dyad_gradient_off newton_dyad_gradient_sum
    newton_energy_near newton_gradient_error)
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false

variable {c : Constants} {A : CollisionData} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ}

/-- The differentiated partition sums to the uncut gradient on the incident live list. -/
theorem orbit_reference_sum (S : RadialRegistration.Selection c A)
    (trial : ChosenTrial S.fit completedSectors b ℓ C₀)
    {d₀ e L : ℝ} {B : Finset ℕ} (h : HighLive (c.mass * S.blocks.a) d₀ B)
    (hd₀ : 0 < d₀) (he : 0 < e) (hE : 2 * (c.mass * S.blocks.a) < L * e)
    (hd : L * e ∈ Icc (31/32 * d₀) (33/32 * d₀))
    (R : ℝ) (x g : ↥freeSpace) :
    (∑ i ∈ B, newtonDyadGradient c S.blocks.a (L / scale i) e R x g) = g := by
  have ha : 0 < c.mass * S.blocks.a := trial.bounds.scale_pos
  have hMass : 0 < L * e := (mul_pos (by norm_num) ha).trans hE
  have hL : 0 < L := pos_of_mul_pos_left hMass he.le
  obtain ⟨inside, outside⟩ := h.move hd₀ hd
  obtain ⟨I, _, hNear⟩ := newton_energy_near S.design trial.stages trial.bounds (L * e)
  change ∀ i, i ∈ I ↔
    L * e / 4 ≤ c.mass * S.blocks.a * scale i ∧
      c.mass * S.blocks.a * scale i ≤ 4 * (L * e) at hNear
  have hBI : B ⊆ I := by
    intro i hi
    obtain ⟨hLo, hHi⟩ := inside i hi
    exact (hNear i).mpr (by constructor <;> linarith only [hLo, hHi, hMass])
  have hOff (i : ℕ) (hi : i ∉ B) :
      newtonDyadGradient c S.blocks.a (L / scale i) e R x g = 0 := by
    apply newton_dyad_gradient_off c S.blocks.a_pos
    intro hSupport
    have hScale : 0 < scale i := by unfold scale; positivity
    have hLo : (5 / 8 * (c.mass * S.blocks.a)) * scale i ≤ L * e :=
      (le_div_iff₀ hScale).mp (by simpa only [div_mul_eq_mul_div] using hSupport.1)
    have hHi : L * e ≤ (7 / 4 * (c.mass * S.blocks.a)) * scale i :=
      (div_le_iff₀ hScale).mp (by simpa only [div_mul_eq_mul_div] using hSupport.2)
    have hPos := mul_pos ha hScale
    rcases outside i hi with hLow | hHigh
    · linarith only [hLo, hLow, hPos]
    · linarith only [hHi, hHigh, hPos]
  calc
    _ = ∑ i ∈ I, newtonDyadGradient c S.blocks.a (L / scale i) e R x g :=
      Finset.sum_subset hBI fun i _ hi => hOff i hi
    _ = g := newton_dyad_gradient_sum c S.blocks.a_pos he hL hE I hNear R x g

/-- Individual errors on the same live list control the weak gradient of the
total energy, including its free term. -/
theorem orbit_reference_gradient_error (S : RadialRegistration.Selection c A)
    (trial : ChosenTrial S.fit completedSectors b ℓ C₀)
    {d₀ e L : ℝ} {B : Finset ℕ} (h : HighLive (c.mass * S.blocks.a) d₀ B)
    (hd₀ : 0 < d₀) (he : 0 < e) (hE : 2 * (c.mass * S.blocks.a) < L * e)
    (hd : L * e ∈ Icc (31/32 * d₀) (33/32 * d₀))
    (R : ℝ) (x g : ↥freeSpace) (f : ℕ → ↥freeSpace → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hDeriv : ∀ i ∈ B, HasFDerivAt (f i) (trialWeakPhasePair (newtonGradient (f i) x)) x)
    (hError : ∀ i ∈ B, weakNorm (newtonGradient (f i) x -
      newtonDyadGradient c S.blocks.a (L / scale i) e R x g) ≤ ε) :
    weakNorm (newtonGradient (fun z => strongFree z + ∑ i ∈ B, f i z) x - (x + g)) ≤ 5 * ε := by
  have hCard : B.card ≤ 5 := (h.card trial.bounds.scale_pos).trans (by decide)
  have hBound := newton_gradient_error (I := B) (J := B) hDeriv (subset_refl _) hCard
    (fun _ hi hNot => (hNot hi).elim) hε hError
  rw [orbit_reference_sum S trial h hd₀ he hE hd R x g] at hBound
  exact hBound

end QG.Scalar.Dynamics.Einstein
