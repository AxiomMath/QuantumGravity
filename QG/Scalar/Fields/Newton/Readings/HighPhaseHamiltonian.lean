import QG.Scalar.Fields.Newton.Evolution.HighLiveShell
import QG.Scalar.Fields.Newton.Readings.HighTrialRow
import QG.Scalar.Fields.Newton.Readings.HighPhaseSum

/-! The exact signed Hamiltonian of the incident bank. The cutoff only
enters its factorization, never the value of the physical energy. -/

noncomputable section

open Filter Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Laboratory Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Geometry.Dirichlet (freeSpace)
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private strongFree_eq_half_pair from QG.Scalar.Laboratory.Newton.Flow.NewtonCutPair

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private abbrev E := ↥freeSpace

/-- All live dyads see the same eventual parameter tests. The dilation
on each retained row contracts frequencies in the energy chart. -/
theorem high_live_scales {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ {e : ℝ} {B : Finset ℕ}, e ≤ a/4 →
      L^(99/100:ℝ) ≤ L*e → HighLive a (L*e) B →
      ∀ i ∈ B, N ≤ i ∧ 1 ≤ L / scale i := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 99/100)).eventually_gt_atTop
      (2*(a*scale N))] with L hL hLarge
  intro e B he hd hLive i hi
  have hd₀ : 0 < L*e := (Real.rpow_pos_of_pos hL _).trans_le hd
  have hs := (hLive.move (d := L*e) hd₀ (by constructor <;> linarith only [hd₀])).1 i hi
  constructor
  · by_contra! hlt
    have hle : scale i ≤ scale N := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hlt.le
    linarith only [hd,hLarge,hs.1,mul_le_mul_of_nonneg_left hle ha.le]
  · apply (one_le_div (by unfold scale; positivity : 0 < scale i)).mpr
    apply le_of_mul_le_mul_left _ ha
    linarith only [hs.2,mul_le_mul_of_nonneg_left he hL.le,mul_pos ha hL]

variable {c : Constants} {M : UpperMesh} {a C₀ : ℝ} {x : Realized c}
    {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)

/-- Both ordered edges, the signed correction and the two exteriors
give a single smooth translation-invariant physical interaction.
The full Hamiltonian has a fixed-scale gradient and a finite-band
splitting, simultaneously for every physical variation. -/
theorem high_phase_hamiltonian (hWidth : Tendsto ℓ atTop atTop)
    (hRadius : 3 * Real.sqrt (c.mass*a) ≤ (high_price_edge c).choose)
    {ρ : ℝ} (hρ : ρ ≤ newtonPhaseRadius c a) (hUnit : ρ ≤ 1) :
    ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ {e : ℝ} {B : Finset ℕ}, e ≤ c.mass*a/4 →
      L^(99/100:ℝ) ≤ L*e → HighLive (c.mass*a) (L*e) B →
        let V := fun z => ∑ i ∈ B, highTrialRow d P hL i z
        let H := fun z => strongFree z + V z
        HighPhasePrice {z : E | ‖z‖ ≤ ρ} V ∧
        (∀ b z, V (newtonTranslate b z) = V z) ∧
        HighPhasePrice {z : E | ‖z‖ ≤ ρ} H ∧
        (∀ b z, H (newtonTranslate b z) = H z) ∧
        (∀ {f : Amp}, Amplitude f → ∀ hy : X 2 (toEnergy c f),
          V (trialStrongPoint hy) = ∑ i ∈ B, newtonSignedValue d P f L i) ∧
        ∃ (N : ℕ) (Φ : ℝ → E → ℝ),
          (∀ z, H z = Φ (strongFree z) (newtonCut N z)) ∧
          (∀ x, Differentiable ℝ (fun e => Φ e x)) ∧
          Continuous (fun z : E => deriv (fun e => Φ e (newtonCut N z)) (strongFree z)) := by
  have ha := mul_pos (planck_pos c) A.a_pos
  obtain ⟨N,hN⟩ := eventually_atTop.mp (high_phase_row d P hWidth hRadius hρ hUnit)
  filter_upwards [high_live_scales ha (max m N)] with L hScale
  intro hL e B he hd hLive V H
  have hs := hScale he hd hLive
  choose! u hBand hValue hParts using fun i hi =>
    hN i ((le_max_right _ _).trans (hs i hi).1) hL (hs i hi).2
  have hEq : V = fun z => ∑ i ∈ B,
      movingOrderedWaitTaylorMassProfile c a (L / scale i * strongFree z)^2 * u i z := by
    funext z
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hj,_,hRow,_⟩ := hParts i hi
    rw [high_trial_row_eq d P hL ((le_max_left _ _).trans (hs i hi).1) hj]
    exact (hRow z).symm
  dsimp only [H]
  rw [hEq]
  obtain ⟨hV,hInv,hSplit⟩ := high_phase_sum c A.a_pos hUnit B (fun i => L / scale i) hBand
  have hFree : HighPhasePrice {z : E | ‖z‖ ≤ ρ} strongFree :=
    high_price_free.mono fun _ hz => le_trans hz hUnit
  refine ⟨hV,hInv,hFree.add hV,?_,?_,hSplit⟩
  · intro p z
    have h : strongFree (newtonTranslate p z) = strongFree z := by
      simp only [strongFree_eq_half_pair,newton_weak_pair_translate]
    exact congrArg₂ (· + ·) h (hInv p z)
  · intro f hf hy
    exact Finset.sum_congr rfl fun i hi => hValue i hi hf hy

end QG.Scalar.Fields
