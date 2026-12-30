import QG.Scalar.Laboratory.Newton.Densities.NewtonEdgePrices
import QG.Scalar.Laboratory.Newton.Densities.NewtonIncrementPair
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelPair
import QG.Scalar.Laboratory.Newton.Flow.NewtonMassCut
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalRow
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Whole-space physical pairing for the middle of the actual finite-scale row. -/

noncomputable section

open Filter MeasureTheory
open scoped Polynomial Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellFrame Canonical.CellRegion
open Geometry.Dirichlet
open private edge_parameters from QG.Scalar.Fields.Newton.Angular.NewtonEdgeLimit
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private trialOmega_continuous from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor
open private trialOrderedGuard from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

private theorem physical_copy_pair (c : Constants) (a : ℝ) {j : ℕ} (hj : 3 ≤ j)
    {b : ℝ} (hb : 0 < b) (hbj : b ≤ (j : ℝ)^18)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hWidth : 1 ≤ ℓ) (p : ℝ[X]) {q : ℝ} (hq : 1 ≤ q)
    (hMass : NewtonKernelPair
      (trialEinsteinCenterMass (newtonEdgeOperators c trialProfiles j hj hq ℓ hℓ)
        c (j^4 - 2) (trialOrderedStageBeta a j))) :
    NewtonKernelPair (fun z => newtonPlateauCopy c a j p (newtonPhysicalEdge c a hj hb hbj hℓ z q)) := by
  let T := newtonEdgeOperators c trialProfiles j hj hq ℓ hℓ
  obtain ⟨_, _, price⟩ := newton_edge_weighted_price
  have gram {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hW : ∀ y, |w y| ≤ M) :
      NewtonKernelPair (newtonCenterGram T hw hW) := by
    apply NewtonKernelPair.of_exists
    intro z
    obtain ⟨v, hv, _⟩ :=
      (price c trialProfiles j hj hq ℓ hℓ hWidth hw hW z (le_refl ‖z‖)).2.1
    exact ⟨v, hv⟩
  let w (y : Space3) := trialReserveWeight j b (omega c 1 y)
  have hw : Measurable w :=
    (trialReserveWeight_measurable j b).comp trialOmega_continuous.measurable
  have hW (y : Space3) : |w y| ≤ b⁻¹ := by
    have hy := trialReserveWeight_bound hj hb hbj (omega c 1 y)
    exact (abs_of_nonneg hy.1).trans_le hy.2
  have hSat : NewtonKernelPair (p.eval ∘
      trialEinsteinCenterMass T c (j^4 - 2) (trialOrderedStageBeta a j)) :=
    hMass.comp (fun _ => p.differentiableAt)
  have hUnit := gram (w := fun _ => 1) (M := 1) measurable_const (fun _ => abs_one.le)
  have hReserve := gram hw hW
  unfold newtonPlateauCopy newtonPhysicalEdge
  simp only [dite_eq_left hq]
  exact ((hSat.sub (hUnit.const_mul (trialOrderedGuard a j))).sub hReserve).const_mul (c.mass⁻¹ ^ 2)

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)

/-- The actual two-copy middle has a globally representable derivative
at each stage after the localization widths and Taylor bias reach their bounds. -/
theorem newton_middle_pair (hℓ : Tendsto ℓ atTop atTop) :
    ∀ᶠ j : ℕ in atTop, ∀ hj : P.first ≤ j, NewtonKernelPair (newtonPhysicalMiddle d P ⟨j, hj⟩) := by
  obtain ⟨r, _, hr, _, price⟩ := newton_edge_mass_price c
  have hBeta : Tendsto (trialOrderedStageBeta a) atTop (𝓝 0) :=
    (edge_parameters a (j := id) tendsto_id).2
  filter_upwards [hℓ.eventually_ge_atTop 1, (tendsto_order.1 hBeta).2 r hr]
    with j hWidth hβ hj
  have hβ₀ : 0 ≤ trialOrderedStageBeta a j := by unfold trialOrderedStageBeta; positivity
  have hj₃ := P.start.trans hj
  have hℓ₀ := P.widths j hj
  let p := (P.words ⟨j, hj⟩).saturation
  have mass {q : ℝ} (hq : 1 ≤ q) :
      NewtonKernelPair
        (trialEinsteinCenterMass (newtonEdgeOperators c trialProfiles j hj₃ hq (ℓ j) hℓ₀)
          c (j^4 - 2) (trialOrderedStageBeta a j)) := by
    intro z
    have h := newton_mass_increments c trialProfiles j hj₃ hq (ℓ j) hℓ₀ hWidth (trialOrderedStageBeta a j)
    refine newton_increment_pair h hr (fun n y hy => ?_) (j^4 - 2) z
    obtain ⟨v, hv, _⟩ :=
      (price trialProfiles j hj₃ hq (ℓ j) hℓ₀ hWidth n hβ₀ hβ.le le_rfl y hy).2.1
    exact ⟨v, hv⟩
  have copy {q : ℝ} (hq : 1 ≤ q) :=
    physical_copy_pair c a hj₃ (P.lower j hj) (P.upper j hj) hℓ₀ hWidth p hq (mass hq)
  have hOne := copy (q := 1) le_rfl
  have hTwo := copy (q := 2) (by norm_num)
  unfold newtonPhysicalMiddle newtonPlateauMiddle
  exact hOne.add ((hOne.sub hTwo).const_mul (1 / 7 : ℝ))

/-- The cutoff times the actual middle meets the whole-space derivative
premise of the dilation rule at every sufficiently late stage. -/
theorem newton_cut_middle_pair (hℓ : Tendsto ℓ atTop atTop) :
    ∀ᶠ j : ℕ in atTop, ∀ hj : P.first ≤ j, ∀ z : E,
      HasFDerivAt
        (fun u => newtonMassCut c a (strongFree u) * newtonPhysicalMiddle d P ⟨j, hj⟩ u)
        (trialWeakPhasePair (newtonGradient
          (fun u => newtonMassCut c a (strongFree u) * newtonPhysicalMiddle d P ⟨j, hj⟩ u) z)) z := by
  have hFree : NewtonKernelPair strongFree :=
    .of_exists fun z => ⟨z, strongFree_hasFDerivAt z⟩
  have hCut := hFree.comp ((newton_mass_cut_smooth c a 1).differentiable (by norm_num))
  filter_upwards [newton_middle_pair d P hℓ] with j hMiddle hj z
  exact hCut.mul (hMiddle hj) z

end QG.Scalar.Laboratory
