import QG.Scalar.Laboratory.Newton.Densities.NewtonEdgeGramMass
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhaseDilation
import QG.Scalar.Fields.Newton.Spin.NewtonWickLimit

/-! Physical representation of all three signed symbols on a single
lower edge. The same real dilation acts on their common argument. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Scattering Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open Geometry.Dirichlet
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private trialOmega_continuous from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor
open private validStage from QG.Scalar.Fields.Newton.Spin.NewtonWickCost
open private shell_energy from QG.Scalar.Fields.Newton.Spin.NewtonWickLimit

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable (c : Constants) (a : ℝ) {j : ℕ} (hj : 3 ≤ j)
    {b : ℝ} (hb : 0 < b) (hbj : b ≤ (j:ℝ)^18) {ℓ : ℝ} (hℓ : 0 < ℓ)

local notation "hwν" => Measurable.comp (trialReserveWeight_measurable j b)
  (Continuous.measurable (trialOmega_continuous (c := c)))
local notation "hwνC" => fun k => Eq.trans_le
  (abs_of_nonneg (And.left (trialReserveWeight_bound hj hb hbj (omega c 1 k))))
  (And.right (trialReserveWeight_bound hj hb hbj (omega c 1 k)))

/-- One center integral with the biased Taylor density, and the same
wave and localizer with the unit and physical reserve insertions. -/
def newtonPhysicalEdge (x : ↥freeSpace) (q : ℝ) : ℝ × ℝ × ℝ :=
  if hq : 1 ≤ q then
    let T := newtonEdgeOperators c trialProfiles j hj hq ℓ hℓ
    (trialEinsteinCenterMass T c (j^4-2) (trialOrderedStageBeta a j) x,
      newtonCenterGram T (w := fun _ => 1) measurable_const (M := 1) (fun _ => abs_one.le) x,
      newtonCenterGram T hwν hwνC x)
  else 0

theorem newton_physical_edge (b ℓ : ℕ → ℝ)
    (hb : 0 < b j) (hbj : b j ≤ (j:ℝ)^18) (hℓ : 1 ≤ ℓ j)
    {f : Amp} (hf : Amplitude f) (hy : X 2 (toEnergy c f)) :
    newtonWickValues c a b ℓ j f =
      newtonPhysicalEdge c a hj hb hbj (zero_lt_one.trans_le hℓ) (trialStrongPoint hy) := by
  have hℓ₀ := zero_lt_one.trans_le hℓ
  funext q
  by_cases hq : 1 ≤ q
  · have hv : validStage b ℓ j ∧ 1 ≤ q ∧ Amplitude f := ⟨⟨hj,hb,hbj,hℓ₀⟩,hq,hf⟩
    rw [newtonPhysicalEdge,dite_eq_left hq]
    apply Prod.ext
    · exact newton_wick_mass c a b ℓ hj hb hbj hℓ hq hf hy
    · simp only [newtonWickValues,dite_eq_left hv,newtonEdgeValue,
        newton_edge_gram_mass c trialProfiles j hj hq (ℓ j) hℓ₀ _ _ hℓ hf hy,
        Complex.ofReal_re]
  · have hv : ¬ (validStage b ℓ j ∧ 1 ≤ q ∧ Amplitude f) := fun h => hq h.2.1
    rw [newtonPhysicalEdge,dite_eq_right hq,newtonWickValues,dite_eq_right hv]

/-- All six raw values on the two copies act on the same dilated
strong point, including at noncommuting signed inputs. -/
theorem newton_physical_shell (b ℓ : ℕ → ℝ)
    (hb : 0 < b j) (hbj : b j ≤ (j:ℝ)^18) (hℓ : 1 ≤ ℓ j)
    {L r : ℝ} (hL : 0 < L) (hr : 0 < r)
    {f : Amp} (hf : Amplitude f) (hy : X 2 (toEnergy c f)) :
    newtonWickValues c a b ℓ j (newtonShellLabel f L r) =
      newtonPhysicalEdge c a hj hb hbj (zero_lt_one.trans_le hℓ)
        (newtonPhaseDilation (div_pos hL hr) (trialStrongPoint hy)) := by
  have hp := div_pos hL hr
  have hF : Amplitude (newtonShellLabel f L r) := line_valid (dilate_valid hp hf) _
  have hZ : X 2 (toEnergy c (newtonShellLabel f L r)) := by
    rw [shell_energy c f hL hr]
    exact (dilatedEnergy_X_of_pos hp hy).1
  rw [newton_physical_edge c a hj b ℓ hb hbj hℓ hF hZ, newtonPhaseDilation_apply]
  exact congrArg (newtonPhysicalEdge c a hj hb hbj (zero_lt_one.trans_le hℓ))
    (Subtype.ext (congrArg (Canonical.BH.RegularFlow.coordinates 2) (shell_energy c f hL hr)))

end QG.Scalar.Laboratory
