import QG.Scalar.Fields.Energy.Preparation.RegularFractionProbePrices
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeDepthProbePaid

/-! The two physical probe prices are paid at depth selection, before
the coherent test plane or the number window is chosen. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Boson Canonical.BH.FractionSymbol
open QG.Scalar.Geometry.NativeFractionPairOperator
open QG.Scalar.Fields

/-- The part of the spatial quartic price that depends on the
selected annular probes, including the actual cardinality. -/
def registeredProbeQuartic {s : Schedule} {j : ℕ} (S : Stage s j) : ℝ :=
  (S.count : ℝ)^2 * ∑ i, (2 * Real.pi)^3 *
    (lpNorm (fun k => S.probe i k sc) ⊤ volume)^2 *
    (lpNorm (fun k => S.probe i k sc) 2 volume)^2

def registeredFractionProbeCost {s : Schedule} {j : ℕ} (S : Stage s j) : ℝ :=
  max (native_pair_probe_norm_price S) (registeredProbeQuartic S)

private theorem probeValue_congr {m n : ℕ} {p : Fin m → Amp} {q : Fin n → Amp}
    (hc : m = n) (hp : HEq p q) (f : ∀ k, (Fin k → Amp) → ℝ) : f m p = f n q := by
  subst n
  rw [eq_of_heq hp]

private theorem prices_of_same_probes {s t : Schedule} {j k : ℕ}
    (S : Stage s j) (T : Stage t k) (hc : S.count = T.count) (hp : HEq S.probe T.probe) :
    registeredFractionProbeCost S = registeredFractionProbeCost T := by
  exact probeValue_congr hc hp fun m p => max
    ((2 * Real.pi)^3 * (Fintype.card Component : ℝ) *
      (∑ i, (lpNorm (fun k => p i k sc) ⊤ volume)^2) *
      (∑ i, (lpNorm (fun k => p i k sc) 2 volume)^2))
    ((m : ℝ)^2 * ∑ i, (2 * Real.pi)^3 * (lpNorm (fun k => p i k sc) ⊤ volume)^2 *
      (lpNorm (fun k => p i k sc) 2 volume)^2)

/-- The installed bank pays the operator norm and the quartic weight,
even when the number of probes grows with the clock depth. -/
theorem registeredFractionProbePrices {J : ℝ} {a : Canonical.BH.Pair J} {base s : Schedule}
    {U : Stage base 0} (F : ∀ m, RegularHeatScheduledTubeDepthProbeBudget a U m)
    (S : ∀ j, Stage s j) (hMatch : ∀ j, (F (s.m j)).stageMatches (S j))
    (hPaid : ∀ᶠ j in atTop,
      registeredFractionProbeCost (F (s.m j)).template ≤ r j ^ ScheduleInputs.exponent (s.m j)) :
    subpower atTop r (fun j => native_pair_probe_norm_price (S j)) 0 ∧
    subpower atTop r (fun j => registeredProbeQuartic (S j)) 0 := by
  have hCost : ∀ᶠ j in atTop, registeredFractionProbeCost (S j) ≤
      r j ^ ScheduleInputs.exponent (s.m j) := by
    filter_upwards [hPaid] with j h
    rw [prices_of_same_probes (S j) _ (hMatch j).1 (hMatch j).2.1]
    exact h
  constructor
  · apply regularHeatScheduledTube_subpower_of_paid_depth s
    filter_upwards [hCost] with j h
    exact ⟨by unfold native_pair_probe_norm_price; positivity, (le_max_left _ _).trans h⟩
  · apply regularHeatScheduledTube_subpower_of_paid_depth s
    filter_upwards [hCost] with j h
    exact ⟨by unfold registeredProbeQuartic; positivity, (le_max_right _ _).trans h⟩

end QG.Scalar.Integration
