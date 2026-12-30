import QG.ScalarModel.PilotTests
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Isometric

/-! Positive laboratory work of bounded station drives. The derivative is taken before
returning the operator through the reached prefix, including the scalar term in the drive.
-/

noncomputable section
open MeasureTheory
open scoped Topology ENNReal
namespace QG.Canonical.Stations
open QG.ScalarModel

variable {A H : Hilbert}

/-- A bounded laboratory switch has its norm derivative as a primitive
on every prefix. This also tests the endpoints of any partial switch. -/
structure SwitchTrace (V : ℝ → Op H) (start stop : ℝ) : Prop where
  ordered : start ≤ stop
  endpoints : V start = 0 ∧ V stop = 0
  derivative : ∀ᵐ t ∂volume.restrict (Set.Icc start stop), DifferentiableAt ℝ V t
  symmetric : ∀ᵐ t ∂volume.restrict (Set.Icc start stop), IsSelfAdjoint (deriv V t)
  finite : IntervalIntegrable (deriv V) volume start stop
  primitive : ∀ t ∈ Set.Icc start stop, V t - V start = ∫ u in start..t, deriv V u

/-- The positive part is taken after reading a single reached branch.
The pullback can be subnormalized, so no conditional state is needed
on records of probability zero. -/
def inputPower (V : ℝ → Op H) (reach : ℝ → Pull A H)
    (ρ : State A) (t : ℝ) : ℝ :=
  max 0 (ρ.read (reach t (deriv V t))).re

def operatorInputPower (V : ℝ → Op H) (reach : ℝ → Pull A H)
    (ρ : State A) (t : ℝ) : ℝ :=
  (ρ.read (reach t ((deriv V t)⁺))).re

/-- The cost of a used prefix ends at its own stopping time. A subsequent
record, success condition or veto is independent of the incurred bill. -/
def inputWork (V : ℝ → Op H) (reach : ℝ → Pull A H)
    (ρ : State A) (start stop t : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Set.Icc start (min stop t), ENNReal.ofReal (inputPower V reach ρ s)

def operatorInputWork (V : ℝ → Op H) (reach : ℝ → Pull A H)
    (ρ : State A) (start stop t : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Set.Icc start (min stop t), ENNReal.ofReal (operatorInputPower V reach ρ s)

/-- Bound both the positive mean power and the mean positive operator
power on the same actual branch. -/
def billedWork (V : ℝ → Op H) (reach : ℝ → Pull A H)
    (ρ : State A) (start stop t : ℝ) : ℝ≥0∞ :=
  max (inputWork V reach ρ start stop t) (operatorInputWork V reach ρ start stop t)

structure PowerTrace (V : ℝ → Op H) (reach : ℝ → Pull A H) (start stop : ℝ) : Prop where
  switch : SwitchTrace V start stop
  reached : ∀ ρ : State A, IntegrableOn (inputPower V reach ρ) (Set.Icc start stop)
  operatorReached : ∀ ρ : State A,
    IntegrableOn (operatorInputPower V reach ρ) (Set.Icc start stop)

/-- The stronger bound in `sp:III:drive-work`, uses the operator norm of the whole explicit
derivative, including its offsets. -/
def switchVariation (V : ℝ → Op H) (start stop t : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Set.Icc start (min stop t), ENNReal.ofReal ‖deriv V s‖

theorem operatorPower_norm (V : ℝ → Op H) (t : ℝ) : ‖(deriv V t)⁺‖ ≤ ‖deriv V t‖ :=
  CStarAlgebra.norm_posPart_le _

theorem billedWork_le_variation (V : ℝ → Op H) (reach : ℝ → Pull A H) (ρ : State A)
    (bounded : ∀ s B, |(ρ.read (reach s B)).re| ≤ ‖B‖) (start stop t : ℝ) :
    billedWork V reach ρ start stop t ≤ switchVariation V start stop t := by
  refine max_le ?_ ?_
  · apply lintegral_mono
    intro s
    exact ENNReal.ofReal_le_ofReal
      (max_le (norm_nonneg _) ((le_abs_self _).trans (bounded s _)))
  · apply lintegral_mono
    intro s
    exact ENNReal.ofReal_le_ofReal
      (((le_abs_self _).trans (bounded s _)).trans (operatorPower_norm V s))

theorem inputWork_mono (V : ℝ → Op H) (reach : ℝ → Pull A H) (ρ : State A)
    (start stop : ℝ) : Monotone (inputWork V reach ρ start stop) := by
  intro a b hab
  exact lintegral_mono_set (Set.Icc_subset_Icc_right (min_le_min_left _ hab))

theorem inputWork_before (V : ℝ → Op H) (reach : ℝ → Pull A H) (ρ : State A)
    {start stop t : ℝ} (h : t ≤ start) : inputWork V reach ρ start stop t = 0 := by
  refine le_antisymm ?_ zero_le
  calc
    inputWork V reach ρ start stop t ≤
        ∫⁻ s in Set.Icc start start, ENNReal.ofReal (inputPower V reach ρ s) :=
      lintegral_mono_set (Set.Icc_subset_Icc_right ((min_le_right stop t).trans h))
    _ = 0 := by simp

/-- An idle system with the same input marginal gives the same local
work readings, including after a subnormalized branch. -/
theorem billedWork_reduced {K : Hilbert} (Φ : Pull K A)
    (V : ℝ → Op H) (reach : ℝ → Pull A H) (ρ : State A) (ω : State K)
    (h : Reduced Φ ω ρ) (start stop t : ℝ) :
    billedWork V (fun s => Φ ∘ reach s) ω start stop t =
      billedWork V reach ρ start stop t := by
  unfold Reduced at h
  simp only [billedWork, inputWork, operatorInputWork, inputPower,
    operatorInputPower, Function.comp_apply, ← h]

end QG.Canonical.Stations
